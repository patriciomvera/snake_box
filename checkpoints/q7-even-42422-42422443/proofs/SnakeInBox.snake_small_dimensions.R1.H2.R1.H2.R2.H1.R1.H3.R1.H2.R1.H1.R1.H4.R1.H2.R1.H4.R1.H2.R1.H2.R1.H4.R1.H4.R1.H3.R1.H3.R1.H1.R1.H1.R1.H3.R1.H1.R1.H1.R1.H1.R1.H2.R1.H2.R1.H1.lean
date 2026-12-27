import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6845333511) (lf 7674701308757696561188) (lf 90117)) (node (lf 11879653541) (lf 95665028546606) (lf 11879653541) (lf 11879653541)) (node (lf 8781587041621250719886) (lf 8412679184486756958292) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9224480056518695862450) (lf 8560226075896518934540) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476770955) (lf 1135019265209892940) (lf 103366441533496) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 117655797940276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038389123694614) (lf 1144039658134372452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153061709118619838) (lf 6789095454835348815892) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 7748434236364146507923) (lf 8053489692) (lf 8560262135479863541828) (lf 7748434236364146507923)) (node (lf 8389107771) (lf 14362214486) (lf 8389107771) (lf 8389107771)) (node (lf 123709555343520) (lf 1022413883174158368) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309873) (lf 87970996813846) (lf 3309873) (lf 3309873))) (node (node (lf 12819112091) (lf 7517028380) (lf 12819112091) (lf 12819112091)) (node (lf 963883583311200390) (lf 1026922976467779642) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958059) (lf 140751447810128) (lf 1958059) (lf 1958059)) (node (lf 3514795) (lf 1153011675298037792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 95666572296238) (lf 103365233573926) (lf 1335431)) (node (lf 1400971) (lf 14227767348) (lf 1400971) (lf 1400971)) (node (lf 101553901350691461298454544) (lf 116555749572692) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 84671925010446) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 117654589980679) (lf 114361557975096) (lf 1171471)) (node (lf 1466419) (lf 1144039658134208564) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 1022425976460066828) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 6493992585651732906004) (lf 3383707) (lf 3383707))) (node (node (lf 118207768879251) (lf 927843783054671900) (lf 13959413840) (lf 118207768879251)) (node (lf 140200551866543) (lf 15301804132) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705543946405) (lf 1022431475628900388) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522881) (lf 828744801116946454) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 112161863598126) (lf 6509830173) (lf 6509830173)) (node (lf 5302231115) (lf 954875279242330188) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 7010402336126691033100) (lf 2072813) (lf 2072813)) (node (lf 3408241) (lf 7010591498306157215776) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1613957) (lf 13691297868) (lf 101166881374256) (lf 1613957)) (node (lf 15906250893) (lf 102262634922036) (lf 15906250893) (lf 15906250893)) (node (lf 14430150867) (lf 1026938370301657174) (lf 14430150867) (lf 14430150867)) (node (lf 13872496542763149099064) (lf 1153018271159943182) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214731789) (lf 125353251881060) (lf 107764756545596) (lf 2214731789)) (node (lf 93091568025198314593222676) (lf 12483231802) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311374647448) (lf 1022413882368851988) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260687) (lf 7674674278363839266836) (lf 3260687) (lf 3260687))) (node (node (lf 10805780631) (lf 963883575726948380) (lf 10805780631) (lf 10805780631)) (node (lf 1441185969645944864) (lf 918836586618650682) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66527500754985) (lf 1022431476434206768) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440975) (lf 8560009910810986151962) (lf 3440975) (lf 3440975))) (node (node (lf 55528894308389) (lf 837765195719196718) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124497688531386380) (lf 1135019264605732940) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139654017433774) (lf 6936651388628737638412) (lf 139654017433774) (lf 139654017433774)) (node (lf 3539321) (lf 1153025968949411872) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1187975) (lf 17046683653) (lf 7674737344151785357360) (lf 1187975)) (node (lf 34637904994319) (lf 113257214492724) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311307415701) (lf 138546787434586) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060609606975724) (lf 882783598598979598) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7674638256168252850316) (lf 918829986595848220) (lf 114361960628286) (lf 7674638256168252850316)) (node (lf 94905178124558541550600218) (lf 13825261646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451407) (lf 1022435872735952918) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 1153029266679037972) (lf 3522845) (lf 3522845))) (node (node (lf 102264984453258) (lf 117655797940252) (lf 102264984453258) (lf 102264984453258)) (node (lf 117111747289283) (lf 963872580879171642) (lf 117111747289283) (lf 117111747289283)) (node (lf 892971) (lf 1022435875286089788) (lf 892971) (lf 892971)) (node (lf 3277145) (lf 104463939911706) (lf 3277145) (lf 3277145))) (node (node (lf 95668720124038) (lf 927837188803641390) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535523139599) (lf 113256543502414) (lf 44535523139599) (lf 44535523139599)) (node (lf 111830139851395718072385586) (lf 6936804511016068513804) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539327) (lf 140748226543648) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 8926461980) (lf 114360215797796) (lf 155659)) (node (lf 15637815465) (lf 9371954891426951331886) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 9298122900026426048596) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 17181016076) (lf 8121131093) (lf 8121131093))) (node (node (lf 13624270987) (lf 113258623877198) (lf 7674701319752812838968) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 7516930100) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 139646433427558) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304291885280) (lf 6051252713483388846100) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 83417800140907063963435012) (lf 13825064988) (lf 1153049061109858372) (lf 83417800140907063963435012)) (node (lf 4094074909) (lf 15033172058) (lf 4094074909) (lf 4094074909)) (node (lf 1859683) (lf 1022431475360464928) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 6936714444521079078934) (lf 3424565) (lf 3424565))) (node (node (lf 10403111055) (lf 139646433427484) (lf 10403111055) (lf 10403111055)) (node (lf 963883583311200390) (lf 102262635364410) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1663147) (lf 124809066037336) (lf 1663147) (lf 1663147)) (node (lf 3457381) (lf 91270202834976) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 1089588) (lf 7674737338654227218470) (lf 1335443)) (node (lf 12550758539) (lf 15301640244) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573265) (lf 1144030862041284692) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800679) (lf 7674566188674247294990) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961593105863934074886) (lf 117655797940231) (lf 118759604551736) (lf 9961593105863934074886)) (node (lf 3959840787) (lf 8053981236) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 124803965763596) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 90169885884436) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 1026922976333217820) (lf 140751447769168) (lf 1253401)) (node (lf 4228358201) (lf 16912449638) (lf 4228358201) (lf 4228358201)) (node (lf 9003056068993060733092) (lf 1044959919126413348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 846759199626461206) (lf 3227973) (lf 3227973))) (node (node (lf 15100813465) (lf 11677679662) (lf 15100813465) (lf 15100813465)) (node (lf 6107521035) (lf 963882477960216652) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 639588119208902668) (lf 8523751535) (lf 8523751535)) (node (lf 3359091) (lf 828750298675085344) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 14362386518) (lf 7674692308155511570480) (lf 319495)) (node (lf 15906349197) (lf 954875276826345524) (lf 15906349197) (lf 15906349197)) (node (lf 14430134419) (lf 117655798153302) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 101164599672846) (lf 1007675) (lf 1007675))) (node (node (lf 5436088337) (lf 1135032459349426276) (lf 8560226102284798001212) (lf 5436088337)) (node (lf 8120639541) (lf 13690945612) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844703002650) (lf 1022425976996937748) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227925) (lf 7010609506107596963860) (lf 3227925) (lf 3227925))) (node (node (lf 12416393365) (lf 113257214492700) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 927843783860142138) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 1044959919931719728) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 8560081968405024210970) (lf 3211601) (lf 3211601))) (node (node (lf 11342749859) (lf 7822338317239982850094) (lf 11342749859) (lf 11342749859)) (node (lf 112713566560397) (lf 7896161339924160348238) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 7010483400919983849484) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3391869) (lf 891800693458386976) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1253509) (lf 102263507779642) (lf 936845485825196080) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 963886874261880884) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 972894631594852500) (lf 138546787582042) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1139548161054703804) (lf 8560226076996030562318) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3422724115) (lf 1008901980485435420) (lf 127556100358206) (lf 3422724115)) (node (lf 105016045559963) (lf 139651802185806) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018385) (lf 1022407285701640218) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 8560226080294565445652) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 8053800988) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 963872582892437562) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811083) (lf 140754334236734) (lf 811083) (lf 811083)) (node (lf 3440987) (lf 1153035864151556122) (lf 3440987) (lf 3440987))) (node (node (lf 3825541159) (lf 954858786031042606) (lf 3825541159) (lf 3825541159)) (node (lf 52232104501263) (lf 1144027563506221134) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007251) (lf 1153022669072302092) (lf 2007251) (lf 2007251)) (node (lf 9060532229) (lf 6936768495413189017636) (lf 9060532229) (lf 9060532229))))) (node (node (node (node (lf 548899) (lf 927837189676056622) (lf 17181212708) (lf 548899)) (node (lf 3154468899) (lf 95665565515822) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192783) (lf 116555749474388) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566517) (lf 81373390077966) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 113258624122958) (lf 107764488110136) (lf 1155085)) (node (lf 7583703087) (lf 1026943867054456884) (lf 7583703087) (lf 7583703087)) (node (lf 1108004270019068102) (lf 1022398488668962828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249059040) (lf 7010483405318030360596) (lf 17249059040) (lf 17249059040))) (node (node (lf 83572884127876) (lf 15033171996) (lf 1153035867104346182) (lf 83572884127876)) (node (lf 16980091067) (lf 16912449626) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 1044959918857977888) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 792716004097916950) (lf 3440955) (lf 3440955))) (node (node (lf 87971266216078) (lf 954858784151732270) (lf 87971266216078) (lf 87971266216078)) (node (lf 7047028807) (lf 8412643151291691417676) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 15571116136) (lf 7584194637) (lf 7584194637)) (node (lf 3424615) (lf 6936768493214165762080) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1089541) (lf 116553870114821) (lf 1153035864956862502) (lf 1089541)) (node (lf 12684976293) (lf 16912449588) (lf 12684976293) (lf 12684976293)) (node (lf 123159329751184) (lf 117655261102166) (lf 123159329751184) (lf 123159329751184)) (node (lf 66528440295513) (lf 1153009475066789902) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706443) (lf 8926396506) (lf 127555697705016) (lf 13892706443)) (node (lf 102266595197074) (lf 112162668904506) (lf 102266595197074) (lf 102266595197074)) (node (lf 103972048137830297584074776) (lf 1022413881966198798) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195149) (lf 6936768486617095995412) (lf 3195149) (lf 3195149))) (node (node (lf 5972893719) (lf 954875276826345500) (lf 17181638744) (lf 5972893719)) (node (lf 4228325409) (lf 16912449656) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798886) (lf 1022431475763118118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 114359276273686) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 11677925422) (lf 3422871587) (lf 3422871587)) (node (lf 13893198019) (lf 112158239834188) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 7231790286609372577804) (lf 7449927759) (lf 7449927759)) (node (lf 3539315) (lf 7674692299359418548256) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1368199) (lf 15033475168) (lf 8560136023695180660784) (lf 1368199)) (node (lf 1062952877965000844) (lf 112157702848564) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 48933972254741) (lf 1026943867054456922) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072701) (lf 846754801579950094) (lf 2072701) (lf 2072701))) (node (node (lf 11879456911) (lf 8926462054) (lf 12617236540) (lf 11879456911)) (node (lf 1515688) (lf 13691191372) (lf 1515688) (lf 1515688)) (node (lf 53332690034775) (lf 1044959918052671508) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 8560136008302017871892) (lf 3162391) (lf 3162391))) (node (node (lf 14564139161) (lf 116554273030172) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 9298086856935755857978) (lf 14161600707) (lf 14161600707)) (node (lf 1908964) (lf 1022431476971077688) (lf 1908964) (lf 1908964)) (node (lf 3375445) (lf 101165404979226) (lf 3375445) (lf 3375445))) (node (node (lf 1368103) (lf 918829988340924462) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 963883575995449422) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 8560009903114404757516) (lf 958547) (lf 958547)) (node (lf 3506557) (lf 936836689732173856) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1384601) (lf 927853682350473292) (lf 11811930160) (lf 1384601)) (node (lf 97318524510351) (lf 116556286296116) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098997070629994644) (lf 1026943867859796064) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14093884496544902398014) (lf 17181032462) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 102258474123292) (lf 7674737355146901635140) (lf 10403094675)) (node (lf 105015911276699) (lf 14227914836) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315920) (lf 1022431474957811738) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 17181081620) (lf 3227941) (lf 3227941))) (node (node (lf 33537319477269) (lf 123152819290140) (lf 33537319477269) (lf 33537319477269)) (node (lf 1026937276964839556) (lf 1026922976333479994) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1958125) (lf 15235334214) (lf 1958125) (lf 1958125)) (node (lf 3162463) (lf 140747823890458) (lf 3162463) (lf 3162463))) (node (node (lf 7046766629) (lf 8265105211006091182126) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300559) (lf 1026933972255146062) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023635) (lf 846753702068322316) (lf 2023635) (lf 2023635)) (node (lf 229381) (lf 7674674287159932289060) (lf 229381) (lf 229381))))) (node (node (node (node (lf 1335429) (lf 1026916381478387758) (lf 8560081975002093977638) (lf 1335429)) (node (lf 3959775243) (lf 1135002771931463726) (lf 3959775243) (lf 3959775243)) (node (lf 62127843418129) (lf 1008922871609426004) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980549861) (lf 6124994650483552600078) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797112474236461060) (lf 116557158940756) (lf 7969885253729721565240) (lf 9887797112474236461060)) (node (lf 11216124826914795094032) (lf 1144037459110920244) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270018969750) (lf 1022408384273760268) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293443) (lf 87970862596116) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 983068) (lf 1153049061244076102) (lf 1237015)) (node (lf 8523341883) (lf 15033368672) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1022418281489170468) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 7305739397988488773654) (lf 3350935) (lf 3350935))) (node (node (lf 104463940632718) (lf 95665028235310) (lf 104463940632718) (lf 104463940632718)) (node (lf 5973352521) (lf 9298086866831360507980) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 140753059471464) (lf 16980484325) (lf 16980484325)) (node (lf 3391851) (lf 792721501656055840) (lf 3391851) (lf 3391851)))) (node (node (node (lf 565253) (lf 9060532276) (lf 1153049059096592422) (lf 565253)) (node (lf 11879620749) (lf 963872580610506804) (lf 11879620749) (lf 11879620749)) (node (lf 6107603027) (lf 8412724221582542372950) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 1153012773601722382) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1140973581) (lf 139646433181703) (lf 7674701321951836094524) (lf 1140973581)) (node (lf 31339638464533) (lf 12482986042) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509721) (lf 1044959917650018318) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326221) (lf 8560081965106489327636) (lf 3326221) (lf 3326221))) (node (node (lf 3825475609) (lf 112157702848540) (lf 2097246) (lf 3825475609)) (node (lf 4094042145) (lf 7896125300132025040954) (lf 4094042145) (lf 4094042145)) (node (lf 66527500755045) (lf 828759095103651888) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 17181098006) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 7822257252446690033710) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1026932873280389196) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 666609716973174796) (lf 7449731119) (lf 7449731119)) (node (lf 3424633) (lf 8560136014899087638560) (lf 3424633) (lf 3424633)))) (node (node (node (lf 598033) (lf 1089648) (lf 8560145030894435418160) (lf 598033)) (node (lf 34637904994347) (lf 954876376337989684) (lf 34637904994347) (lf 34637904994347)) (node (lf 119311307530437) (lf 125351842578522) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065690684) (lf 104463134605326) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14026940557) (lf 138546787581957) (lf 140750105591868) (lf 14026940557)) (node (lf 34638710399003) (lf 117661569302606) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701911) (lf 1022413882503069718) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 8560145015501272629268) (lf 3293463) (lf 3293463))) (node (node (lf 10404224881745549475850) (lf 1135023662652096540) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 97926090784102505085681668) (lf 8265096210403906191418) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638233256) (lf 140752723574840) (lf 15638233256) (lf 15638233256)) (node (lf 3359063) (lf 7674692296060883664922) (lf 3359063) (lf 3359063))) (node (node (lf 783718705347707014) (lf 7896134300734210031662) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1062962225558880396) (lf 963883578008715342) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 6936768482219049484300) (lf 974899) (lf 974899)) (node (lf 3408255) (lf 1153040262600785952) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1812045835) (lf 1008918475643289676) (lf 1153049059767681072) (lf 1812045835)) (node (lf 131404458762415) (lf 1008923970718318644) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 1144039658134224996) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358953151) (lf 6789077440436839301140) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013723795) (lf 123151745187868) (lf 7969930296323065118788) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 139652204838996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622460577) (lf 1044959918455324698) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 5903651740395191353366) (lf 3227943) (lf 3227943))) (node (node (lf 10478020867438799962124) (lf 125351842578460) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98530627489893313900199942) (lf 1144016568389943354) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 15235416144) (lf 1941675) (lf 1941675)) (node (lf 3408225) (lf 7010501426313609642016) (lf 3408225) (lf 3408225))) (node (node (lf 11342766245) (lf 963865985822670894) (lf 11342766245) (lf 11342766245)) (node (lf 113813078204559) (lf 1135020364117508174) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056371) (lf 1153025967607234572) (lf 2056371) (lf 2056371)) (node (lf 102263507337244) (lf 7674692301558441803812) (lf 102263507337244) (lf 102263507337244)))))) (node (node (node (node (node (lf 155653) (lf 8926396444) (lf 104464611000356) (lf 155653)) (node (lf 12416524453) (lf 95665565417518) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074416656526) (lf 963886875335639124) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007157) (lf 1153035863212032012) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 954876379626373198) (lf 846777891324133432) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1144031961552699444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 138546787516518) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118554302) (lf 84672327663636) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1220629) (lf 138546787024924) (lf 127556503011396) (lf 1220629)) (node (lf 33539064504349) (lf 14362280022) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589619360) (lf 1022418281220735008) (lf 140752589619360) (lf 140752589619360)) (node (lf 3277107) (lf 8560009908611962896406) (lf 3277107) (lf 3277107))) (node (node (lf 10805764239) (lf 8053899292) (lf 10805764239) (lf 10805764239)) (node (lf 113263053914246) (lf 1026922977675739194) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859787) (lf 140752723771472) (lf 1859787) (lf 1859787)) (node (lf 3375461) (lf 6494001599448057430048) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 1135002772535476270) (lf 1153024869840420902) (lf 1204363)) (node (lf 11745452195) (lf 14362001460) (lf 11745452195) (lf 11745452195)) (node (lf 101553901350691461164236816) (lf 116556286443604) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523817079) (lf 6493974567954688507918) (lf 8523817079) (lf 8523817079))) (node (node (lf 9961448974183116652550) (lf 117656804704342) (lf 936849883871707192) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 7517028404) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348809) (lf 1022431474018287628) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 6789140490831622602772) (lf 3178761) (lf 3178761))) (node (node (lf 14429659287) (lf 954865381221548060) (lf 127557308317776) (lf 14429659287)) (node (lf 17114325179) (lf 138553766936676) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 936838890701586468) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 8560117995003019984918) (lf 3547567) (lf 3547567))) (node (node (lf 6509830169) (lf 113261375242286) (lf 6509830169) (lf 6509830169)) (node (lf 6107537483) (lf 9371900864724097204300) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 7305550241306580729868) (lf 1941709) (lf 1941709)) (node (lf 3441009) (lf 7305739403486046912544) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1105927) (lf 14227767301) (lf 828759094768107568) (lf 1105927)) (node (lf 12684927117) (lf 1135009369000722484) (lf 12684927117) (lf 12684927117)) (node (lf 14295916739) (lf 1026938370838528086) (lf 14295916739) (lf 14295916739)) (node (lf 1024123) (lf 6936804512115580141582) (lf 1024123) (lf 1024123))) (node (node (lf 3288473613) (lf 125353386098788) (lf 1153030368875036732) (lf 3288473613)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (node (lf 123159866687640) (lf 828743701940862996) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326223) (lf 101165002326036) (lf 3326223) (lf 3326223))) (node (node (lf 12416393367) (lf 113255738097692) (lf 12416393367) (lf 12416393367)) (node (lf 1441185969377509408) (lf 9371864826031473524794) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66528037642341) (lf 1022435874480783408) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457359) (lf 1153009475872096282) (lf 3457359) (lf 3457359))) (node (node (lf 10773132748219717271556) (lf 837765196256067630) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12249124496039062568972) (lf 1135019264605814860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722695761) (lf 6789095450437302304780) (lf 62129722695761) (lf 62129722695761)) (node (lf 3187075) (lf 7674728328156437577760) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1253511) (lf 17046741118) (lf 891809489551409200) (lf 1253511)) (node (lf 34637770743823) (lf 113257751363636) (lf 34637770743823) (lf 34637770743823)) (node (lf 134704738771093) (lf 8053981274) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445872513900345131196) (lf 108861181181966) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1204243) (lf 927837185984806940) (lf 8560226103384309628990) (lf 1204243)) (node (lf 94905178115550791936065562) (lf 13825343566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418639) (lf 15234940950) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 8560181044298291658772) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 123151745499164) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 8265105217603160948794) (lf 125907840311491) (lf 125907840311491)) (node (lf 909411) (lf 15235252284) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 107762474844186) (lf 3342681) (lf 3342681))) (node (node (lf 1384489) (lf 9298086850338686091310) (lf 1384489) (lf 1384489)) (node (lf 52232238784583) (lf 113257214591054) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023669) (lf 7674674273965792755724) (lf 2023669) (lf 2023669)) (node (lf 113258757996549) (lf 1153049058693939232) (lf 113258757996549) (lf 113258757996549))))) (node (node (node (node (lf 286731) (lf 8053293063) (lf 1153035864822644772) (lf 286731)) (node (lf 15637881001) (lf 1026916379398012974) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 9371909876321398472788) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131061) (lf 140746884366348) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476885643) (lf 1008919575154917454) (lf 104465953177656) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 8053801012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 138546787582064) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249059068) (lf 6493974571253223391252) (lf 17249059068) (lf 17249059068))) (node (node (lf 83418980732527781374738436) (lf 14227767324) (lf 114362497499206) (lf 83418980732527781374738436)) (node (lf 8389107765) (lf 835674) (lf 8389107765) (lf 8389107765)) (node (lf 827491) (lf 1022435873407041568) (lf 827491) (lf 827491)) (node (lf 3522869) (lf 7231871356900223533078) (lf 3522869) (lf 3522869))) (node (node (lf 12819062935) (lf 11677368366) (lf 12819062935) (lf 12819062935)) (node (lf 4899528773) (lf 1144016568390123578) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 1044959922616074328) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506533) (lf 8560036935707285307424) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 102263507337268) (lf 891803991993270310) (lf 1597587)) (node (lf 11879669925) (lf 835636) (lf 11879669925) (lf 11879669925)) (node (lf 123709085556881) (lf 1144030862041350228) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800663) (lf 87970459942926) (lf 8523800663) (lf 8523800663))) (node (node (lf 11745239183) (lf 1144031962022789206) (lf 972878680890736696) (lf 11745239183)) (node (lf 11289668610479358230546) (lf 139646433361972) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 66526963769417) (lf 1044959917515800588) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 8560027921910960783380) (lf 3293449) (lf 3293449))) (node (node (lf 1677910037) (lf 102262098051100) (lf 1153049061915164752) (lf 1677910037)) (node (lf 4228358193) (lf 983152) (lf 4228358193) (lf 4228358193)) (node (lf 9003074083391570215076) (lf 140752723410980) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 8560136009401529499670) (lf 3260741) (lf 3260741))) (node (node (lf 15100813457) (lf 123156980039726) (lf 15100813457) (lf 15100813457)) (node (lf 13893214411) (lf 963882478497087564) (lf 13893214411) (lf 13893214411)) (node (lf 7584211023) (lf 6051198665889813790732) (lf 7584211023) (lf 7584211023)) (node (lf 3391859) (lf 8560118000500578123808) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 737285) (lf 7969840213335401267248) (lf 581639)) (node (lf 846773498378748044) (lf 112156226453556) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 963886882651390098) (lf 1135024762163953750) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2072827) (lf 828740403070435342) (lf 2072827) (lf 2072827))) (node (node (lf 5436219409) (lf 1144039658604183652) (lf 1153035866433257532) (lf 5436219409)) (node (lf 8120639529) (lf 123158993305676) (lf 8120639529) (lf 8120639529)) (node (lf 12765696389844702937114) (lf 1022431474555158548) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277077) (lf 7674692292762348781588) (lf 3277077) (lf 3277077))) (node (node (lf 14563877013) (lf 113257751363612) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 8265069188806141919290) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 1022420481854636088) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 1153018271965249562) (lf 3244369) (lf 3244369))) (node (node (lf 15369281699) (lf 7896125293534955274286) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323589) (lf 954876377545998414) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 7674566187574735667212) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3416479) (lf 8560181050895361425440) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 102263507845178) (lf 8560226095687728234544) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 116554273030196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070630109332) (lf 139646433427546) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2089087) (lf 1153035863346249742) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 95664357097500) (lf 17181425726) (lf 1812127763)) (node (lf 103916399648939) (lf 117661971955796) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690018337) (lf 1022413882771505178) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 1153035863748902932) (lf 3326241) (lf 3326241))) (node (node (lf 33537051025429) (lf 139646433181724) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026932878448541828) (lf 9298122885732774887482) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 15235317828) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 10335535130) (lf 3473755) (lf 3473755))) (node (node (lf 7046766631) (lf 954858786567913518) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 8412724217184495861838) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 7010609501709550452748) (lf 2007219) (lf 2007219)) (node (lf 9060614149) (lf 7674638258362913259556) (lf 9060614149) (lf 9060614149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954858787440328750) (lf 140748494979108) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 1135002771931316270) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434513) (lf 116556286345300) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564565) (lf 8559955861018387841038) (lf 7852564565) (lf 7852564565))) (node (node (lf 9887580933094851559428) (lf 1135020364721520718) (lf 8560172056890246201400) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 123152148201524) (lf 62125695688721) (lf 62125695688721)) (node (lf 972895731106496662) (lf 1022399588180606988) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249042656) (lf 7231844334202947633172) (lf 17249042656) (lf 17249042656))) (node (node (lf 954846693886673028) (lf 15301640220) (lf 13288325190) (lf 954846693886673028)) (node (lf 16912982202) (lf 17046683738) (lf 16912982202) (lf 16912982202)) (node (lf 1859747) (lf 140752723378208) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 8560081966206000955414) (lf 3473723) (lf 3473723))) (node (node (lf 104464343318678) (lf 963865983540690990) (lf 104464343318678) (lf 104464343318678)) (node (lf 5436416069) (lf 927853680270098508) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 2097379) (lf 8389501029) (lf 8389501029)) (node (lf 3457383) (lf 7231916398394055458848) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106501) (lf 116557158711348) (lf 1153040263003439142) (lf 106501)) (node (lf 11476967565) (lf 17046683700) (lf 11476967565) (lf 11476967565)) (node (lf 123159329734800) (lf 117655797973078) (lf 123159329734800) (lf 123159329734800)) (node (lf 66528440295481) (lf 7674584203072756809742) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892968591) (lf 7516930055) (lf 17181376568) (lf 13892968591)) (node (lf 31339638579237) (lf 113262180548666) (lf 31339638579237) (lf 31339638579237)) (node (lf 103972048137830297449857048) (lf 1022431474152505358) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244301) (lf 7010555462912068419604) (lf 3244301) (lf 3244301))) (node (node (lf 2214797333) (lf 963882476215304220) (lf 140751984640088) (lf 2214797333)) (node (lf 4228259873) (lf 17046683768) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563297027211302) (lf 1022435873809694758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227975) (lf 1153035863883120662) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 138550143057966) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 9298167931624653324364) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 7674512144379207122956) (lf 7449927727) (lf 7449927727)) (node (lf 3252619) (lf 7969840204539308245024) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 15301910628) (lf 1153024870511509552) (lf 1630343)) (node (lf 1062952877562298508) (lf 112158239719476) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12544308436063486623812) (lf 123152819290202) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065756268) (lf 8560136005003482988558) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14026940559) (lf 138547391594598) (lf 127555966140476) (lf 14026940559)) (node (lf 1515672) (lf 138552156323916) (lf 1515672) (lf 1515672)) (node (lf 53332690034767) (lf 140752723279892) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 1153024868632461332) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1008922871206674460) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 9371873833230728282170) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638233256) (lf 1022435875017654328) (lf 15638233256) (lf 15638233256)) (node (lf 3424597) (lf 8560117997202043240474) (lf 3424597) (lf 3424597))) (node (node (lf 10846892702916925472774) (lf 918829989012013102) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1062963875027697860) (lf 8265105228598277226574) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958515) (lf 1153009474932572172) (lf 958515) (lf 958515)) (node (lf 3539325) (lf 8560226086891635212320) (lf 3539325) (lf 3539325)))) (node (node (node (lf 756688309946728580) (lf 954875280114745420) (lf 127555160834096) (lf 756688309946728580)) (node (lf 105015240155303) (lf 1135023662652096564) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 123152819339360) (lf 1761367) (lf 1761367)) (node (lf 14093884496544365527102) (lf 140747018584078) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013707411) (lf 112155286732828) (lf 891820484667686980) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 14227996756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315872) (lf 1022435873004388378) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260709) (lf 1044916484390502420) (lf 3260709) (lf 3260709))) (node (node (lf 33537319477261) (lf 1135030259721961500) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 102262098313274) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 124807858077766) (lf 1941731) (lf 1941731)) (node (lf 3244383) (lf 1153049058291286042) (lf 3244383) (lf 3244383))) (node (node (lf 3825606697) (lf 8412679163596036030510) (lf 3825606697) (lf 3825606697)) (node (lf 131405666967751) (lf 1026933972792016974) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023603) (lf 1153024868095590412) (lf 2023603) (lf 2023603)) (node (lf 1089564) (lf 101166076067876) (lf 1089564) (lf 1089564))))) (node (node (node (node (lf 1597573) (lf 95666437931054) (lf 1153018272770555942) (lf 1597573)) (node (lf 1433771) (lf 12482723892) (lf 1433771) (lf 1433771)) (node (lf 62128917192777) (lf 1026937270118940756) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549845) (lf 6493929531958414721038) (lf 16980549845) (lf 16980549845))) (node (node (lf 13758472331) (lf 116557159006292) (lf 108863999754296) (lf 13758472331)) (node (lf 11879702697) (lf 125351171489844) (lf 11879702697) (lf 11879702697)) (node (lf 1108003719927611542) (lf 1022413881831981068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3416479) (lf 720657310548230164) (lf 3416479) (lf 3416479))) (node (node (lf 1252013892092182534) (lf 16912449564) (lf 118761215164496) (lf 1252013892092182534)) (node (lf 8523341871) (lf 138553498501216) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 1022420480512458788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 7674674279463350894614) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 95665565106222) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 8412670172889455689804) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 5903597691702104670220) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 8560081971703559094304) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155205) (lf 8926396468) (lf 6936804530807277813808) (lf 1155205)) (node (lf 15906250917) (lf 102260621656116) (lf 15906250917) (lf 15906250917)) (node (lf 6107619411) (lf 1008923971792142422) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164280) (lf 7674638246268285353998) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214731791) (lf 1026943869269082208) (lf 7969849227131725791292) (lf 2214731791)) (node (lf 33538661720085) (lf 123157785346106) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622493337) (lf 1022399588717477908) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162383) (lf 1153018271562596372) (lf 3162383) (lf 3162383))) (node (node (lf 5972959257) (lf 112158239719452) (lf 17181769832) (lf 5972959257)) (node (lf 3825606689) (lf 918836584605384762) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642343) (lf 1022424879364341808) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375437) (lf 140747555454998) (lf 3375437) (lf 3375437))) (node (node (lf 12013887651) (lf 7896044228741662457902) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 9298185946023162839116) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 1153002877862707212) (lf 17114718415) (lf 17114718415)) (node (lf 3449251) (lf 1153024869437767712) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598041) (lf 1089656) (lf 1153025970023153712) (lf 598041)) (node (lf 26941189349391) (lf 963883575726948404) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530389) (lf 125352379449434) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675347516) (lf 1153025967741452302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879587985) (lf 138547391594616) (lf 1153049060572987452) (lf 11879587985)) (node (lf 34638576115739) (lf 13825163342) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701903) (lf 1022420479572934678) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 1153025968144105492) (lf 3326231) (lf 3326231))) (node (node (lf 10404368996933625331722) (lf 1144030862041055260) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 97926681079912863791333380) (lf 954865383100809274) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909421) (lf 140754334187576) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 103364428267546) (lf 3424599) (lf 3424599))) (node (node (lf 783718705347707014) (lf 927837186790375470) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1062963875027648652) (lf 9298122896727891165262) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091)) (node (lf 3441023) (lf 10738188320) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1812062219) (lf 1026932874152804428) (lf 7010609525898806263864) (lf 1812062219)) (node (lf 131403519221903) (lf 1026938369496236084) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 1135032458745348196) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358887615) (lf 82473304375316) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14161207443) (lf 125351036878876) (lf 936856480941473860) (lf 14161207443)) (node (lf 1548349) (lf 14362034262) (lf 1548349) (lf 1548349)) (node (lf 141302345441441) (lf 140752723329050) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260711) (lf 6493974572352735019030) (lf 3260711) (lf 3260711))) (node (node (lf 10478020865789331144716) (lf 125352379449372) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217785703672605851654) (lf 1008908578629353530) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 114355853836368) (lf 1958115) (lf 1958115)) (node (lf 3440993) (lf 7674584212968361459744) (lf 3440993) (lf 3440993))) (node (node (lf 11879653543) (lf 9298122879135705120814) (lf 11879653543) (lf 11879653543)) (node (lf 131405532684431) (lf 1144027563506466894) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859795) (lf 107761535320076) (lf 1859795) (lf 1859795)) (node (lf 125351036682245) (lf 103365099356196) (lf 125351036682245) (lf 125351036682245)))))) (node (node (node (node (node (lf 90119) (lf 7516422151) (lf 7674737337554715590692) (lf 90119)) (node (lf 15637749925) (lf 1144009971320176686) (lf 15637749925) (lf 15637749925)) (node (lf 1071971074416623758) (lf 963886876006727764) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389599349) (lf 9396011020) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403045515) (lf 963883578881130574) (lf 8560136028093227171896) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 123151745499188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748119) (lf 139646433362022) (lf 119311441748119) (lf 119311441748119)) (node (lf 1148555360443678910) (lf 8559982885914686996500) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 29139004497941) (lf 12482723868) (lf 17181474884) (lf 29139004497941)) (node (lf 68723570860085) (lf 138552827412566) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589553824) (lf 1022424878290599968) (lf 140752589553824) (lf 140752589553824)) (node (lf 3375413) (lf 1153009475603660822) (lf 3375413) (lf 3375413))) (node (node (lf 12819112087) (lf 8053981212) (lf 12819112087) (lf 12819112087)) (node (lf 117661100425350) (lf 9371972912422530613306) (lf 117661100425350) (lf 117661100425350)) (node (lf 1859755) (lf 14496325720) (lf 1859755) (lf 1859755)) (node (lf 3391845) (lf 6789149504627947126816) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 1144009971319816197) (lf 104464745218086) (lf 1335435)) (node (lf 12550791339) (lf 737332) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573325) (lf 1135023662652244052) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 6789122473134578204686) (lf 8121147495) (lf 8121147495))) (node (node (lf 9961593089371192508422) (lf 117655797940229) (lf 8560226100085774745656) (lf 9961593089371192508422)) (node (lf 3557187619) (lf 8053899316) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 1022435872064864268) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 7231862348601457147924) (lf 3211529) (lf 3211529))) (node (node (lf 14429642899) (lf 102260621656092) (lf 17181573200) (lf 14429642899)) (node (lf 17114325167) (lf 917606) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 1022435873675477028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178821) (lf 1153022669743390742) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 116559910174766) (lf 6509830161) (lf 6509830161)) (node (lf 6107553867) (lf 963882476483821644) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 7674485122781442850828) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 7674674284960909033504) (lf 3457393) (lf 3457393)))) (node (node (node (lf 122887) (lf 14228168788) (lf 8560118009296671146032) (lf 122887)) (node (lf 15906349221) (lf 1144016568389681204) (lf 15906349221) (lf 15906349221)) (node (lf 14295916691) (lf 117655261200470) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 7305739393590442262542) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 125353251962980) (lf 114361826410556) (lf 5435957261)) (node (lf 3825639465) (lf 139650460008506) (lf 3825639465) (lf 3825639465)) (node (lf 123159866671256) (lf 1022418280415428628) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178773) (lf 8560117993903508357140) (lf 3178773) (lf 3178773))) (node (node (lf 14563877015) (lf 1008919572671741980) (lf 14563877015) (lf 14563877015)) (node (lf 1441184869865881632) (lf 7822347331036307374138) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454227529) (lf 15235153968) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490127) (lf 6936768489915630878746) (lf 3490127) (lf 3490127))) (node (node (lf 10773348921001831055364) (lf 9371783754641110941742) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 1135019264605880396) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 84671790792716) (lf 62129454063665) (lf 62129454063665)) (node (lf 3219847) (lf 8560172043696106668064) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1384583) (lf 954865384510095418) (lf 1153030368069730352) (lf 1384583)) (node (lf 34637770711055) (lf 1135020364117164084) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704470204565) (lf 138546787516506) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606975676) (lf 1153030365788028942) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1543675923) (lf 954858784151683100) (lf 118760007204926) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 13825409102) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12913288357932668993614) (lf 124804636852246) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211553) (lf 1153030366190682132) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 125351037190172) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 8412679170193105797178) (lf 125908377182403) (lf 125908377182403)) (node (lf 909387) (lf 1022431477373730878) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 1153029267081691162) (lf 3359067) (lf 3359067))) (node (node (lf 2751782949) (lf 9371873826633658515502) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 113257751461966) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056437) (lf 101164465455116) (lf 2056437) (lf 2056437)) (node (lf 8926216199) (lf 7674593222366639472676) (lf 8926216199) (lf 8926216199))))) (node (node (node (node (lf 548875) (lf 11678031918) (lf 1153040262869221412) (lf 548875)) (node (lf 8560118009301034123428) (lf 1026916380605972526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 1008922871206723668) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566565) (lf 1153049057351761932) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624369291) (lf 1026933973664432206) (lf 8560145035292481929272) (lf 13624369291)) (node (lf 1450033) (lf 138546787336244) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 139646433427568) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304291885280) (lf 6789122476433113088020) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 83418980840616371656237060) (lf 14362001436) (lf 936857580453101638) (lf 83418980840616371656237060)) (node (lf 8389107741) (lf 917594) (lf 8389107741) (lf 8389107741)) (node (lf 843875) (lf 15235022880) (lf 843875) (lf 843875)) (node (lf 3359035) (lf 7305658333195195957270) (lf 3359035) (lf 3359035))) (node (node (lf 12819062927) (lf 837765192095268910) (lf 12819062927) (lf 12819062927)) (node (lf 5436416071) (lf 1144016568390189114) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 140752723837016) (lf 7584194661) (lf 7584194661)) (node (lf 3359079) (lf 1153012774809681952) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 112159112134708) (lf 114360350015526) (lf 1597603)) (node (lf 12685025451) (lf 917556) (lf 12685025451) (lf 12685025451)) (node (lf 123159329751244) (lf 1008923970718351446) (lf 123159329751244) (lf 123159329751244)) (node (lf 7986798679) (lf 720654012013346830) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892722831) (lf 125353251864666) (lf 1153040264211398712) (lf 13892722831)) (node (lf 12550824099) (lf 138546787582004) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 140752723214348) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 91269397528596) (lf 3326217) (lf 3326217))) (node (node (lf 2214797335) (lf 102262634922012) (lf 14496284760) (lf 2214797335)) (node (lf 4228358177) (lf 16912449648) (lf 4228358177) (lf 4228358177)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 1153024868766679062) (lf 3342661) (lf 3342661))) (node (node (lf 123156108083344) (lf 11677777966) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758980291) (lf 112157031874636) (lf 13758980291) (lf 13758980291)) (node (lf 7584210991) (lf 6789068428839538032652) (lf 7584210991) (lf 7584210991)) (node (lf 3424627) (lf 1153022670414479392) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1171591) (lf 1089626) (lf 103365904662576) (lf 1171591)) (node (lf 1062952877965000868) (lf 1008918473160097844) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1744981) (lf 1135024762164019286) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 8560117990604973473806) (lf 2089211) (lf 2089211))) (node (node (lf 9731956877) (lf 1144039658738401380) (lf 118759872987196) (lf 9731956877)) (node (lf 8120639513) (lf 13691043916) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388194831515674) (lf 1022435872601735188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293461) (lf 103364025614356) (lf 3293461) (lf 3293461))) (node (node (lf 12416458905) (lf 1144027563506122780) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 927843785336537146) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 1022424879901212728) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260753) (lf 6936804518712649908250) (lf 3260753) (lf 3260753))) (node (node (lf 15369314469) (lf 8265060175009817395246) (lf 15369314469) (lf 15369314469)) (node (lf 114912724033677) (lf 954876378753957966) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 87970325725196) (lf 974965) (lf 974965)) (node (lf 3441021) (lf 1153030366995988512) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1253521) (lf 1135009369605242938) (lf 1153035865627951152) (lf 1253521)) (node (lf 91277957943850287122137102) (lf 1008922871206674484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9002984002601856041108) (lf 1144052852273938522) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 9530228750) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422773267) (lf 95665565057052) (lf 140750239809598) (lf 3422773267)) (node (lf 103916399648923) (lf 14227816532) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332689952801) (lf 1022420479841370138) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178789) (lf 9932881940) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025421) (lf 1026943867054456860) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276495052932) (lf 9371909862027747311674) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 614443) (lf 1022431477910601798) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 127553684439066) (lf 3490139) (lf 3490139))) (node (node (lf 3288670245) (lf 9371900848231422787630) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644899552838074382) (lf 9371954909019137376334) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056439) (lf 7305757406889440149516) (lf 2056439) (lf 2056439)) (node (lf 95666437472284) (lf 8560081973902582349860) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 1138821) (lf 963865986695086126) (lf 6789194543922755797030) (lf 1138821)) (node (lf 3154468875) (lf 1144009971320274990) (lf 3154468875) (lf 3154468875)) (node (lf 62127843418185) (lf 1144030862041104468) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852564533) (lf 1153002877996924942) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000833945388945089052676) (lf 1144027563976278094) (lf 1153029269094957112) (lf 81000833945388945089052676)) (node (lf 7583703081) (lf 123152819290164) (lf 7583703081) (lf 7583703081)) (node (lf 1108004270019068054) (lf 1022401787203895308) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227907) (lf 7305631310497920057364) (lf 3227907) (lf 3227907))) (node (node (lf 116558232961156) (lf 835612) (lf 17181491270) (lf 116558232961156)) (node (lf 1564735) (lf 15033221216) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 140754333990944) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 1153018271696814102) (lf 3506491) (lf 3506491))) (node (node (lf 104464343318670) (lf 95663551840302) (lf 104464343318670) (lf 104464343318670)) (node (lf 5973286981) (lf 927853680941187148) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 2097403) (lf 7315693645) (lf 7315693645)) (node (lf 3506535) (lf 7674638256163890004000) (lf 3506535) (lf 3506535)))) (node (node (node (lf 172037) (lf 116553870114823) (lf 17181229094) (lf 172037)) (node (lf 12684976269) (lf 918836583665713204) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 1135024762163773526) (lf 1728595) (lf 1728595)) (node (lf 66528440164409) (lf 7305658328797149446158) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 7600842263877932630150) (lf 8926462042) (lf 140749837156408) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 116560715481146) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509781) (lf 1022435872199081998) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 7674638249566820237332) (lf 3260685) (lf 3260685))) (node (node (lf 3825410069) (lf 112156226453532) (lf 1153049062452035672) (lf 3825410069)) (node (lf 4094107697) (lf 139654889193596) (lf 4094107697) (lf 4094107697)) (node (lf 1908841) (lf 15235072038) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 10067099670) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 139649654702126) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1026932872072429644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735119) (lf 7969660049559096819724) (lf 8523735119) (lf 8523735119)) (node (lf 3375481) (lf 103364830920736) (lf 3375481) (lf 3375481)))) (node (node (node (lf 204817) (lf 835589) (lf 7674701315354766327856) (lf 204817)) (node (lf 1062952877964951692) (lf 1135019264605519924) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12544308436063486623764) (lf 1144037459110920282) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14020088513050675347516) (lf 1153024868229808142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805715085) (lf 138547391594608) (lf 17181409340) (lf 10805715085)) (node (lf 12416516248) (lf 139651667968076) (lf 12416516248) (lf 12416516248)) (node (lf 69825498701915) (lf 1022405086409916438) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7969849205141493235732) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 1026937269984591900) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 7896161328929044070458) (lf 1613893) (lf 1613893)) (node (lf 15638233256) (lf 15235219512) (lf 15638233256) (lf 15638233256)) (node (lf 3490133) (lf 1153022670011826202) (lf 3490133) (lf 3490133))) (node (node (lf 10847144904496058220550) (lf 918829989548884014) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 936861435992506508) (lf 963883576800755790) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 7231862344203410636812) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 1153035864554209312) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1138699) (lf 963882479369502796) (lf 17181311024) (lf 1138699)) (node (lf 97318524477583) (lf 1144030862041055284) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775721031) (lf 125352379465828) (lf 52232775721031) (lf 52232775721031)) (node (lf 115457101795695841518534718) (lf 1153049057485979662) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14161191059) (lf 116553870114844) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 14228062292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457250336) (lf 15234973722) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309861) (lf 140747421237268) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 1144037459110920220) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630151028807) (lf 102262635184186) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056429) (lf 1044959921408114758) (lf 2056429) (lf 2056429)) (node (lf 3318163) (lf 6493992592248802672672) (lf 3318163) (lf 3318163))) (node (node (lf 7046832169) (lf 963865984614711342) (lf 7046832169) (lf 7046832169)) (node (lf 114912858267791) (lf 1135020364117442638) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056419) (lf 104463000387596) (lf 2056419) (lf 2056419)) (node (lf 229383) (lf 8560118002699601379364) (lf 229383) (lf 229383))))) (node (node (node (node (lf 1138823) (lf 95666438012974) (lf 6936804525309719674918) (lf 1138823)) (node (lf 1400995) (lf 13690830900) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 1026937270790029396) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443547861) (lf 6789077437138304417806) (lf 16443547861) (lf 16443547861))) (node (node (lf 13758505101) (lf 117656670388310) (lf 891813887597920312) (lf 13758505101)) (node (lf 11879702673) (lf 125351842578484) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 1022420478901846028) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 8560009907512451268628) (lf 3514795) (lf 3514795))) (node (node (lf 10256777027746147745798) (lf 17046683676) (lf 8560262142076933308496) (lf 10256777027746147745798)) (node (lf 69823216705583) (lf 139653010145376) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1022425978070679588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 7969822184643240591382) (lf 3408193) (lf 3408193))) (node (node (lf 2214830105) (lf 1144009971319865390) (lf 2214830105) (lf 2214830105)) (node (lf 7047159881) (lf 954875278034370636) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 6493893502061884063756) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 1153018272367902752) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 8926462004) (lf 7231952435987167510576) (lf 1220741)) (node (lf 12685025421) (lf 1026922976333217844) (lf 12685025421) (lf 12685025421)) (node (lf 6107586627) (lf 9371954913417183887446) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466033208) (lf 96766553096206) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473615) (lf 123154228707424) (lf 104466221613116) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 12483084346) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687700) (lf 1022401787740766228) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211535) (lf 6936804515414115024916) (lf 3211535) (lf 3211535))) (node (node (lf 5973155865) (lf 1135019264605519900) (lf 140753058463838) (lf 5973155865)) (node (lf 1441185969646010416) (lf 8265060181606887161914) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243913) (lf 1022425978875985968) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457357) (lf 1153049058022850582) (lf 3457357) (lf 3457357))) (node (node (lf 8338730055520019054755) (lf 837765194242801710) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 112157703061580) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 5903633720499123699724) (lf 17114718383) (lf 17114718383)) (node (lf 3473785) (lf 7674701306558673305632) (lf 3473785) (lf 3473785)))) (node (node (node (lf 598057) (lf 983047) (lf 107763951239216) (lf 598057)) (node (lf 34637904994343) (lf 113255738097716) (lf 34637904994343) (lf 34637904994343)) (node (lf 117112149942421) (lf 7517028442) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719037) (lf 7305793436785970806798) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14027071633) (lf 139646903238776) (lf 107764890763326) (lf 14027071633)) (node (lf 94905178124558541550665770) (lf 123159127523406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938767) (lf 1022425977131155478) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 107762072190996) (lf 3277083) (lf 3277083))) (node (node (lf 12550627475) (lf 1026938369496236060) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 954865383637680186) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893027) (lf 1022425979681292348) (lf 893027) (lf 893027)) (node (lf 3490135) (lf 1153024869035114522) (lf 3490135) (lf 3490135))) (node (node (lf 92370185240710) (lf 8265069182209072152622) (lf 92370185240710) (lf 92370185240710)) (node (lf 1695823) (lf 9371909873022863589454) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 96766418878476) (lf 811059) (lf 811059)) (node (lf 3473791) (lf 127554087092256) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9597722763) (lf 112159112429644) (lf 7674692312553558081592) (lf 9597722763)) (node (lf 105015105904783) (lf 117654589980724) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038939215151174) (lf 1144039658134306916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310388927) (lf 8559964871516177481748) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013756563) (lf 6845530140) (lf 8560226106682844512324) (lf 12013756563)) (node (lf 4094124085) (lf 123159664394326) (lf 4094124085) (lf 4094124085)) (node (lf 141302345375905) (lf 1022407286104293408) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 6789122477532624715798) (lf 3309863) (lf 3309863))) (node (node (lf 10805797015) (lf 1135032458745249820) (lf 10805797015) (lf 10805797015)) (node (lf 98531217821732469624815622) (lf 9298167921729048674362) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 124808529166416) (lf 2056431) (lf 2056431)) (node (lf 3473761) (lf 90170691190816) (lf 3473761) (lf 3473761))) (node (node (lf 12416524455) (lf 1008901980485795886) (lf 12416524455) (lf 12416524455)) (node (lf 1071971074416656582) (lf 963886874530332756) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859763) (lf 8560172032700990390284) (lf 1859763) (lf 1859763)) (node (lf 125353251864604) (lf 8560136017098110894116) (lf 125353251864604) (lf 125353251864604)))))) (node (node (node (node (node (lf 548871) (lf 8053293061) (lf 8560181053094384680996) (lf 548871)) (node (lf 12416589993) (lf 1008901981559586862) (lf 12416589993) (lf 12416589993)) (node (lf 1071970524325265550) (lf 963886876543598676) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131109) (lf 127552744914956) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476787339) (lf 963883579015348302) (lf 1153024871048380472) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 6845841460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415303) (lf 138546787582054) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304359002337) (lf 1153006176934510612) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 46732801187861) (lf 13690830876) (lf 140750642462788) (lf 46732801187861)) (node (lf 68723570860061) (lf 139652339056726) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214162190496) (lf 1022425977802244128) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391797) (lf 6789140491931134230550) (lf 3391797) (lf 3391797))) (node (node (lf 12819112079) (lf 138546787581980) (lf 12819112079) (lf 12819112079)) (node (lf 117661570228358) (lf 102262635282490) (lf 117661570228358) (lf 117661570228358)) (node (lf 2056395) (lf 15235481688) (lf 2056395) (lf 2056395)) (node (lf 3424613) (lf 7674593220167616217120) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 1144009971790233646) (lf 1153025969352065062) (lf 1597579)) (node (lf 12550758563) (lf 15033172020) (lf 12550758563) (lf 12550758563)) (node (lf 114912858316945) (lf 116556286525524) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 7305631307199385174030) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723237347941498886) (lf 117656670634070) (lf 1153035866164822072) (lf 81605370723237347941498886)) (node (lf 3959840803) (lf 138546787434548) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 15234859020) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 7674584206371291693076) (lf 3227913) (lf 3227913))) (node (node (lf 963853893275631750) (lf 1008908577555300380) (lf 1044949469739335760) (lf 963853893275631750)) (node (lf 139650796044462) (lf 983142) (lf 139650796044462) (lf 139650796044462)) (node (lf 8707908163813707907236) (lf 15235055652) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195205) (lf 103364159832086) (lf 3195205) (lf 3195205))) (node (node (lf 10625756950164750401552) (lf 117659421818926) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6107521091) (lf 963882477289128012) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 78074720927756) (lf 7584211047) (lf 7584211047)) (node (lf 3482023) (lf 101165807632416) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 14362001413) (lf 1153022671488221232) (lf 188423)) (node (lf 15906152589) (lf 927853678659469364) (lf 15906152589) (lf 15906152589)) (node (lf 14430134467) (lf 117655798071382) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 7674674275065304383502) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 125353252028516) (lf 936852082894962748) (lf 3288604689)) (node (lf 3825639449) (lf 117661435084876) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844703002698) (lf 1022420479438716948) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195157) (lf 1153022669609173012) (lf 3195157) (lf 3195157))) (node (node (lf 10805780629) (lf 1026933971449659420) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 7896134307331279798330) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 124806381682736) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178833) (lf 96767358402586) (lf 3178833) (lf 3178833))) (node (node (lf 10773348927599102173188) (lf 7600977388355065577518) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 114912724082829) (lf 1144026463994839116) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992464) (lf 6493974566855176880140) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375485) (lf 7674737335355692335136) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1187973) (lf 1026922978548154426) (lf 114361021104176) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 1144027563506122804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098997070630109380) (lf 139646433362010) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153060609606910140) (lf 114358739402766) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1812111379) (lf 95663551791132) (lf 12751454270) (lf 1812111379)) (node (lf 105016045559987) (lf 138552290541646) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 1044959918186889238) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 114359142055956) (lf 3244321) (lf 3244321))) (node (node (lf 33537319477275) (lf 7516930076) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377247941) (lf 963872582355566650) (lf 125908377247941) (lf 125908377247941)) (node (lf 909355) (lf 15235268670) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 114359544709146) (lf 3391835) (lf 3391835))) (node (node (lf 3288670247) (lf 7896161322331974303790) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784527) (lf 1135020364117262414) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007267) (lf 8560117989505461846028) (lf 2007267) (lf 2007267)) (node (lf 125353386082309) (lf 6789194542823244169252) (lf 125353386082309) (lf 125353386082309))))) (node (node (node (node (lf 286739) (lf 918829990421299246) (lf 127554355527716) (lf 286739)) (node (lf 1400875) (lf 95665028644910) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 116555078385748) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566549) (lf 7674512145478718750734) (lf 8389566549) (lf 8389566549))) (node (node (lf 7453250302387237781643) (lf 113258624057422) (lf 1153025970560024632) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 139646433181748) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116066455) (lf 1022395190134030348) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304291885280) (lf 6936696429023057936404) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 117108257235091) (lf 737308) (lf 8560226107782356140102) (lf 117108257235091)) (node (lf 68723570810909) (lf 983130) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876195) (lf 124805307940896) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 96767089967126) (lf 3391803) (lf 3391803))) (node (node (lf 12819030159) (lf 918829986595897390) (lf 12819030159) (lf 12819030159)) (node (lf 5973286983) (lf 7896134317226884448332) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 1859678) (lf 8389533805) (lf 8389533805)) (node (lf 3408231) (lf 6789194540624220913696) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 113258757996596) (lf 936839988267057190) (lf 7158066364012550996100)) (node (lf 11879669901) (lf 983092) (lf 11879669901) (lf 11879669901)) (node (lf 114912791199888) (lf 117654590013526) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114783959) (lf 8560009904213916385294) (lf 17114783959) (lf 17114783959))) (node (node (lf 11745222795) (lf 7516930053) (lf 12348801080) (lf 11745222795)) (node (lf 12550824083) (lf 139646433427508) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 1022405085873045518) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178765) (lf 6789194534027151147028) (lf 3178765) (lf 3178765))) (node (node (lf 3825410071) (lf 927853678659469340) (lf 127557845188696) (lf 3825410071)) (node (lf 4228325425) (lf 17046683760) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798918) (lf 1022425978204897318) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 104463671476246) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 11677859886) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 112157702963276) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 7010429357724455305228) (lf 8523735143) (lf 8523735143)) (node (lf 3506547) (lf 7010609512704666730528) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 737287) (lf 846773493277622320) (lf 1237127)) (node (lf 1062946280492531852) (lf 1026932871938015284) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 48933972369429) (lf 1144031961552978006) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056379) (lf 103363622961166) (lf 2056379) (lf 2056379))) (node (node (lf 10805715087) (lf 8926396518) (lf 972880879913992252) (lf 10805715087)) (node (lf 12416516248) (lf 13691125836) (lf 12416516248) (lf 12416516248)) (node (lf 104576584825607806998102042) (lf 15234924564) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326229) (lf 846758100114833428) (lf 3326229) (lf 3326229))) (node (node (lf 14563942553) (lf 963886874261880860) (lf 14563942553) (lf 14563942553)) (node (lf 13624729795) (lf 927843785873408058) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 1022425979412856888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342673) (lf 7674674281662374150170) (lf 3342673) (lf 3342673))) (node (node (lf 1026913085091496068) (lf 8412634127599762243630) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306155323533) (lf 9371900865823608832078) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 720652912501719052) (lf 958563) (lf 958563)) (node (lf 3473789) (lf 114359947362336) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384593) (lf 1144016568994218042) (lf 1153040263674527792) (lf 1384593)) (node (lf 105015240155307) (lf 116555749425204) (lf 105015240155307) (lf 105015240155307)) (node (lf 1098995421161226388) (lf 1026943867188707424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529086) (lf 127552879132686) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 426012) (lf 1153049060707205182) (lf 10134659219)) (node (lf 103916399583387) (lf 123159530176596) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287299617) (lf 1022425977399590938) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 127553281785876) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 123152148201500) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 1008908577555562554) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133264657432618) (lf 1022435875957178438) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539291) (lf 17181130778) (lf 3539291) (lf 3539291))) (node (node (lf 3825541157) (lf 963865983809404974) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300615) (lf 1026933971584057422) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023651) (lf 103363488743436) (lf 2023651) (lf 2023651)) (node (lf 95666571690012) (lf 1153018272636338212) (lf 95666571690012) (lf 95666571690012))))) (node (node (node (node (lf 1204357) (lf 95666437832750) (lf 96768163708966) (lf 1204357)) (node (lf 3959775267) (lf 1144009971320356910) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192781) (lf 8412724220483030745172) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852433461) (lf 5903633721598635327502) (lf 7852433461) (lf 7852433461))) (node (node (lf 9887797105876965343236) (lf 1026937272199315540) (lf 7674737348549831868472) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 1135030259721961524) (lf 7583703057) (lf 7583703057)) (node (lf 9076770979996205891734) (lf 1022407284762116108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 7674566191972782178324) (lf 3260675) (lf 3260675))) (node (node (lf 116558434312324) (lf 917532) (lf 140750776680518) (lf 116558434312324)) (node (lf 4228341807) (lf 15033303136) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1022408385884373028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 6936804516513626652694) (lf 3522875) (lf 3522875))) (node (node (lf 104464343285902) (lf 1026916379263402030) (lf 104464343285902) (lf 104464343285902)) (node (lf 7047028805) (lf 927853681478058060) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 127558583386206) (lf 8389501005) (lf 8389501005)) (node (lf 3359083) (lf 96767761055776) (lf 3359083) (lf 3359083)))) (node (node (node (lf 303109) (lf 125353251864628) (lf 140748629196838) (lf 303109)) (node (lf 12685025445) (lf 954865381221548084) (lf 12685025445) (lf 12685025445)) (node (lf 5839167571) (lf 1144031961552732246) (lf 5839167571) (lf 5839167571)) (node (lf 66527500640313) (lf 91268994875406) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 138547391594586) (lf 1153049060304551992) (lf 1187857)) (node (lf 33538930286613) (lf 117660227125306) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441764505) (lf 15234875406) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293453) (lf 96766955749396) (lf 3293453) (lf 3293453))) (node (node (lf 5972893717) (lf 1008918473160097820) (lf 15570108510) (lf 5972893717)) (node (lf 4094107681) (lf 7600977394952135344186) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243941) (lf 1044959919260631078) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293511) (lf 127553416003606) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 7527109347266800336942) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1026932872743518284) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 81373255860236) (lf 8523735087) (lf 8523735087)) (node (lf 3408249) (lf 846764697184600096) (lf 3408249) (lf 3408249)))) (node (node (node (lf 335889) (lf 1089638) (lf 104465416306736) (lf 335889)) (node (lf 1433647) (lf 1144026463994478644) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 125351171489882) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436586065756220) (lf 7231979438893234110478) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11879456909) (lf 139646903238768) (lf 1044938474623057980) (lf 11879456909)) (node (lf 12416516248) (lf 116562057658446) (lf 12416516248) (lf 12416516248)) (node (lf 53332690001999) (lf 1022408384944848918) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 104463537258516) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 116556286296092) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 954865381624414266) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908904) (lf 1044959920468590648) (lf 1908904) (lf 1908904)) (node (lf 3539285) (lf 7010609509406131847194) (lf 3539285) (lf 3539285))) (node (node (lf 96218610196643) (lf 7822347324439237607470) (lf 96218610196643) (lf 96218610196643)) (node (lf 1062963875027697804) (lf 963883577471844430) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 6789194529629104635916) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 118757993938976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 112159112249420) (lf 140749300285488) (lf 1006739467)) (node (lf 105015240155279) (lf 117653784674356) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775720983) (lf 1135032458745266276) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358953199) (lf 5903633724897170210836) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10403111059) (lf 6040223772) (lf 1153030369411907652) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 138552693194836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345441489) (lf 124804905287706) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 1153049057888632852) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799962132) (lf 125351171489820) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 56630687948871) (lf 1135009369000984634) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 1022435876628267088) (lf 1941707) (lf 1941707)) (node (lf 3375457) (lf 6789140497428692369440) (lf 3375457) (lf 3375457))) (node (node (lf 7046897705) (lf 963865985285799982) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967695) (lf 1144027563506401358) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 855760901323079692) (lf 2056403) (lf 2056403)) (node (lf 1105948) (lf 7305757420083579682852) (lf 1105948) (lf 1105948))))) (node (node (node (node (lf 1204359) (lf 95666438078510) (lf 8560118003799113007142) (lf 1204359)) (node (lf 1532075) (lf 13825065012) (lf 1532075) (lf 1532075)) (node (lf 101553310987325458780586000) (lf 1026937271326900308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 138554908639444) (lf 7305586271203111387150) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 918813498284261508) (lf 1026938371710943318) (lf 8560181064089500958776) (lf 918813498284261508)) (node (lf 97318457376912) (lf 125352379449396) (lf 97318457376912) (lf 97318457376912)) (node (lf 53332287348821) (lf 1022421578413490188) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 1153009475469443092) (lf 3547567) (lf 3547567))) (node (node (lf 1252047977019793414) (lf 918836583665713180) (lf 1153040265822011472) (lf 1252047977019793414)) (node (lf 12819325103) (lf 15301656676) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 936838889090973732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 101165136543766) (lf 3473729) (lf 3473729))) (node (node (lf 2214830097) (lf 102266258800686) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 954875278705459276) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 6936615359831718608908) (lf 16980484301) (lf 16980484301)) (node (lf 3375473) (lf 6936804522011184791584) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1351813) (lf 12483338298) (lf 7674674293757002055728) (lf 1351813)) (node (lf 15906349233) (lf 102262098051124) (lf 15906349233) (lf 15906349233)) (node (lf 6107586579) (lf 1026938369630568534) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543862660726840) (lf 8560081961807954444302) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5435957263) (lf 1135030260326170720) (lf 855787289602146364) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 12483166266) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905638552) (lf 1022407285298987028) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244303) (lf 7010591491709087449108) (lf 3244303) (lf 3244303))) (node (node (lf 10268893333) (lf 954876376337989660) (lf 10268893333) (lf 10268893333)) (node (lf 1441185969646010400) (lf 918836586081779770) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 62129454243881) (lf 936845486160740400) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490125) (lf 87971265249306) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 837765195048108078) (lf 1351717) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 112158239932492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040714415) (lf 6124994649384040972300) (lf 16040714415) (lf 16040714415)) (node (lf 3506553) (lf 104464342564896) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605869320014184452) (lf 16912523388) (lf 1153029268558086192) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 1008919572671742004) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771141) (lf 8053899354) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304224653501) (lf 7674728318260832927758) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14027202705) (lf 11677319196) (lf 882809986878046270) (lf 14027202705)) (node (lf 94905178124558541550665754) (lf 125358150811726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 1022431474689376278) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 8560172037099036901396) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 117654589980700) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943860034904068) (lf 9371900854828492554298) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893003) (lf 1022431477239513148) (lf 893003) (lf 893003)) (node (lf 3178841) (lf 7969849208440028119066) (lf 3178841) (lf 3178841))) (node (node (lf 95668787273862) (lf 927837187595681838) (lf 95668787273862) (lf 95668787273862)) (node (lf 44535523139655) (lf 1008919572671840334) (lf 44535523139655) (lf 44535523139655)) (node (lf 679987) (lf 1153018271025725452) (lf 679987) (lf 679987)) (node (lf 3506559) (lf 17181179936) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10403029131) (lf 112159112495180) (lf 7969840217733447778360) (lf 10403029131)) (node (lf 131404458745999) (lf 117655261069364) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151126) (lf 1135032458745413732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118619886) (lf 1153003977911222292) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14161240211) (lf 7516618780) (lf 1153035866970128452) (lf 14161240211)) (node (lf 4094124061) (lf 14362132566) (lf 4094124061) (lf 4094124061)) (node (lf 140752589619408) (lf 1022408385615937568) (lf 140752589619408) (lf 140752589619408)) (node (lf 3457327) (lf 7674566193072293806102) (lf 3457327) (lf 3457327))) (node (node (lf 10805797007) (lf 1144039658134208540) (lf 10805797007) (lf 10805797007)) (node (lf 118211393151171) (lf 9371954898024021098554) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 1044959922079203408) (lf 1958091) (lf 1958091)) (node (lf 3490145) (lf 8560027928508030550048) (lf 3490145) (lf 3490145))) (node (node (lf 15637749927) (lf 95664357457966) (lf 15637749927) (lf 15637749927)) (node (lf 936862535504150670) (lf 8265105231896812109908) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1728691) (lf 114358605185036) (lf 1728691) (lf 1728691)) (node (lf 125351036682247) (lf 1153024869706203172) (lf 125351036682247) (lf 125351036682247)))))))
set_option maxRecDepth 524288 in
private def p30224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409a93dcec702c63d52926c0270766493293ccdf51dae05bc7df5277876602c40475275829e06b2939c16302de3712938c151059d3d8e1d584029dbb3bb40b78e048043019401081ce9bf73b747b181691bf5196e321865aa4df45043c1466f8c8619ba936c60d0b2619563218654a4d73ffc76982b9210d45161d29144a287450c19f46578c86195a8a8c21322a149a674f81691ba5499e116858aa33710ec26f84c88cdf19548cd866e8e871e9c3a1470d89be19b232dc65b0e1949963e992638d3e0cf2241c4830c0149861588600a4bf1bfc389516fa2de178292ec1e51a6d30f661e805ea4b7017c61e8098a4b3459c38d4789807a0104236849d09e11aee3d38788814b01143e186bb0149495e02280a4a4ab16bc29746a78f661a9c02f46eb8e9e069c38c86eaa4531084914805ea45f017c91781c29ad30cc46b452538912065a928c75f0da31f0c368523b829a48ea3d5c7cb0f561782921c1a724861b52363c7c50d8d30f691e86a497db039408e4bd397a6134426984d517b92f4e5e98bed09ba30f25e9c4df09c22f4a5efcbdf09c630b2927cc3709ae2fa28c8c4d909b62f42358d1910d6149361c28406a4970a8c51852498c2a1eb63dd87ad0bc11c1e3e58706a48f1b8c922c7c30d75490e3d986e6a4830c64561523f8e9248f63e286b0a477036c039523981ba01ca91bc30b060228f291ac6b10f8a1b4a919c75108a948c602f81c5245f1bbc352522d89661aa602f86a90ec148ae02f842324531a9c3d9874aa44f013414546f18f661bc2466c8cb119a01ca912d1430679488e0a880728edb18ac26f843b09921db43c087150fbe0b842b3867488e304bc09e847e88d311a42f48470a4430d441a584668e2f1c5c391876ea2cb13d43b2d1650ec9467e325919e8ce7191c26a83190ce51d6e3dd875aa43f43fc28b900a8e8b1e043a2521da20e145c80947d58e461c5a3c9c7a70f2519be3ea870d0c8a19bc2ec82dca437459c3e3521983a217241468282a42f139c34952158876134426352138eee13d2908c64f0cc617ac179520f8a6e36428d4c50d2351483631485af0cd9473e1bb852e8eff1dfc8e7520b8a6e1722904c20705ad481e1d583d2a40b1aa402f5203840a155a8fcc43b08fd468e25a91f88d431a84336479b8b5219b22b7c79b0add1f26317867e8d371a6c3e44767881a172a350c6470faa1f64350869b0f8e1d9c8d1855f0cb146ee32383a30b2e46ea900c2250b1547fe3278225064216f434285f305f147f60598402a3f70d9c1e951dd8c8e1dfc8ee91cea3f3110424a51f78bd617fc23551f58c9e089419085bd05e617cc34251dd8eca19b435085cd23b947ce3eb8764a39f191c26584c90aca473a8f8c6450ce547be3bc84f48eff190c3ea87d90d421a6c3e3876723dd1a7634e877ea3df132c264855f0ba2194a8f6c6892271111630d846a8887110c222802e8933193c1918684892712642f88492a3d70ecc1d8802ea3d3191432991ab23cf191431485af0cdd14ce2868532a3cb0eac8df51e383fe07e429251b58b0607fc0fc91b4a3c3144c0ed47978d421e5c2b751df8d3a1db28eec7c70ca5476e2cb84e10c8a476432987c70d421d943ea9158a3b313841d285b50c8a17342e8866d22c6131a8ebc7cb0ecd47561d783ad005d458e8b18766a3a70c442d0824c84e709cc14f51d18a6e14c28e7c5d70cd947362888513005d472e31584e30cd91cf63d3873ca393167c33351c78812100a8e2c5c923871f243e587a0a38345043cf51bf8b46461a8dec3a30c8a46ee3ec869b0ece1f5435087c70ca6174426351b98b5246de322866ea36b15dc1d583b10a4a149c30e83689db7143c30c85990a4937e67e08edb02de37e28d9c1b903c146c60598225063e0a1a8d7c225050d46b6287859d230d46ae8cd87d48f231eec3c842d385a615ba8d4c3770a65469e06b829ea34b15bc3b587a70f35468e32384c70ba2195a336c6450cd9468620485c6a33f186c330519d8eca466e3eb87c68dff1e9c37f46a98f3a1aa28ccc34b0705465e01f81f90366073a8cac0db0359076602881fb04e607628c9c6c723231f1437240f581ea03cc300518f87e610ba8c6c5f30bfe12428c5c2050aa94626028821b043a076a7e1cfc31f8a0e4c7e94fc387360e5c7e151878c9e087c2c551858756162a8c1c00b0002070a8c0c0f1022145fe0788149022145f60298072a2f73f8c2e28fd48ddf1f14377517983f201440d981dca2ef09cc8bac05103f6077a8b9c00d000a000402f83790d461cbe3e1872e8cb71a843e3865aa2e3192c2cc86190cc515762ae865b0f8e1a8438687a905ba15ac2f0455d8aba15842f082dd22df1eb43dd8710a2db03bc08a44bf80da12fa8b5c1a109e545a62df8406a2cf1f5c38651658fae1dda8b1c69b0fb145861bf802ea2bf102c27a515d832609dc0c845238a1e148a8adc6d50f661afa8acc6450b6a0e9433685d7098d1c863f083410d3f1a7c3905157a2821dda8aac50f06ce14aa8a6c2df0ba645328a9c7d90e1f1f2c387515185460b728a7c40b09e1453617085610ca9452e32287650ece1a8434d87c70fb2194c2ad866c8f331aec3e1874685a71f2c3cc42d185a601c41685149894a189c8a3c60b059218f28a2c6470872131a8a1c71b22831f5c3ea513f8c3619a21c4c34f0711) (ReplayFast.packedGroup 6 0x2ea29a6c1f124094d2e30286568d6b1ad4365534985460bf416f534780da0a7a1e1c3a307854d160838456a68716dc5035341861229ba99fc6230ce11dee3bd84f2a67b4cf460284a718914cf6252849f184d4cee15082f6a67316841888662a66f165c32c44c78bae15942635335969a102c59f53338b020be2998c1bf0a354cbe2b682e4a65b0c143d7532b84360a1a994c21b0b154c9e21c84c8864316f41908684a64b080414f532385da1802114c22905ed4c5634086830be64c52990c569098d283e2db8a0e8edb055c3b652df8c224b7a98fc4a108a54c7618786110cad4c6e35386bea63301c426253178b12094298ac58105e54c4e23584690c3a0daa988c44108d54c3e0a682d4a61b0c3432c530b80da10ca122c2450b154b6621b92d8a6131b1c35153078b3a14aa982c06d09894c0e2cd836ca60316fc2c552ff8c56127c338915709e54bf610f82f2a5f7194434952f78c464bda306c5930c1a194a97cc15305f14bde302914ba296131c2af85650ca646ac33652f5894a13ca391c7230e954bce8a084c70aca19b2978c02505614bbe8d58654a5db041c18784570caa1d543e852eb859242b2974c34b07014b9e3b484c6a5cb110423352e385f60bca970d1d7098d4b7e1878654a5bb0d6496dc71900bd4b66250847ca5af166430c8660a5ab1eec31c92d38eb21ed2968c22505154aa62cc92a8a59f1a6c3db52cd8852141a965c1510985154e1058552a593181c29c863aa58f082c2ab52c58ee21da2111c2870512088c0ee52c388fa1d6c3b452c18292044295fc22505e54af62b88522a5770bec17a52b981ea044295bd02720ed4ad629c91bd8b2a46f2959c4250a094ac68ce8654a55f0474956c6d10d2d4aae30e8522a553186429151fb884a0eac2cd91faa54f10941d583fca54b07fc141478d87461e32951c5bd0f914a862de8682a53f1d94279529d88a61d543c5529b8b2e194a94cc59b0c3a0d9c291529384264a4a94bc599233d4a562cb923b233a194a949c3070caa4a0690d82e0a4fb1d0c3b5525b8b761f2292ac59f0cc1493625384f0a47710ec90ac3a3098d473e1d284c6a37b0d5c28c519b894a18e28c1c2090aad45662dd867e8e831d043ad847c87ff15fc1ff515186960e128a6c4a10c712fb602592928faf00cc92d455d8c8615723e5c50f24f91f1600e924c8edb19243b647c38c8645323ddc62d239d1ee62c791bc8f6713848ac47b18a1a4a023d7c64922a11ea60238bec8f4f143492a47a5840e48ea3cec64523351e3632392148f0f07b48c1478584060b3a170c64905c114662858518821300d4084452f8a1a14ba0e2c0370389070e01b81c286b700e41ad435980720d621aec03906b9025e0198096812700cc04940958066025204cc03301310476023811c823f011c08f411b808e046a051c0450145029e02280a68153011405441d5809207520e9c04903a5043601a810c86bf00e41af41c7806e071a085c03502150dee025837a86fb012c1be437980960de2338c6450ce114c628685308f031f2c3c246ab8fae1aaa3acc7d70f191d363eb875880271e74009472b8f3a1caa37dc79d0df51bce3ce86f28d6b1e7435a46c18f3a1b0239ac79d0e991cce3ce87348d2b1ecc34a47298f661ca237cc7b30df11b563d986d48d931ecc36447238f661cca385c7230e151b8639186e08ebb1e043ae47558f021d5239fc7810e7d1b7e3c086de8adf1e9c2b747758f4e1e923b8c7bb0f711c263dd87088ea71eec3a9472d8f761e1a38cc7190e591d8e38c87628e9f1c643a747398e321ce2380c7750e011bf63ba86fc8deb1dd437a47278f8a1c9a381c7c30ee11bde3e186f68bc31ec42f046ad8f5e1782355c7a90bc10aae38182aa80bf1ab402f46a58d56017a351c6a500bd1a5e351805e80271a5c00946998d32004a34ac695002547462d3850d23a10b7632482dc85cb192417242df8c920b7a171c64905c5194e32186528cb3190c32c46758c8a19d2265c6470995133e32384ce898f191c26344c98c8e1322266c6470999146e285851a8a3b142c28e527f80a649fa3e4c64d0f9146ce02891b2a27f192c89f51e38a1e478a8dac06b236946660299198a3a7087c8e951b18b7e46c28e4c64b2391472e2da91caa2ff00f48bf5181807a46020edc05103b5077602881dc83c301440f0438580a60e121c1c05307050e060298380870f014c1c3438980a60e22340c64d0d011a0e32686828cff193433f46858c9a1a120efc05103bd0be632782f88ccb192c332409f8076027a0dec51303790d4e2888352822b00f408a4113807a044a088c03d022102d602680b4a2db00f48b64127809e049a08bc03d022d149628785248a53143c29441cf807e073a1b5c04106d50da6020836886df01041b7436d80820db21b8c04106e10bce32782f285eb193c17a42f78c9e0bda293c50f0a4d14ae287852a8cd3192c33446678c96199a331c64b0cc519863258660804300fc01051e180a24782949c38d24514a46043928f8112162a946d0390b8a40c2945c7b50c713be683c906f0c6e411a6decdbd1cee05a477c42298b0a08a411386012513111c224802ea50f16142c1808f23994a167dd90870676414a941c02b00460ed2940c5af0a6149fe1f7834f070549f62898585039e093a813d0b506763f8272dce5b04be)) (q (ReplayFast.packedGroup 6 0x3e7483684eb08664e4c83741a3814a047c27381a3104213b427593d3083b1074261807100da0a7c83a441da0de447c6c6841c9fb30364218482189ce3e7406b88211faa13a47ec93d3053e3f3603884c29043344c20ec0d70c9a4ef411785bb276e10ca0d1c0a5023e139c0d180b7034a10747ce8dd31faa02e47188f15053e4ef4038820903f6081c1fa84c31fc63e347d68fcd27aa3f620d1c0a520ea068c4108dd3274a38c27c0c071268d278608d800f03a520860d181a11c124e7c73841a3814a193427380d11e2a0a7c10381a31bd2374c656833709da37cc701823f045a4ef41f885bb0b15068e0688f15053e07ec100820903c602940d181a11fc63e047c686f10d66025c03a8079016a3d0c2dd818d0d05068e0688f15053e07ec100820903c6029404c86b303463f8c7c08f8d0de31bc437c81af2799068e068811f09ce068c27684eb1042278278ac5bd04ee1a0a4f0d18308620e1c88f912b2222130c025839102a2429c0fb87d6904300cc06885bb0d0609dc8ba829f00e2078c10482010132130c80686b3206644d40d786f1009207142a286a6869f05340d640a5a7a644cc4f08821023e0d3c03780b701b6035406785571e2a4f1c14882950b8a447c7018e6b006601dc052930f214d0296022839d0c6e04f44fc869709ae02921a7d13313c2208408f84e7069e4f440d653d588ea18dc2968c46a7a301c40a68557053e4f1c78a85c50522447c88890a708ea18dc4fc434f870e0e142dd834f27a944ce08f84e72785278608f84e727862784410811f27a644a4899841709ce4f2c78a829113aa12944e549e19042047c27389e104ae0a449e18f1509ce4f2a4f0c821023e139c4f084bd27a64f6c35e9129226610444ec849f13ad278627393db27a64f2c2d186bd20ee44a49e884110aa227644f0861d06ce14ac25281cd22664f6493a53db8b760eac9ea53d989ce033c9e185571e2a4f4435e8f638b763d8a9ebc5e30be211aa9eac403030e1a0a9e9c5bd064a1a0a9e3d12b09d244d2946c5710afe0f5a78ad07720de13a48364821823e4a342dd91590d06178c2f8832510413be62d1932890433be4148882109ce4f0c89989a709a226a2410c0dd09ce4f1c24e80dd134e129424f8821103e27ac039814708d53be606e84e727864f2c0d6907720de0614038814d1e2a155c77c847716051b3e38c86cea787053c26152a38a6e311a946c0dd09ce10c235ec6bd09a2135c4ed46bd93de134c4ec411f89ce496c35e93bf023e0a44951925b251a44a44d184d313514a3608f82912546496c20889a291c71c6c19f46bd823e0a5c14a829125461af44718fdf0346068481381fd0416080c94693c327a344a42e2913ca7870124276912b201606bc4759231806e14f429b92308def1bdc0e948e38d7a047c471855722f5238e35e811f05224a8c92d81a1204e4f0c4719128a78713b42759271223d4f0636887a891c7104447150278676429c27690268d7b047c14b829124b6139c21683b70d7a10c406980d91c62374c357c077012e1abc92280a28d7b047c19d81a109ce496c216829705220a343e485810ae21af4218478589d642b235ec06d01b24f0435e80771bd21e1412753c181a639c235ec0d9076e028c35e923d0132382208fd25b08e6139c9e1842d277a0edc83b93c120de10c405b80dd01a603647ce8e411bbe068c0d08077012a1acc35786d5248a495c1f490650912047c78a53c3a54641d49e184e727963f7a9e7c20104a54f360e2853703a94f2e06d829f278f01c40d653c581aa49d28e2c58f23894f0e9e1907709da41b29e1c1a5278a0a7c0f1820703f64f0c9e353c987221a9a9e3c1a50342068c89490b5206e105c20d833700921f5c86c823d1c154f1606b80d1278644a47058e730822105c9d2c077274a495a9e1c4ed22494f0627384eb1f3a4efe06e8430a77b037c21853bb8b1e18441858654a77315dc2c4824ca76f0f1c1e7858aa76b07bc01b8047025e48129d9c45908be180207ec0fd00fe4ec61768160a75f03f430053ad81ca042a366c1b7039d1ade0fc81da8a3f147c2ac405d87ea0e1a02dc05b00b201740e186f50d9a1adc084800901254e9e02d80590016003c9d353ab8912049a9d4c0f102254e9e04986b502154e969ce80969413282427089fca74701fc04f53a18dea1b329cfc07724ae02549ced23d0d794e6e2ce858b046614929ccc10926a604729cbc6f50db14e5603b80a6a72701b426153918baa17749c7d1b7271b454c16e5161a5124dac248812522c14e2e10081cea38b4714329538981660c9a9c3c7710c754bde26f92f6a70b112c30053838c2618543038a70a703189c25284d108f94dfe323864518d54df62ec82dca6f702f405d8f94a6f3052416b537780f6495a9bac0c9017e388a9b9c6d502353a9601a8039006e3a929b8c3991afd4da60379368a6df1894302863b0f7a1edc3c9869b0a5e156c32a414382860b529b6d36d155e185c615536d8c12182c53a536ba5121252976c61125d94da603682d4a6cf084c13553658ee21f6a9b1c1af03854d6e8ab84f4a673087c9ad9338a6c3052c08b535f843e0bd29aec3091f754d6e2f582f6a35746ac32c5359855e0bda9abc30d061623fa9aac49f020e10dc22a53538d8e1b4a9a8c5b70ce94d3e08382be975f4cdc5d74ba98816) (ReplayFast.packedGroup 6 0x14dc6114b9b97422e7429c8b9a99d304c423b8cad823a49442574c7188ea50a2548ca911aa92fb607881149303514c4c089778a76150c4bb4a919a1a2a4438c88ff28ce5132549c53715512a46686813f0e3207dc0a684e70b4204e454888ff15262fb419d819f18e250ec656803319c633d46c3804701e20e7408a805f089a1d8c2594cad98e204fc6528c93192a326c1ce80f1046e045464b844d276a31ce3b084b298e308f46388cea97db04e40fb94750c6e090c11e8c7119e62fb49b04c71a302018ca1c4bed8206139c2c1851109ee052c25a918128da511c1c28ce919ee33c405b8cef006e0f8c2e28bec95270594a338ca691ff23fca294a91829a139c2f385a124aa467c08b811500da008c078809f19f632b43e5c1650f9504fe09f94208f97030403c80930d631ac40d3414d8b425164a39814d15223434287851328ae1f2c0d68071028e073c2aa8d57144d2a460a694591a9a35542878a930a720b245484a9385922a4a0a6d47328b2353428785a1029a154c6888c7328e616840a68d4d0aa63444a2c8c708aa7143c2a9547385a251caa1ec50f0a2650f2a39cd4d28b21c64a3b947328e931c62878c70a8ef143c4b7853912d951d60cd943b28b951ce11e82d1288551c66388c7398de150c6394c718a7214ec638546fa2ce1c12a36c46102220f4ca35c023013d341628b8d0491ff0b2447f5469825a0472a33c23d28895196025804719b9518e04f946180460442600c50f180614e4600545f8bde17ec24a54599a9a143c2d09459029a515c3e59275035a01c42aa8d9128bb361c31b8d54a8b736646c686371ab151666a68d0d28823644a2c81a11303143c4bcc9810a7225e2a2cc50f0a76150c0d08976a8ab02b420154418a1e1542527c2c9149d1fbe6bc84ef1b0d1fb63f687ef00e550e601e9438a41f35ac69385171b2135362f385a1163217ec28785130a221544a2a814d28ae1f2ca2081ad00e2051c0e7846b06da35345528a9f241e2aa26a6c50f0aa2355ca298d27199e143c08382b91a9a307a6abcd2919a20ae46ab545780ce01a40d654558e32514c0d08d0ca8a7143c4c2c97b130a14dc4c147198a1e15446c841498292045a1afc05f0e320d7a47fc50f11fe23f429b88faa8a303641e68432a89f1f6438782dea89b329c0b78ccea8970c6455d54499aae0cec6a44d4d9a32145c6a654479982460467554459a1a510e6aa833b1a8951063e59274a8773434653816f02ca333ca098cf4829b50ec0a68067035950fe0a88073040e080c127543d8406073a6c4c7db23cd208609981eb10412f7e3358bd317bd33966b98d8908f23392a1dc7cb069d50e6078807f23991f2e03780db01aa1f2aa1bc06f035950d63b787d505bd50ce0ab9348a8631864334542f8b52188c8db542d89be13545b1542b96c213645b746a98d5212baa14c39909d20f8c1bc8723083d509e0dc82b0a84b465ca11c59d0a454eae0a293aaa84303bc088448f86960db2246c48d091e1802a0fc1fd03b95076077813f024d506e30d9254a70310ec9c05419855a089c17954178a56081429149c7882e10444e354158b46094aa09c14b23014f6e30393daa823013c0268198a81f036c93a540d8876133a3c5c3570f15452e315914a8f7714343dd540ba33a1332a04c653233a473a926c5bb09311d963b2924ca80f1a4c92d54058ca64b3c31c54038052076a7decf951f7a0cbc7d252d58b56143429d92d4a8031d643e353ff8f9e1dd42e3470d8c561c329fec5430c71455630e9154a7b34f6428d53fba7b218e29fcc5bb07f94fde8db856705b9113e38487710f5a0afc227863ca7eb18ec3b887a2889703fc22553f3835212e428353f185920a8c3d587b70c754b360d592cca7df1aec3b5478b8a320ef439fc73f0f154fb692c833ca7d716a42c884170b8d4fa629a9298a7cf1a1c8cf53e58b52188c2a193a5236d481e2129206a7c74f543ee53e18b1e4c329efc5f305ed1e063c087a0a70f4e1c3ed53dd8882130a9edc5430a314f663c087b6a6631aec99847b98b5213543dc866ca7ab1dd42e453d18c220c1432a53cda38219b29e3c36708dd4e968e085c6a68f183c3295135885a10cc0698406824300a4011812126d5070e15c81c2a267049c07dc0fb01f218021edc3ab0b7e3be21eac3db0aee0f52375c0c90dd6107a88fc2ad044e0bda367c38b0692042c3678358a14f051c089506f8b3a1492832c0c90dce069a818c36d06d2166c8c250278da2046a78ac4c511cf01c42ab4821818200cc02380e50d461b1c37847858af216241eb4701805200940b046f182de042a35cc0e702c6042a202c7390db50ffe1ff840485331a943808298883b0c6c18b8ac4814b029489c41a386b21c6435c411f9f9a155a052c11f014a3f7a08fc11f014a068c27684eb0f0a0cec0d082910c9a139c20e843108661bc42dd9159075617bc77c478589ce409c965911e8de3269c26888e6883b139c037806d09860b543c28fac8347068c1ee811f09ce0e1c20e843101be034c83283e91c8110760d1841107ba029408f84e71faa41b488881a1034a13ac1f48e6b01a23c5405a829f083a01d40f18209040207ec70180932256402c81886f10d65068e052811f09ce068c1db841727a620847ea906d09d6447c819cf81098520862738821201b037c219482189ce))) (q (q (ReplayFast.packedGroup 6 0x14fc91842298c9e08a2a68c4412625464e0999192a9130e2ca444d578ae6355a9cdc50f27354bfe26c92fea85b0e64a75542b8b1e5342921c0eb24854e46a16942a824301a409045638ac64e4291cc04f247151b609a946ca96b02fca5a497d817e25f26cbc0bf1b2d48be0f2922e8a1304ec2845511825a1f2aa10c0d128411bc609986f0a73f02e49cf41c383de070a964c625259153f60a294fca923053ca4854c3875e530a28fc2050a3d543e3178320a6c707949b153db8b1a4f6a6a6c1651a991eee2d887baa6730c4499c539581724e529bdc0bf26f54dd606593748f6318a43d847a982561ea23d3c6290f4d50a60689428991b0334646550d8b3e44faa85c5bf01660a2aa83c2fd0522541a932c30b052249949dd550982de3af2a83c31727da51daa82d16705b9540e0ab84caaa03157c26554ff8f2614c22b0c55b0ac24e3a911c207244553f62458126a9770da4a5d836ca9f70e640658696a9f31874294546f8b3e19a2232c2fd28dd117622e84650c0153de0148126a9eb011c09886a6a9e707ac28b81af03894a3e06880b528524a3a053c00d014d53c61f380a8a9df15dc20154ed840e3e0416a54eb89d20f9c20f400780721ca4353800706b153a605c807707ce13b46cb8799083d4e9e2c08589080d016e9d3805aa9cf03740d6427d84fa162aa72c5710b020932a71c0dd24e953860a584c4a9bf034c05a54dd811a022c2c554db81ba10caa58c0d9296153661048558a9af037c21741b383661adaa37c2a328ee51bc15f5239828248e2a6ac30b059249b496792c8a9a70e841de54d185221722a67c5110bf617bc1c18490a9534ddc07594a88513491436892570012046a140c2890b020a02a66c5ad04d5532e2dd85bd13bd532628685a70f2d50c62cc9430a98f168c1e95303a6060f5aa62c5110a1e0db296ac62d09424b52a61c09b29830884047410b81ca042a9d6c12b27591d86902876109614ebe1b494a1069a0ff207fc0ff275d52f603b94bca97f15448aac59b22a950de0389436a97b02e404a54bb8b361492119c2330b1552e60d781d2a96f00e41c99204a96b01ec4be46b18d620252a59c0d9004652c61e6809ea95f4c6c9bb54ada40a1ba40d34255829e1312125c24b0af20952a55c40506f952a68ad811a8db70df439c86db0239529e0a7947ea94b508c0e754a381aa027aa50c34b06d1527e06283bb0129527603c8094a6ff18bca3c5243825a490c08e410b8256042c9bf549b80ee526605c9256a92f03dc093493580fa525a499c393077605bc49a86eb09ba24caa4bc0cd013d52560778126a92716ec341549189f2130a9e4c04b2791005e00b801f00e5523e0db82b0803b005400e8072a91b0e341f1841ea9170d341b5548980960d2496e46b982661ae2a43c0ff02c1521604080830b15365e1f3925692fb0f9492b4929806a365a182c92911f60c144be54838c361992a40c441093551fe01d80d500e551f61f883f70b1551ee27b84328e630e2c1a4837906b21c9c39854798b761a12a3bc2fd062e1ebaa3ac32503b551ce302865484f70fe41fd858a84e309c413d858aa8db039c15c8108a8cf01b421854598dfa07529a6c0370262011c1ce934ca8af009c05a54538416080c292410ba6a6042aa23c06d098150a604382710169464e0d391930215508613a81db004a02d29f2c07b01454f0630c81ce99db33b40b9816719294ed6126825301ae027a68cc47919cd331e04291cc998b331c68c8d4b057633129c5c0bb1965306e29d8c1aa6ff039408d52a38eea1daa92ec537177d34a62878a9b153e14ec54e4cfb99f64974694522f85764d8a666c13b026633326cbd2050d96042a676cced02ca32726c6d3c10d2d362601f803b04a5355e2c2850f0a26073c1264d4d818201e40494d2d8a1e144c9c54c498a1e31249518c429a3714dc5954d17864a1a12549ca931549331e68b8cc7056a32fa68bc2b70572346a67dc1f103d6345a67bc1af245d32f667b817102ce32f267bccc702c633b20a6c5a10bce05343344ca3818203246514c019802301a677c0d104ee0a7a664c01d00c2027a65dc98119f1323603e80b498c7318c6a481e71a6d318e0fa81eb1a59308e36b811c983f332423c8cba9743097c65c4b899af22e1e2e28d449553143c61f8c470a863112548c58d27c9260628789808a1304b40998ce1027e33320a6c2d1029a179c2d08a910a1213ec33045098b42179c0a68a911742355427383110bde17ec2878b871aee04f428486870aa235fc5548637073a113423584670966051c09f875f0222337c24a86d101c645445c44509970e16842f3814d15222e846bb8d550622467c2844ba189fa19825c3cd5515220c442d08b87233e3634284c57b0bde19fc0cd82fb288214246cc4b879aaa2a440a684e7062217bc2fd850f0bce1a1c2a88b87089a11ac2338147027e044424a80e322a2361c09e8ce307322e2436d8763095e12cc23b86371b2d2e2608e847708f235ca5c3cd871553143c2a8819b05f614246c848ff828e045a284c50911fe18dc5d08c1f27062aa45c38aa51912317c1518157020e0c6416f81770dbe1c52554d37f0a6e318c5548b89191a10e415183190c521eb46c44c1fa6fe14242878b8318ea2a7c62d8c810546055c30b8439063218a48b782de9743143c6138b9d983e) (ReplayFast.packedGroup 6 0xbd42f582a10d562c7c1688a651a714996148833d24ca0c3447752bb86860d1418a92ba81db190c28685a70a76189429895b328561aac0d882c9059603b40e986fb05551c96aad85a3076e278c307858f0ca61f1c8f987cd0ea61f3c3ba843909ce1334264839f0aca15a41d383a50e4a31c4971942b052218dc2e5845308120d541e952e3a99626b4ada918698e3163c32987cd0ee21f3c3ba87930a76189429791c50b8e18e414b8c708e4b0edc307858f0ca61f4c34f87cd0ee21d4c3e787750f8e190caa095b325c6188419089ad2a2a50ac2a6863108a60d6cad18724a5c756ccaa0821f076e18f431d86ab0952150c15089bf0522172c97180c90e054b8e1a18345062a4b8aad9c53b0c4a18ea5c0c59b0a4d1c0e20f84e50e061d1a4dfd4cb0c9a56cc4df8ef90a1e2e02ad9d4cb2b6646fcadac5ef064156cea6591ad1415556e4f195b52b660b4410f81530c1e163c32987d30d3e1f3438487cf0eea47fcaad88df13160c341648107057e0c8c15082f8aab750ac148853b122a0c34aad95b9859228aaaadd04121020d1411e955aab6b183c2c786530f8e47ccaaf844d05a2241c50e82c9020e5602ad9c60f0b1e194c3e687712b6a56caadbc53b285556d62de8a1b0592550455b862f1a2d56ce307858f0ca61f3c3ba899f285656c629d8abc976b14ec5da55af87364c6aa93c50d2a4d56b61988176a4c303d408a46998dfa1a62925c02b005a49824f1d24b13c62ccaa69c40d29a556ae0ab95a4ab53058c19f55a786623e5aad2c31704260b82accc2c92b311cfe39f83c2ab471c0c27255a185fe0c5c109959f82ae564c38b82e0a29b18248a6559d899a15b417055418c12550298fc437263d566e2d59586ab330a8c9a7559786ae4f6aacac07f02c1564e0ab955eab230cd419d8fb8a29b189c8a645d98bb20afaac7c0c92485563607f8160ab1701c42ac55898b1a150c2e35587881a171a3c0c5ab0a8616341ab840d27b61e042e34149a102052476655358166322a4f1d24b089a278ca9a82d1146624740838b1302ae56067a88bed1d85278e92589e3158954a65f6916d0325492e343924b1661549e31687aca4971a1c59689e30d0e2b0c962924b2b0e16f410d83250d0a18843178b290c12143429d952d2a4e07443db950b2a525602ac3c68713c64b1456195851366492ca8393ed05fe240a9f6c21305224fb416e5585862e26caac1c5bb1915113e304844eab032f9c61a92d518c155fe21c83a5099955f62bb858904a5322e1d58c8a84fb0eac13e8c8aaaf700fc01d824aaaf3100c1cf856eaaef16442c68bbaaaeb1094ab9c3ab07ad55c61ab93eeaad716e48a283e704d5553e7668def02de3ed24f1c9e32a9e0c8cab5556f82ea3ed21a6c34d076955b65968291136555ae34392c505a2422aab4c3a5099d1d9e2d58766aacf14ec2e452c5a58a2cc2645c4250805320e2f9868498f7322c63d8539190555962a18c86aac73adc7a381691bb955861e483d10b15553eaa7868a8a3b184c1ab851d2abf10e4aab4f4f9e9e378c0b28fa4aabb3d447d3955b82ca3792aacc2af022a0b4475e555787461332aa7c31116460b44aa79080aaab0c4410f85a105ee17ac3345553a90a027aaa8c17102e636b2aa7c91d061228ca9dad3b500fe094a9f7c58d0a864f6c3c085c88a3b4fbc28e554d875647f2aa5c5710afe0f4aaa4c59f240d1466309858d0a8610e41ab83a30a324fbc26655478b5a1722aa2c34d06d1550e02f874f083d550631384a10c7954fe7cb8eb702c63d1a90ccf511f4e058c76150999d863d440b48de4964754d459949e393c62c8c84c868723ea54fa84ccb2313c60c5410f82f505e6057c59a85eb0b4251bc9da86cd00de080404f82509647278c1889099043e0c54a9f85bd064218845968b310c122c8c2c685432a4e1ef43c987751652169c90c91d0aa7f2ca45988b2d0c4a14ec2d386092a4e1ef43ba8b2313661634905509986221a2a3acc7590f3d3c768558f1d08f6426263cc53b18f154f6046807f07ad42468548ec308a242424f1c9e32a770c44a18553988721332a9bc04f009a065aa9ac2c91465412e197904aaa67041c75b553198d62fec26e8c4eaa5f0da4a90d4170aae148a4f1c3152a42087c17982f50be6054c345924d23ea2ca44f18b2caa5b18942d3853b0a624b4c31d552b87aa0f5c02091d4aa43087c34583152a4a2ca4596850d0b4e2cc4304853b0c4a549c3de87b70eea475c58884392a520a8417c89b302a60a44a9055298c8e10e43d555278c764b161648a3093c7169c4f18a3116622c4430b82c90a76189421c83a52589549610f859d0b7a0c842f18a65050645e4a91d1e317f3155c2924a658b3a08dc8c1852493c729945f389e317f2185c21c8291059214ec312863b0f7a1edc3ba91d72a4317242af84cca58b1334962863aa5ab182496a551f816606528fec5bf23f95476112831f05f14b86386843b09be4b843ec551b8f2e1e7a998c5430c0e16349f1942f051a1f74998824caa330a449f15517815a0ffaa8ac543285716b4a1555138b460f629c3d387285d4f8e2d4858d285e150c9f155058f8e159ca82520b8522482aa75c5b30a6e50aa9fac5b705221c848f853d1a7ea1722996c025043a4ed2908c5a1043e4842977d2ef236d486e9e8921b2659306e2a18c1aa463)) (q (ReplayFast.packedGroup 6 0x176621b84a10bb11d5e31987aa8eab18bc24c45d98c120b24083830908aa1d5c3aa870b0f7e17624fec1572539052603d8693089a4aec4b18a8513fa0b240a452bb80f64aec03d869312224bb455d885d05a2113410f8a27020e0c24aac8ebd17da0bda976c31115754b8e33c867b257b5374ac64c2da6d20d3a2ecc5d90c7927f6304896318a62a1417f82c92a0e56644fe870b0f8255047df8c2ca5770b4442e8911089a055cac08107144d4a7e18892fc82932dbc08383090622052294ed29f264d4a4e1c184928ecb104426987650e914996ac584c4a48f16840a69328a47f0a44aa3523188120ffa7dfc62f0e5534e63ba877c9a2f16642954c71852231c24dfc4a70c12565c2a189bf0d76175c3de863899870b24a834c718b5a172a590c041007e14aa4f1c62f092126fe3048357253a565a42ec2c9144d1d2626991448e5716f468b47258592286a229c50d0b620e942b742cb8942453416584528e070a3412846fb86da0f6237bd1670c651ac621285008c6715ac2ee82dc8c6305ec82043a987361a9a16dc1691b990b362df8402859714d41aa852285531094aa6426d844a0c7c17a407b93c6194403d868a81d30124022826c80f7278c074807b05522cac18b83010c1e190c32b87cd0f8e47cc5868439135e2c942de850d0c4a1eb416d955f2afe2b3ca9a8ae285530aa458642c1874215ba154c60f0602195c3e382a7122d056e2dc856e80f7278c074830100f6056c18b860f0b1e19543e387cd062a47cc307864313622c9c2de86850c5e2c0c21b952705b62c3cabf955f15ca54d456841d587c614ba0d8d377027256ba0adc60f0602163c32a87c712320a9c587407b93c603a40ad807a82ef055cabf415b8c1e163c18086550f9e1dd43e6877101da183c180858f0caa1f3438489152b3228aa076c5a701d901ee4f180e90c1e0c042c786550f9a1dc43e3815b00f6075415389a90b7a1a14317817680f7183c180858f0caa1f3c3ba87930f9a1fd43f8807b122a243c21c81b082b70c9430783010b1e19543e3815b03aa26a4153d16723e610e40ab959c83ab183c180858f0caa1f4c34f87c722ce1f343a987cf0eea4a4c109829128560b741a0833d0c6e177c0b1845482b701ec46f40ed8a7656cc19785c880f7183c180858f0caa1f1c8b387cf0eea1bfc076830104260a442d695a526ce50ac13382dd00f6153c29d82a70552056c0ea86fb0db90a962c4824e8543074c37d86d683631dc42c786430a1a169c29d86252b6614c43d68639238a171c16582cd03621bdca7d426b8b4e559a0bbcb0b15f614ec8a640ed8c1e0c042c786550f9a1d4c21c80ed0f8e47cc8b387d30d3e1f3c3ba86ff02ee16ac10982912ad6172a0bbc301052216b4ad2936728560d0419e804501764ddc2a6854f059a4c6a074c0e9165603a455f80e913c60c8c30793570cae1f343e387090ee247cc0bb821f2a8228b458689171602041c9bf82bf15c60a8497c957e82ef0b2451640e993c603a40bb8ac082f7569c82b4177854a0c8c22b87cf0f9a1f1c3e887750ea647cc36f826b161e139c517830b0872163c3078919020e4bb422a839502ee054c16041778872557c266957f02ee05ec2b283a90676067c04b85cb247e107a135c4570f8e47cc3e886df0f9e1dd437f8b0f043e28bc1858439285616b42c782910b960e6c29a826b02a60be448c8b270bd617cc976920b09320d5495e8b2084d710e4aaf84cd099215b448c810702ee05ec19894e904d50a961528b0e858347fc4d842a5864628bc185860f0b1e194c3e68709087211341688b27054a26c48fa91ff123254945f6810725da2c842a882c10a2e3b12152c5a710ba0c2c3e9869f0f9a1c243e787750b1e183c148942b068a172c0648919020e067416082bf054a48c2074c0e90c620b2451245318b4e14ec31285308c6303a44f1860f0c621f343b895b3161518c62c79473061a243a254c59d0a4d115e2c79346874f495c1add247034d0aae03c80c102ca1ac2134c32f06763efa074d55b0e4a03a2076c0350072115a074c9e30c1e163c32987cd0ee210e43e387cf0f261dd427380e901da2af2074c3b70c1e163c32987c723e61f343a987cf0eea10e426684c90ada0e7c2b28569074e0e9431880e90c4e18cc31a91c50b8e114c14b83930e0503a621c83b70c1e163c32987c723e613342b685650ad20e9c1d280e9099231c41cf87cd0ee21f3c3ba89bf229a47142e384a90c7103a6164860f0b1e194c3e687530f9e1dd437f87c70c865454a1582910a9a18dc31985cb08a61154355835b01d21c9c39582ab0e9206c420f80bf04d118c630783b718e2163c32987cd0ee21f3c3ba95410c6226fc8e285c70c8212a614b84a90e0526fe2a189be8c63183c2c786530f9a1dc4aa08c710ea61f3c3ba86ff0f8e190ca8a942b052215342a785cb09ca330c3b986ab0e5218c41ad845299871c0c27280bf0ee609a437c81b103a91c964f1860f0b1e194c3e387cd0ee21f3c3ba879308721c9407695b902a610e48ff8cc3135a054c10f860f0b1e194c3e9869f0f9a1d4c3e7877528560a4431892bb08aa058c48a4cc382a647fc10f860f0b1e194c3e9869f0f9a1dc43e384390c86113431d85431a72237c93282a1055e1aac08a82d11316041c661526586460be269cc21f0c860a44932831505f2) (ReplayFast.packedGroup 6 0xb8a2aec5db0b9e17542ee855ca71b143c2aa466f8cde59b42e9938cacdb46dc2e6866eacd7163c32a537da3be1f7c3b787d506324df2b34c2ad044e0be2a82c5bb2a09599e1b2846eaccb1a44a0d55058d261a0a8d4c5b12351452e21d84df22954d6608a8bed26b14b7e2cb92dea5df01fc01745618bbe175c2e883010632158497795050ca9598e0c98085032d51562139454a49f2f4c92751f988fa47e41bd84050235598626e8ae6acbf134426b8be6acbb14e459246f980921be2b2dc5df099d466e313919aacb3436c85b83371fc5561e2d59586ab731924adc56578bd2178c25c812309294b6631392d8aae301ec8ac47bd80f619fa3c1c3570c4616a42a193db2ae21e0c35d91410f7a46dc197863aa4df49bc8f347a78a721e9a8d0d1a123f959564f784e313b5594e56c82a9158d59462c985430c1a593e2d486230f9e1f343e387750ee245042e4863b065e50baac3c5432b0d593617f95a4a5e74bcc27b84f91fc14bce89484fb1fa14ad68f992f2a4df49bc95a564b86fe0ff2b24c6232b5e4d949fe564781ae4e8a9bed1f10ce2159c9be5645851a0a1ab21c21302b559062f485e3093558fe2a8913cac7b16a48f8562fac5e4a6a0eac1d50b8d53ee8ce94faac770dfc24d556780f61a4aa02c6250b1e14eca024c278b1e14c4a00865298430dcc0e89566983b16d4270866c98373074613853918412e7660d8b9cac731f3c3ba942aac6f19ac03d4c7f8a7614dc63f563585221d9ab19c39f1df158c635a93acac5f470c638562d85920cf2b15c3a325c158a6164860b0c75589e2d492e0a46313c41b99230ac4b12948a3562389b218ac3cd562186364fd2a04c43b09ba502294ac4dd2529587e1d285b525c13b86311866c85630d5c77041bb8b1606ec158516f816616fc06e80db22dd5876224816099ef1a1c92a49e1a6ca1c3237cc1e519ed1b5636a86f913c1586e03b80a2ac33010402680d12445585e1889604a69f051c8c051bd8666423a3e0c48707fd1cfe8de83570e7d1c2e03d81488dbb1c2c3e0954082b30c249a7401380261b740ac5301844a4c02b0ac43b09ba473aad4d5a9057d584e65680030d5158460728928ac1f0e8c2b754a38a1e528aab7c16f2add546618d9518a85b02fca1654f1817e53c2090c0630241573e31595ceaacf18a4ab3560d8c5e1a02b05c60f2535491e3259246a37b184c8de55778b1e55da908c3112421582627d940e926713b4499560780de1562b02c5a1227d580e29c8c7c9dbb53a406881968f5b3b747ed4465820e11922b5c7690ede1eb43ea856b05c52a7629d85391539580621c8437186d2c862cc8b20abff0d5429a92a8a73303949cc42dd84260b723b3c5910ecd56262d584112b1157f63489170981b30342528bfcabf70bf415e490385fe0bf448155f986960daa997c70f23ae4cbaafbc61d284557d605680e0abe7176c90a55f1882e16442e54bc388222f0a8afc4db22bd32b60988cacabdf104c1f555ed82e239ea997d32f099d0b062cb82c0abd715fc1ec53fd8c0e4ff2af4c7712591574620b8a46ab8f192cae34563aba213842b155e78766100aaf2c35508dd57662df95d8abc7129427845658faa1f8438a91df0876137c33a8565099d578622084b5092612542f1919908d9577e25a8502abbb135490a55db8a761eeaaecc0b30509575e0ab9556abab129c0a4514f89b6453aae9c5b514c157462da84e10ce9573e2da84e30ce957367698e9f02ce05cc74393a31b75572e2cd81510a05166e2608502845708ac11d858a86c7166c8ea8363005d57268b6849486c70d8c1e942cb8c120b2a977c56125dd571e2df9246ab8b041c18182beab87048c26255c18b1e194aadfc431251956f60838eecab77010401d83d8815701bc0558222ab73084c3564283a2f20a0a9fdc54327f64f6a95ac609256956d629d852eab5f188c3cd55a78f3a458c38655a38b521c32accd4dd02c14c86323866d0fb64c843ec54a38aa23662165c43705954e3e03f94a28a37189c28d5233863a16dc109938e8a37182421b84a10d5648ca159c51b056618eaac6c0b30b7e45be8fe8589050d1e5e050828a8d5b16e41d0879682b70e940ad45698872041c30482a302ae0c0c35684cd0ada15a48b782e2ab1702cc0cb55818b020942ab5cc8d03294fde8a0916727ed559e2d78532aabf1f4498e5281a502195a637c54318dd1ab615186090ed21dbc8ef87530e121f5422a82bf05c618d42b586aca84307eca104a95952a2932aadccc311d12a5654a840d14bd55663178600aa9b010401e9090a5db1a4c3404149829219ac34892eca61f0c6caa3414982922c72641cc8305f10526168885d029242ca95dccc313992df6103930e952f0c3417f8b7c92e74aec54b830912e545162709144a6431eb48eb93208bc319142f047578c921c3c3ab55478b6e46daa9ac7c7228250baa93c0bd295154962d4858f25dd53ee18686568ac7458c8e7444f8632188c32282c905460bf42b1844f25931c4496445e18ac617843d687d525931f6c9fb45638ad6158a3d8c53925924b4c3d854e9832e064c04280b4a9971254249844707054d5e7ef90b3067641d29a3cc8d0321480632685bd24014ca67ef8ef102de3822993c31321a94c6e31792f986461a02976c2d110ba42ca95dc30d061623e294ec21f05f1)))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c3a78763096635dc65a8d6f07ca107a3f1c5830af6014c200805100864bbc67093710fde31cc631805f0fc61fac3f494b51b3131ce9778ce1047231ca35bc2d10d6d2e8602796b08d6f35ac69d96c326e20dbc3f780410a2614449f28ce71976260402780ef19f200bc03e8cb92716347412b82391a921adc5d04ce786de35ac69d96c319ea059c6bc8d911ac608f46244cbb997626041b78d6b19ce563c921847322a1043e6b58d3b2d864dc41b787ef0bf6143c28985e700e204a4a62844d08d6043c09f92c1039e3644a2e8c739b0e349c6398ce2ad870dbcb60c19b04174e34105820928895afe032938cad7b031c0608c9aad773384351923d012a329a1c7c38f1ade0e746ba4ce1827604b467054b58b8a32c41f28d3c9abb11e46ae4d2f8096012469753e5827604e46a94d4f9aba0cdc6a751e1806e00cc64b4d1d808a0dbc6b5938b034e095c37186e9248a4ddc1ee919923c2481401b8d21296a34728f0c1e323c233ea9c5c35b27c93066064938a982f306429c8c1694db052453656a38af6160c1fe8c8cab1f33e46bf8ce72b1e34666c58d191ae93126a2e8b8716550dbe6c98d0d18920dba694c4fd0d2531262f7857b030e1a14b514aa998922aa429d853918812a8e2c2857329c60942549cd291526346c2a18aa286df0dbc65b56b78bf6179c23554e38a261444026807d29c558461fa9198a9c700bc2fd85fd030605fc0804a93952634a2a38d471163152366bf83e51ae92f7e1ee84db17bd50b62bd85830805359e09596108d87361c23c8ce286df34346b5836f0d85339603181ac8d87160c28785730a220dac1eb80dd0d8613e493a46c38bf653142f3846b0ae6160c287851106d65aec1eb436f814235ac2bd85831a760dbc201919886df359c6b58d3b19ca363c1b78d0519ea1b0c1db8d6b0f33143c288836a8d871b0c6b68d6f29c61e64a1646c39af252d4361874f285a361a1b7cd6b1b1e34ec06a850f0a220dbc1b583b719ea35c46bc80bf296a1b0c3a7948d09ce49d21b7c5e70bf6143c288846b06de0edc6c38cf51ae235e4a1687992969538e05f937699cb34ec1ee919919c934ee28785111a75359e0508d6b0af6160cb5b8d0d29c601fca588403233233942f794e325de17ec6b5857b0b06028403f94b10806466424d80411ace363c6b8847b19c5359e2bd85830142100c2f78887199e363c6bc8ce30f521b5c0c0969d0d821a146b38b4729e25ad618e8c78a9c735ac2c185fb0a1e15cc28885e7298a0dac23583d7232313e4a714d73a3222f7a672d6b51afa0f946b94cdd99ca5af423a847719b95af66b7847b19c14bbe02780f725dd5ade6c78d6b1a1a5adcb5dd4e72d7313f46c956b78b0602842bd840323325ad468285fb0bde466424880f10082143c2b985111b0e35c423a8887239a54f41b556b587ce0fa46b6539da73a024a9a6c5ef0bf6013c029849698e74d3463956b38296130aa38c50f28e15ac607791ccad5f0b6448254e7828e539ab01c04d2c055ab62888384ad5712bcaea84b0a5df144c288803b25dd5aa60fd827523c15a9e0fa93c8ad4b01240f586a28e431c848f34d1b8a72346a8e1c5c9238659aa63ccc792d4705343454c798a1e154463c56a18a2607ec0ee5227ad4201442bd8585063e489cb50c5fd2d41580e01e85130a220214078802ea83f0ba41894cd799ae339c2968cdc9b335a8c6b64c85a83e341a63ccd9918f2143c595960319094dc69b8839d073635da9b8d3711b150e3e1c8838f1b155a8e6bf852d1a61507e67f852d1a213496289941e997f34942288cbead435a74a8e569f89ce1a42b4ec15d02be4732669ccd31a855a6e104938ca9ab073c1274d598c4a535269dc3cd06d534ae28884890709341623094c499fb341467e4cd39982114469d4b87970e3642644cd2b1ab20ae46694c818a220e0a63ccc790a8614dc6444c798a1e31e46404b899712364269bcd270a2e35aa378c0090de1331e07b8cc697432e8469b4ffb856e0ae47fd5699a60a10c2b4bc441096a1112b4ac14916315a4e22890dcad233f7c89284ed22715a3e83a90eb06663f7aa77c57129dd18f6aea863cad1b110422252f788764bdab45c5970c0a14ec9ff929aad13178c2f49678a227448473683e522255a1e21283fead0b39ac1f49110a80b1814a02510da252445c1f28e72a05f4434817852d0aae449ab41c5bb0756101ab40ce031ed205a4775567fa8361312770c5b51dc1593e03184c2a7ab14dc55e432b8c0a163c2d486232c9e4f54194832b27a14f56b2786050b1e16a4311942f270e1f7419a93d4ac9f163c302964f28e54fd618481a127e959f6187966aacf71e345b9962316f1314eb3d84d909be314ab3dcc3b09aa30c2996c59d03964cb2b3cc04f00a6126ab3bc42507a959d62d19206ab77571c19343a782de01dc1d3518fa31e10bc1f7858a8af316242bc95baa19b1684334477fa3e61dfa3cbc1d10f2d1ce68608ecd08a24332053c05f0d4e1ce435f80a706f519be2db866e8acb18ac2b241598c2e0562b39c69b263949f61d2961524fa0fb2997c16f1bd50b9626f843b0aca4cbc17287d90ace19d2b38c7c723e6555ab37c43b239d55a621d9568859b0eac166566d8e124b228d4c67901fd1bde31691a88cb710dc31585e08bbb192432a87cf0f8e1bdcb2145d58cb6) (ReplayFast.packedGroup 6 0x17f42878c9f05f22af405786852d6a282a161c0c1038a043c05d8c8f2d523264651969b19560dbc650852d00be143c1618237192e145c58f42c3992a32440b196a919325a6c65585850bfa327417b82c3071e10060c78c9e871f0b6455e852d0162320465042c3ad523264b4d8cab009a063c64f82d90ff22af48e6852d024a5ab465041c5821e03241618c19047a0134b548d5f1a620e3c20081c5031e0cb46b2440184723484a1c922f1995071606482c3021e017c11c8d21038a145c6bf8c19009a00ec03e91cd047a357c05b85fb0b0a17f467882f70202059c20096af1ac91006104803b0bde17ec28882772d460e148be814b09290e3e06482c3021e08e46908c19009a00ec03e91cd01c608f402a86ed0de61b2c1c7902719bd0e3e6af803b08010716064810f04720b0c6908c192d5234c4026803b00fa4734071823d1abe01540e286ed0de61b2c1c78cdf08034bbc5d08cbd19960aec084438f80aa409a0e2c1af00ae0712150c05500b20a82161c0bb196e0b0c1b7c3f519010b0e087969b021e5aa41618d351b2214b46b842c3821e08e402f8355241e143c58f42a18586047208dc2a102350b0e36b873306f1043e0638d4480bf35ac1b782c300be5af469d840080bf043c273836f071e04cc01a82c31ad6017c682819b0a1251342a086d328823644a2281511a4a130c69a84732d4a1ea41c88ce31a5635c2284cd6b1a76043c1b785091af115066b594c5089a0e3c1b786c70d721e641db8423275a329c67a92ef19c5043e1b7838f026600d41618d6b00be34143cc83b7298a11340878d3b2d7a51342a0854b0aa61b94373842319365a9c650455386de35ac02f8d05021e34eca2682c32d7a0e3c09981a68a9715040878d6b0f32466421294708a83143c2a8854106de0b0ca2445418aa63642211d23d0d8e1bc404a410f821e0b0ca21836e821f0b0ca2084011ad6017c3cc836f071e04cc01a83b7298a35e42118d91073651c425a9151170e043c91544238586144c0f181dd18c51006161836f0192031c6a042c3880235ac3cc83b7298a11341b7838f194e03041618d710a82108c67a42c39ad6100465385730f32160c1eb82c3076e4664b0883dd273e32da2a0c36f1ad6100465380c10f325a6c6c8838f026600d416183b70722150465b94bd0d6648f49e496a503ee34d46928d548a8335ac200969b1b22329c1c794c5089a0dbc020804d2d52331c69a882119c5125e06084238d721ad40fe4401847a1002073c0e72325100606b82391ad634ec161805f00820e3c21196192446160c2bd805308020144021804f06de30640998d71092e34846af8cdf05764e6441c8377105d125e6b594c5089a0e346938ce31a6a07946b3442386de108c24b850989da363a259c38d2409125e6b58d3b1af1108e6b5805f298a11341c782c306de04cc11c8d05198a04343648d3b0846354419b8d5e884741941b7438f9ad6017c6828cce858735ac02f8d0506de513411e8ccf06de05c46b141fd82ca5272087cd251a5d01e60b180e71251017e03c836f034201e42fd85e71ad65314235844d06de017c01980c102ca361c67a813b2c0645fc65b8d55008a043c6c8839d0c6e07dc916410f86de01e42fd85e71ad65314235816519ea45fc0cd969b2889017e02f8ca680f351041b7810f0276143c2888d6b06d60edc02f851300f25af421181dd03c6329c0fe945f22a20e3ca3287d683fb0dbc02f850f0a2235ac1b5810f0bce108c653917923c2144c0ee81e303c201e4b5e813b076e17eca62846b00822e8403a80af012a0b0c0fe442380f2017c6538c6306de017cb5e810f0276143c2888d6b06d60edc2fd85e7298a11ac24b945f22a20e3c69787d680f35a8402f8423194e5a841b7810f0276143c2888d6b06d60edc2fd85e7298a11ac01980c1092e517c8a8838f1a5e1a8c91e8095297a01e465b960319e9125e1b780c1006604ec6b58041174201d404a923d1b2234d41ce96a483fb07f461e44238a1e144c0f181cf19f50b0e28780450ffe200465c8537100907f61ce8cb90a1e14446b5836b076e0e3c8cc83dd273d043e087969b1a860dbc19d85531aa5043e2fd85e71ad6043ca62846b0a1e14441b583b700be32941b780c1084648f416180331b1607f41c78d330a125a92211c095297a01e465a960319e507f6087805f194a0b0c1c78d8b1ade012c1b780c10066143c2888d6b06d60edc2fd85e7298a11ac0fe8cb52c065aa46798d4300f207d409f96ba83fb03040198513297a1acc0ee81e303fa4f949e442c38a1e14446b5836b076e4664b0883dd273e32d2087cd6b0a1e14442b9805f0b060f5c1b5405f86de35ac69d805f019235e202fd6c31b2226046b585fb0bce017c235850f091e5b0c69d836f1b22043c67a8163199d043e2fd85ef25de125ca328cdd0fde17ec2f3846b180235e46c38ccd26e2143c6c98ccf006a05c40838d63048608f46938c49170e07c437c82c31876310462287610f6201ea02fc10f2d8635ac69d836f0af6160c35b960327524bbca1c844d00a64d346648401076e017c65c8d19291a221a02fc05325de33849b887ef09661f8c02f874f0ec6108c6bb8d6d19be11e4257405f8086143c2a585390a821f9c02f454b8086143c46187e90a96017a3f1c50f0a8614ec46144b380a64bbc67093710fde)) (q (ReplayFast.packedGroup 6 0x1a4033803d007600c400d803f008201ac8aa846907aa1ad420484f7084a1564462889f07021b0c70592f3227a3bd48839117026603042a794888f13071422b803d007600fc020806b0a2a210435cc46907aa1ad427b84250ab21adc90e913c8d6f19ac35b86b8838b1e240e288408f131e243cc85150f36164c4424887808e4aba442c7990a2a071422b866b00ce01ac2ac84330d2221b601d80411c1a44241dd912a8f371e6c4284839a29e455c770479b88ae1e643c484d510da1e6c41c486d8b2a16a42a18417274a56ba41cc8d50c3620023dcc2c91f591e6e22b84d50f12188c8dd87b9241a2c923c4c799038a115c3358b190f1221fc28a8067007e01040358b2b0ab210cc3448417243e44aa3c4c1c510fe115c58c861b116a13541d18b2b0b52105c97088a708821e243bc877723ae4504aee85d70f351e6601f80410f3220bc4634799807e01043cc882f11751e6601f80410f3220be30e93068f331e640e2845710f623142d48591082e171c3cf9141115a208626a95ae8f3300fc020853529f2214a195c4db1dc1071622b866b0f321a340e2832b007e45543bfc77f118a201629d88c08eff150cb2e45939162150c456432b807e45544638d1b11a10716035803f22aa156422b803d0076383477b81c51632231c595858d0b521e6446d88b5101213540b491dc838b00fc03591550ab200f477b803b1c1a1e6422b81c5117a235446286050b26194c45888030f8e13540b4877e838b1e6422b832b117e071445b432b8656115a400c069007a0104400479980d200f401d80410c36506c234846f07aa110427b84c288af115c3cc8862900311a49ee846e8ebf1d7c1ec47ef8a1649223ccc7990e551fae8b2878c8fd306848b296148fcf163c32c47e390b60b2441447d78bfe11ba3d8c30112051e6601e80410f17178c2f8846e8ec350d426442db9d320b6c79f475f875610c222bc45710c51d3e16490868e6f0b24848470b81664e9ca854457a7a6216c42c88450e16211403587370f9a115c3a7875f0ab11d3e42287370f9a115c03484e7098a129c3b08543225d1cde42287710e6e150c3a787608ec7219c2a9886c8ec3214c3afc55310bd1d3e27392fa8e6f18248cd8fbf1091152e188854a8de70b2485946f1873e571a376c07701724e74b0d46db913e137c45646d390ea137c43b46cba59e1902364c38309351b0e46684e311191ae644e84e311111ade35b84df09ba225235bc8ab09c2221235ac03d008212d423446378b1e47a22a9c6191641152e10d85a11b111506028804d0b1215fc145450982ba0abca8e44af81a60fd4a2b8382880b070c9d0946c880302fca5b438f8c96193c189436fa2da0d3e22d84630c010b0eb4a895285430ae476841c589aa44f2087c5950f15016602c90fb07ca43ca02cc3e907ce43c202ac077273a5262007c05500b25ae402a80b724ea0154007805f06aa17ec2f3846728be5ab46c38d710d86043c11c969b1b2223fc1c78c00821f01540e28059001e043c01d94e71545071602c945f2d5a017c1aa85e70bf6119c02a800f047a35146c38d71017a1b0c65b8935076e071422894e7199d071602f8bff17fa1cc42698d8e821f351405e8cb680b3003c02f83550b0615cc1e989351af202fc65b405785e6058202ac0af1a19003e65380c3038a0b0ca2f96ad001e34f466c80c31a8611e402f8349017232c40578d010bde15ec02a960319d603ac0c382a1021e351a02ac0c3017232c40578d0100be0d542fd85e708da3304669894f02d205fc675400f86de071465380b9015e02dc00796a9069e32ba007c36f2d360b0ca2f96ad015e015402c805700be10045be8d0b19fe3214683834908f20df436d8737001e5162200d69b0586517cb568cd719ba2bfa1b7c36f2d360b0ca2f96ad015e5a842008d031a1634446428637164d10060a6969b28be5ab4694945b19ba2c0a1c7c05f0a1e32fc22895d519a2307c28b8c4286df0b0c65380b9018a02bc6848cb31aee337c2f7857b0bf616142fe81871aca05fc6be84950d0a0be423b8ab7063231e2161cca7018a0b0c6c180c5015e342406196091a810b0e05b81c524ea329c06180b9015e32bc680836f015e5a6cb548c851a22341c66a805f06aa17bc2fd850f1a1e126c23d8c3f1a5a33f20e2cca7015e071416184f91a190b0e06280af1a1213ec6c141c58bde17ec24a8ca72d5a07141c78d870586338a1c7c05f06aa0b662c1857307b10b0e27380c3017202bc02a805900be143cb5c8caf1a02341cb4d96a9069211e4642837d174e30fc39783570ebe12ba0e2d6ad194e02e406280af1a12337c6b68cb31aee11e42c285fd030e05fc17c8cf1156e24340ab8afa821f1a145ef8c78815f016402f80c10176043c0e28ca3191e5a6cb548cab19320dbc65083490a5a02bc64982c3192a03ac16c837d080a51a216cc36f194211ec65442c380be0dbc65083492c063244654847b29561ea2057c0c1038a043c651969b195602ec64796a919320dbc650852d0586013466380ae8587017c287803f05862302057c1c50182043c05d8c8f2d523264651969b19560dbc650852d0b0a17f464a80af193a0bdc55e82d908010b0e28b8c96815f0b0c01e8ba1038a030408780bb191e5aa464c8ca32d3632ac1b78ca10a5a017c11b8c970a2e063c2f7857b0b0a) (ReplayFast.packedGroup 6 0x23542cb88290c22190c0338519076e10bc2dc826104c6183435687c7253518360e2806700d60a7c69f45b9856223542cb80670a320edc21785551052486c434832321c10b0615888d50b2e20a430886430b72019c28c83b7085e155400a81c5016a00fc68f8e3325361f3c3e382c12b72098c4348323200115e60338519076e10bc2aa8015038a02d400c803f00d610342bc8d1f1a4638cc306900128ea3f9414f825f1fd518362c8826104c61d9c356879e8af315e40e28067007a01ac14f82911d6915e641481c500ce01ac15c8579053e0a4481f457980d201ac16b45558062218a28cc8590a320714148880c8a330ac428c885e8aa70ae47ba451990b220a430881c527761f343b88519103e0b24ad9881a8a3320a49dd87d30d3e1f3c3ba858f00d601a416b830b038a019c14f83dd056200f401d8041285631c41cd87e3208e3abc81e8dd7068a1a4c0b783bb0266139c375446d862655ea232c43b09990ac615881c500ce00ec01f806b053e092a1dcc5a10cc10ac6188806b00d20b5c15888590fc6154c035855508ca0ee485b4465838a207c435950710790ee63cd880485630714035831100d20b5c158865d1002131423687e32a9a204c44d883319862262150c2a1210a0aec762405980b2397c73083e31cb90ac62a982b10c1a0ee431d88968773154c15888ad0ffa0ee443d8553038a20643288067007e01ac14f91d32b421d8a158c60d0aa60714034806700d60ac440f87ed0ab211941dc880e88cb071440e881708ca18ec40944658a86163401e80410a321cfc1ab81691dbd0ac623288090c1a00f402086b5113620f408383b9056221fa1dcc5a1038a019c01d803f00d615e41dc46b58c1a18ee2d0919e88cb0714033806b053e181c31d82910c1a00fc40185a123a6467c41d886911320b24232463b8c1a154c03585590c7641cc29c88ce8c77150c83c460d8aa600c40e2806700d61a1c41388cb11ba235c14f85590522150c839403190b600c431d81c500ce01ac14f860d007e474a018c85b038a019c035829f0c1a0a4c018803f2a321ad48e987628d6b0a4c42d95190c1a154c66188368b6f163418d85b7241647048f3466f856e3aaa31dc623052621a441d85930606200a306c03110bd164e151923288db01ac03482d7007a0104435882b0e6e2192150c2b50541096601f8041170100c60e2880d006221642c7883f04b20c1c3f940318062115e0e28067007600fc03585a3043e0ee614f824e80630a4c18d88590062210442d95352c1500c60188844852707144064259863a19ba018c03110a209643e3914110b22134410885a84b3096442c95c10c1a181401f887f22aa231a12cc2590f9e1fe494d425980ce00c442c83b7086600ec14984170ca219ac3448e03008243fc1dc803f201636042d484570b1e19140e287750ade171c2e585350a2e53e4463881904b250ba22bc4170b1e1f743ec87750d36172c32c828d05f655ea149c03110a10a3e20b91248063113401e803b0062006c01f804100d60a3c149846d08d2115c2c9915507aa1564204842509ee4bcc1c0913d2026382c77a91070266445c0f880c12911164e01e804108d21274147829308da115c42c85a9007e21fc30287992c9214d4a7c887a85271874301828f10b200f401d803f008211a435a849d052659ac17d84570b2621fc2bc94148b271874b2486c310f5115e01d80410da659dc35b429390b21f343e3877122820a4c31193fd0db656ba149c8590b52229c38688b4851f216414782930c065702149c28f10b216a4149962b2b82181445a429388da4a6c30288a6851f21643e39141051e180c2e6846d23720c6c42c85a9038a2054b158816851f139c416861d105e1f343b887cf0eea113442c858f0b5207140188817116a1f9422b85930c4611cc2e485c70c7218ec1478293082a04f4354482f90b216a4b15882d0c3a17a42f187cf0f26212425a849106e6216c42987a710ad20b63e3914110b216a4236882c88af1f1c8a088590b52115a416c82d08af115c44e482d90b216a4b1588488cdf084c33747f98c0a184441e478987d24e7a3c1d22523e11d862d485c88d73417c1dd8dde8a97011c6b344578e1a21320e2c8590436115c0e2885b0c0a00ec01f80410b52163c2a5824f1b120a3417d966b0f9e1dd42e485350a86149c429454b88ae071442d86050b3a594442941c5838a115c01d803f0d72217c3258783113621fc10d9415029a152c45a82fb07b620244358439107a22440ab8319054613843b0478390be152c0e2885f0aa61ae43c18789059201ac03482d7007a219c43288690ab21fe42a181071d891e2622b844f10891e0e2a98457007600fc41b882d0436168c127854b10760a34415831927c51dfe8a0832a8d73217c2a9885310b61ae422b86130f06216235cc1c5108911b601e8041088212d423641c5838a1e2422b866b00d61ae434585590efe44ea3cdc5390a86233a35cc03f008220ba0e2c03d00820714234849d0aa65a5c22b87890d7221341d1879b118a589c44f479b90b2115cb2484df10911e260e286b5114e1ae422b8b2b0b5258ac45a46b9838a115c01e803b007e0104035878910fe455435c88c68f13071422b803f008201ac3c486c310f6155ca7c47998c4600f402084690d6a127443a863913c221da361c44d0cd6))) (q (q (ReplayFast.packedGroup 6 0x3b5a45ac1631de922c67b484ed1e8522b67148f8704be3e52455c5730cc1229e314862b15fd227e5b684d116f122760688072911b03fc446489b8b52574a44cce051ed605a47764897a82206640c980cf00e522563bb84f2912701440ff807291233bd40b18fe0911f03fc300888da5e20582445c5ad0b56169c4ef488982ea05cc74d4885910a135426c8a76910b2a1426f8a7890cb2a6454784d1150520e641c8dc91f5e05d4748483990ca05c441c4883940e10344ee4881882e102c4a4487f92e224dc206894490fb37c4767816f1f6d21ee2f982f284b3096499a8b7a84b3096459e8411166d21e67a58f690b8a3dca43bc039006e00cc6ea487582ae569a436cbd310d921ce7d08f7905723a42438c01d002e0582436cd730fda3152419c70f23ae055ca8184c90ada20ca435c7df0d3a457a434c41726b5219e181859290cb4cbc76448638a76006a42fd19913c5216e300846706aa017a42cc4dd08221fa2428c1711ba518f6304863c90733a440b98dae8ef71d4c3bd465b8c2e0a8c32d46d5863246dc8a993488ce316bc2d48a0e8963081c101824a823b04c425892510239196631184d50cd9156e26d88388347527c1dd81a2898f056408395ac8237196432b855b0b9a1a82081c4d510a219c48f891df098d002e081846a8013079c36a86bf01460024005811a90af0c8c98a4853863a4d42428c4d50fbe58f499f8b2a85bf177c16f484d8a6a2e9c94c8c3e8bbb0c5c2ee46b582ae1ad2424c3a328164a6a34cc1570ab9177618085dc8abb0c04ad287d5038a1f4c2e8865687c3456ca4d4267868249643d741e580921a640f241b18aba084c321858f0b5a0a4432c87cf0f8e1f4c37f87750ade459c34f94cd04ce31c491f95a506820cf405f83e103d606c2422c6472c1d210601b80351d5120fe2c791ab2c450f0e2cb83c2907b036421747fd881a1ff241dc31727d920de0d481ab00e50f0e0198039078520ce2ef82e2905f19648ce9614905b078401683828e8318b41bb85b109ba0e9421d874107d5005600a8ba0905700549134829802a5a72413c01529c50d8e00a83629047005491c4821802a488a40fc015287d207600a916084530054114481b802a4daa40cc0152511205e00a92868f4b00543d24815802a47aa409c01523a9110e00a8442902300548e6480f802a45f2017c015005d01ce00a8072901b377483383bb20b920262fd95e500bd2016326955890074e4ca3d480186364fd23fec5972c5d12ce02584b280cf0e6403344238182108a3fcc4dd24f90b9631582e48df300dc37c47f38b1a561a3f6c4e7249d1ef633587bc8fcb052457747e38c8e590a38ac58d0e29039e0b180e68f37193c9804401808a10023ccc6112cf91d8e304931e8e7f0eaca2a46c18c0a309a2cac6170d8114762ca851c812b04ac04a41e583ca52e239bc0471e691cce099893284fb16fc13e47158b4e482a375d4c520611b6e2d595ee8da70a8cafd46c3abaa3032360c2a32b8915a630393fa84d3191c2b4415b8c8e056a0bdc26902f51ae631193868d6f00e4a44435b8b22534a084cd9709da0d6a04ac0e50211001e1dd80070d660254002800d007512ce06484b286f304ac072847b06f2308a033c4e900cd1ad618392808d5f185c9aa46ad85f65882202d0631f920cec84e41af835e1012328c3d70c77034c218460f853e095c357460d88f6490a1a7c34f26c1039e05d80e686f31b043999257001a0de21aec34907160d722dcc03301721a5a2bcc46129c1157e03785568aab02cc2df831f25a107f606081fc8a530e4c1cd90f48a33138cb24446d84c2097c81244579c7a38dc12e8e588583105c3c684d123e61ddcaf142b19da605bc6f94293804e00ac0b0426384c63f041978fac84c70cec8de411d8262047212cc417081a2d2a0e2c7150faa477c3e984cd0abe1962035c3391c86097c80e40699c4a3e1412f8f8e80cf04dc23b96ab24a21ea2020c489275600ac1c2403fa1c237d41dd90dc807b183c9589538807700e41dd839325b900c62b8858104a500561588015007a14d401888d511020964464853711a500c601e8535038a00542aa8519105200c401f80410076203c43e88712776163c3e7877518e2104443c806710f653e4294852710e6178c2b887bc80cf005401d887d007a150c43f403d802a00f401d887c807b0a4c00a88290562006c440803b838a019c035829f0562115c236401bac724eea00cd0ef04ca40e200ac0190a32071400a8811111e16b415888930b2e20a4018803f00824eec14887cf0eea172c2e484170a6a222c03d889111065454a7c888c80330714033803b008201ac00c801b053e1ae200dc519002a223c00c8067076e10bc03585c50aae21b200cc519002a223c0e288110522019c0e2806b053e146403383b7085e41b200ac1c5002a207420685ab10360ac40e288232d16207a00ac03d00d200640338519076e10bc00a81c5016a00ec00d8041070601641dd8da907c6368a00cc519038a006400d806b07ce0f9413281db070640aa034c579007a0ac446a85970aaa20a401d8041243621a403483e7064637dc1dd90de80d3005403381c50a3202d403483230aa901a601d80411cae0eec6d0403d8af220a40338519076e10bc00a81c5016a01a401e806b0582098c70782b9059e391a131c5790562) (ReplayFast.packedGroup 6 0x3e9415c8f7a96d7162cab083b480f304cc03c4b518c2259aa3a0cabd16d62d443a08b769a133fc476082bb20f9341e0258049008a38d2682cce91f9d340e01a8039006636c2680c61d2a41144ea5286cd0a251b1675c86c51e2533fe27b88029963325c647cc8f196133f62a28529221e0e2c87e4cfb86620cdc85c4139825a04e47914b8180962e022a3c5471cee04bc7464a95952a1044ae84cbf86660cec8464c5599623f0c62a8cb8834732fc0038de68133078c0ef81e8800b03242a881a70dca1b9c91e80050a8a0e4c20a80991bf900163538049008e00146df81a31e1533e61c293f89923324474c4cd7825a04e478f4cbb83ea32ea647c0c7191d32c664780cb0186372a64fcc45034e1b9436391771e6e335c9d68c9e995302542a286a6987b321474c8c911fa63e940fb8cb0964f00d401b80331b55016e7bf8fab1f363a7415c805a949b14dc2a18b268a9732a4891441b89da106c776854b1e6920361ea880d187a293459e92bb163132a6276913698eb415c87485c521c1217642e8b1896432f4c4428b208a530e3429445458a8a153429e8c74994b32946544cf38bce20223ebc5eb0fad328e2a88ca3012a3eaa678c101102133ae288924a819b033403e8b36997f32fc81e4ce99f2e17147ee4ce7819a01f405a8c6f0e5510062e284011c2504369d6810c9957011c6554cb58b8a564465a4cb3996641f419c903e98ab315465842058aae15441028d1699c33e547d283351f61337e2dd840319b30ffc1d8838499af3a9465784b3034e448c37286e727921bbc878902929e64012259c0c9034e1b9c37486a7096614a2657c047195d33561f49096984f031c6134cb999723a5a669cc9717a72f4c6134c97910a325a362d3ad01ca1b148c986d101921ea4830847b20d1334619d83331d7d326e75783371d61043664d810c999b4dfc3178ccc988b04cc6224ccda332126a665ceb306623aba663c2b9071a1be2662c35500be090c12482350a4a522c2c54b4b8c9a19e41738600910b22147e38eff1d2e2d2c7e941ed83da07cc7bb48858b8a22125e9c0cb17a507d60fa81ed03e632f47fa4cc185221bb265fc5c521252c867458f931df62c847cd4cbb997a32ea442c885071a3f2a289c5130c0132f6a1281e8997707bc0fb8fec99733a2c2e28e9c98ab102444285c518a932d67c785c51f55039e61e80e699670cdc19d90488a2f564419b905086bf00dc28b839706bd150614d83250a8201ca2dcc5b9248a4e52658cfc30a963bfa657c04b00923c32655c049008a3862654cff303e242c2652c1ef03ee403a651c1ef03ee3dfa64cc0471931328602881fb00e5326e64d8f0705763c5a64fcc9f1d8a07c47514c9f83de07dc755442388461a8a648c409190a3c047ee8c911f4d326e15b82b91e1132660228e16992f3a2c7c18f9b03d63152611cc231631151e09a813302563bf204ac54f0a8e14fc63a40779d2e372c04a80771dfd2276026889c992b02dc642804d00e5324e649912b07224442649c39b071a446205cc0b9018a38ea648c39b03ee152a647cc8f018203246ed4c8f9b8e03147ca4c199832388c05c8dc6990b321464780c5017e366a647cdcb017238a2642c0c1019202ec6d24c73a07e0cc482a4c6f8d16318e33c8192821304e40844c559f2a3e6c77d839b0a953126822833120b1025601a8e251c52385c7178135008e02540fb839b2611311609c812d1cf130fe1928196987b41c42769066987711ec3984c27a6f64dd471d4c238a7631ba60fc19101f6065260cc0c101763672073cf9b1d7238fc0738f48981b0c5c5604c018b1e18148e14bff9c823e7475d80e71e951d7e3af843297bf15d42c383d6939b3b046f18e4700ee3c6a4e3c28d250a0ce419a8fac9107271c44189cc97a702f47144ba781d633a207dc64d024e19e407d4ba1818e032c7e94b879d3a0ccc76c4b81808a387a02dcdd10186016a5bec0bd0186366a02dcf7f1e0637440f6805b0a952d2e1c8854a86a34ba41c0835108dd2cde39580b48c1b3bcc7428e7d0c1a3b8a049cf031c5e374405e807780ee024a592cef715323cf2590c3970a952c7e6dd8db309ee36d2551c0d90865221674e854b1e05219644288649533130c2628473089a1ea49a993ac941f033c0d64a078c9a192c34641e983d2281c0fa81e7203d281e0f4901503d641120f4c1e903ee07cc80c43a983ee0ea24f0c6190b325482365cb2b082e10445cb425f8c0a0c2c16486cb28e5002612f800893bf05940b18dba86f30fa41bc48b191623dc2049d6310125230e1f488c292fb449470483bb220925c688683e707c639924a9c1ef03e63fba003c393000d252670a8ee51dea0fa47638e151d0e39fc499c12f295100ee1a4803a920716ecb2548dd86720cec83e48db8c92084c2d6951b18e1235e1b0802e91ab15448cc952091a710ec961961490d721ac19548d190561e6a1dec5910eea1cf41de95ff0b8d233e30b9344919b204c8df48cba49a16ec2f791e491930c448e448c78a1e16742c548c58c8e105c1d185cb0f42475caf982d2918702e41bc4001808e0a2492b80010d2d23061f2917312f9125e1b6836b089a0edc24b48bf81ca51a208dc30d256a1f1c08d4267862e0bf413348bda006422c15c8ed685cb055c172471782ae0b8c38b879c917706e40ee48b7ad26)) (q (ReplayFast.packedGroup 6 0x3f2c3678fc48387151c67e81a31fba00460088059819202ec73440119d4a1a9c35286a322461d2c37a8727083e01641ac86b70022401c77181c3213d068e34283151336163c186966b0f8e1f4c8b3869f067a12644cb82c926922b0202ac0d7274613ec27b84bb0c9a15fc33b85bd0cf6531c22f80ff024e53a200ec4f70116015404984bb06ca525c27d8c8f04962ed40a9868709ce33cc226864d24060e1c00e91ad118e18742ce81cd04364624acc82d70aba038c07f81e911d619e465886c523262e1a00ec0930c822ed41c4801c812715dc98b401d86ca12ec00e80930526087c191887b0931024e1b5878b031a1a1200ec44d191e2ed47ee9123049603840498027003a0dac0d1409386ca323c1258bb5089a03840499123125a065c191948b076924b65da844d0f16005c0d1c1e30406151c28b81a2802f005c24c8160812732e40498f9a91fb00b4012802906d605843c5849886cb15c4ac0423b888634a202ac08b19e619348c1823b0c3a1674a9092990a4a0d94996820100aa08aca6e834c80ef2ed474c8c911f62273415b807680ab13dc27d84bb192a22748c1868719e6193433b85bd01fe0a7c030802f176a054c0af855d11d639bc703913722460f9c02a4109a10a394c864810921ad15764c388ed12d2157449648eb8a762af44758cc311f92ed65da954f02e605c46db4bb59d3255bc6e6423b89ee12ec6798bb504760f54a4b820109f612ec32686cd00424ecc0398679053a3b7211dc4bb176a080444e823b19e6193461e822b29161e2c32692830932566261ec4fb097619ec6984bb5870e460c34384fb09ee12ec273808b006255f4a4b8bb5071230f41da91f506463b7261ec44d0f161a14904818d187a321464f4c518646065a5dacbb5188a3ee474e81751ba1311686981731c0d2ed64cd830d2a9d26162a18bb492ef053434948819fba3db40b18eee8a8f31142a344979bce3d4c24b8ec490ff21fc4408411125d18fe31f8e9d1ba205a47a0438992ee2612122c231048906969d983d481171934045861b029a1a1c9c99275034a052c088813f2302318c07a41a5834a08d40458687272649d42d0814d2c2e186c32683890cf652142c5809f079211bc22c8c4997d630e60a280fa87131a1c9c9927518920e2254dc14b2571069654d81a501161a1c9c992750b42053469e8beb8cf619340c88325252202d254dc08b0d0e06949c99275071334f40c942838f161caa0d2c08b04e2504c0d242718b420534b0b861b0c9a4b8a0d2c08b0d0e34649c9843124ea127408f81a504e208c4a7482758b7a0a0a138c5a1049e086ca7441a58b420534b0b861b046e08b4532844d0c9a54dcb3194e9032e521c395829b04ea09c423785f30c4222740de948b07120d540948813195e038c54d81a50a962c642b48beb187225b462884dd0f5906966118545012a06840d2892908363b9a54dc2d11536374474e8fd31f563f2c7bf8f8b018a331a37cc2b90df12a6e1688d1d16ee2a6c5174d1d984634742088ae48117022c3494d3d828a130a674c0cd03293126326807f2746058407880f719e653a42de872b2ac21e2a053c1e919d2029a1dac64105260daa045c4bb09f6022c1da9181027e2d2e6738190876b0ed404549818ae61614127445b997e31221dac4f708c20f5422d846309f612ec0889181062600ac01180f3253a0ed433d8b4b235a50ec2a889811b21022e168808a88b301fca43408b88b2022c1218cf309f612ec2a8855f0c3a45549d18935183d11660458cf309f619341898d3d08b2117c5a58cc50cee4ecc06682ed0329331611a9561198934f604583130fae08f469e8323253934f627d84f7283e31d269dc33b06664222045c2d1011519062d183d68c7f49cc77745cd8c7e17343204d39991e3f3c64b8fdd0a831714a9f408b81160c8c189408b811613ec25d8313253a0abc0938192811713ec27b808b0b3a08fca0f855118e9022e27d84bb283e1504901808a8a8315043c584f709f61a142de8c751a323b72699ca9b14c5150627d84bb0a82147ca0f808b8abe460c127808b043602d4698d497032d150622f845919e619342a0867b0cf22d2c95e454199e613ec27b84bb0c9a0c4c10f82ed276619dc2c5949718ea065c76e80d10a8131d663a8d2f19d23ef2697c3330c6134b62c6860727b24ff2694c61d2cce00ba693c61d20dd34962de82849a473fa481d82b91d61091e58d841115cd08ce12382328e231fbc38842a58aee0a92441c29111052a7622c8ceb06d52a6e54e85431535348682685c5153d099e148826686a700bc2218352865b0cb47de4d1f872e0e448784d1d9846150c29d841117dd33ee69c85ca865b33ec844832d20f922b6a52861d039d029e6838cb91fa622b47d28fc71c5234445e98f87006a04d41c8852d014d343e9ba8d0f0b8a3f748c98eee9a1f4dd475b91931f2d34266878d091d960ae47fc4d19828a525a68bc2b92141342e3378d0a81cf039c7cb4cd198923e6a5bbcb771d2d332e6688cca8aa73a2c2a98f8e9a233f4471483e91f8d343e68482b7056a3a9a337c99b246e0c049ea42a19a1e0a843378ff49a1f0c2c4cd4d0b932e266a54fc2a11ff9265e4cb8a9f0f9e1f1c3ba91672b4a2af4a758a3c953f49b4a398a9e98ff163c9ff8b50933731fcab28c76932f265c2a1899a96ef) (ReplayFast.packedGroup 6 0x16ec89a93f8839354fc31f85c51f9e0cec7a741c38d26186c2d08669290a08d48c2809e834733b4686419d88da115a0a1c0532bf2110c237410d8756544a084c4fb278503ee3d88741061a0c2c47840e799663382064c5410d4503060fd88ba8117460404540978d9a4eca045d29d062501de07f82e92b3101d6b028692804334b4313862512bd005e47d8305153d0046008846308c2005c2ce95f7282e155a00bc08b0022118c866869309f6005c045801108c643340a594950c9a00848c08ce700ea31bc54d40758ae61614128402189f600440a5802080ab01fc01dc0f102c1005e045801108c6433434986872c1200440a59495002e4604673801102965824010d181292a064200bc0110296005c068889d0536518405a4017870e536427b96090022052ca4a846101161274010819102963284657960909ee3214343846107aa55dca6c849d01e2005c1c48fdd02a60a3461f8edd0646222c90485c90f4605843b8855d00ea173419b8108802f321467e803b13360c347da819d187e3b74191829f0402058403a801680435254037829d1116064434380f1032e19ec0cb8153190a0f54abb828d089a1934191920903be32bc0b08075011a00841c4855d1fba172408487a30ee20cdc2e6402199fa008401dcc451fb90086642899b012a0c347da819d002e08ac02f8d4f1abe00ec64e4017812a21dc65490c50d7e1acc00b8ded1b3e37046f8847b1181005e04b83bb218100460458011002e50c43494017802e00449c984310116047c060814f028a01dc02a802080ef008403b81908043024c5da86410041030600884c280430e24010407780b24e8a00bd60900224e4c218808b023e0e1c2618151028a005c02a8bb50712008402cd50d0d25008643f9122802f0a342268021002e0d545da8c85071201dc2a58b1912da25bc2d393ee8043090489f8692802f2ed464283d510fe0e248938fd31c023ba48878e690a9604cc1f483a68023008400b861d06a2167400884fb09ee12ec2738cf301161134a908367265a01640268935176a09441258c8f0442086c10f9203039a08ec0ed82d701c607a406480fb018234e4475919311da0a4475b40c9991e03244758fdd2326332a064c8ed052218c202cccf30976005c30e801109f6307a010c017002213ec25d861d0b3a33cc8c185250402227460f401da98e027a00bc01700aa0074008868709f613dc25d84e7011600840c8405599e6193449a80cd191a19dc3c583c91df1008601083890aa2113409380e301ce2e847ee8d0f23263ba2010c5512a7e22042e2899b061a070c76581631eb1007600b80110d0e13ec5a58017045e53640108389070e12ec06b8ca100221a1c27d84f719e6022c027807303c60a6c6468d071fba049c07c82f7120a01641c480550266007202ac7b11da1008600b94d90472004434384fb097633cc04586a3133602545a5830d0b1e0e1c06b8ca1048208bc146844d0c9a013c039829b191a222c6838021290a162c0ca809f07920c5461c83b70c0659ac3e787d30eea1a7c2e58341019243040ce835f0d6e3fda010c67b0329005e27d808b176a004427b84bb09ce11341c385510712005c12580930c820084060805500de049c015802306d60a0c05a40c1991e2ed47ee860d0d8a464c19c80e51e550156a7b81ce804313dc045801709f6323c1258bb5071215441c38011097633cc0708fdd1dde04cc010807303c607e46838054802f13ec0458bb5071215441c384f70976139c2268017009a0344a10889d285220840f1829b0402505405a8b27004e008c1b581271dba3f742a38caf193e12cc0608e00802f13ec0458bb5071215441c3801109ee12ec6798c851fba005c0f181fb1a0e3bbc0998055832200762a8844d032a30e4093845f01c633f4494401789f613dc00884bb19e6005c1ea845f183d005e27d8011032213ec27b80110aa2022c5da83891fba321400b8387097633cc326804f00e60a74a7b81db1a0e0654093801d250608aa00ec3890aa233cc2268c390286049c22f80e319fa3bbc0998ca51251005e27d808b002212ec33d8031040222740ca40118976022c00e94970022167430e807f09f633cc326952106ce332449a932d047603fc33c8196802312ec04584fb003a0154a4b801100fe054c34384f709ce33cc226864d021a02741da858927720f243c580cd002e01940f1820303f207244098d2501c603fc3018547070e154467e8d0703460e245908c27034e448c49486e91d72100476f41a38aa2068c351cfdd21a605c477741a39336068c18685c511ba070a1dac4fb09ee19348df8ef9298e058422f91a929d1043604584bb09f6007402a8011274624d447e806f039e4da40378559016e12eca4b868709f613dc273844d070e0ed41c485470d46069c89186e30dca491436386ef021a3b447798eab1c263ae415087871b2d1a8e7cd8ca311090ed647e83b500de15649b48fdd0a2f145c85843b580de1564abb815313360c3461f819726d20c8c149836b115a342c6908d0883873e442e28fb080ab19dc33d80cd1a61004600e807f02a61a1c27d84f70976139c679844d0c9a0a3406b8239045e0904650918327460edc8aa838700aa525c2c59561195e1f5c3c58cfd037a033400b920900ca078c14d85470886204c30080e30c06070c1c480111d3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1425e8221068e10042ae828306be1a1c27d864d0cd612740e78239234e16f48fa86850bc618341da86a3002d073e27d84f70c9a19ac6ab81cf0bc619dc30683b50659073e04d864d0d0a15fca7294c7039e14840e580ff06c50326002835f000a0e9c0028401068e097c064847b864a469a064c005097a0d1c12f86790d0e13ec27b8221013a168c064861f08f6531ca628c4888f7001425e82210b460d1c2c4858308f5032612f867b000a12f427b855d068e088404d864d0c1a17a42f580c9118e08741b184c1028a0402064c64d068e0014110825f0cf618342f584bd0cf2033427d84f708020a0c335858927720bdc0e581dd1a4a01ec07380c9120a23d44728cc312ad097e00284bd09f613dc1a382210506127412f867719d1097e9af86870c9a19ac34285e30c1a0ed419686a30472005e00b807b0b1a256412f8af48c1b508c1e4939a8b9b17f42fd8cf0839f531c1b6802d039d147e0b58f3e88b7073c366802d00524e1215dc53b15e108860028541000a0d1c67f82bb288e088215dc005074e19ac00284bd09f60a0c15d83b50d46001428f84bc84bf097c510432d865a116c65a8f9a85770aec0028347288e143c326859d0cf6554a2c2cd0703d2039c9ba854719a652b401a81c2857700142009271097a13ec67f8347057616f48d38c74844324d42dd82208a8b189c3128afe8577193434285e30a8a508a15bcd2305760adc7f3454586e255149cd4347800a0d1c2a0c14b09810d1e1418005068e13ec3358bb50a4f01ec485451f8d0e19ac03d893f129e255c4ac89310c0a4a544a844bb9f2e3ed419a8fa68507001433582830a1e0e9c25d8977050512ee1da8d9088db05bc43f4283800a0d1c343846d283e34641d3800506be0d1c27d800508da12c4a238283274608d4121823d09ee193433585452ac212a41da845b1a0912c60a593a8850700141d38347000a13dc27d944708da157414183d50f0a168c40f84b1046e19041d6836d251a1a1c25d906e89630f5432083ad06da168c3c2864d049e147c29081cb102603fc33c8c74850700141d38282892f011c5c0434d8966347ca564283800a0d1c23684fb09ee19341418237047e08b41a885bd29ba162c68c866b0e5630fc05985e3069a41bc1da84b11fb90a0e002834708da511c27d8585050600141a384f709f611b424b85410c9a149a2c2c005068e13dc27d846d092e1504a23864d028a1514293c2451a0a149c2584497800a125c0a284c08a4f001433585270b3a0ed2293c66b0a4e0ed22aec063098115162de867b0b7653a22a0c6870cd6341425883b50afe15dc29184bba83e178c34244b19c0e448c89b91030e663bba24bc34709f613dc2368005288e0dc4a5083692a8a4fe42ce8687283e0a4c90094e888f71a1c002861f288e13ec326847b0cf630e4ab0967517d511ee27d947919d111b61a38687062613ec23681450646064a236c0050981100603884c0876b01ec5ce43a791ce13021afc15109810d467c084c0868f001425e43338666422a182c23f24cd07d665d81f51fce07c482242d7a4e63a0c0b28db6859f3a647be8dcd1f4e3cfc7c48169035d0a0e2de867b0b76525ca744109a30e4af2010c58f105d0046181830f15850016008802109ee001423082832cea0422141c0050022008427b84bb059e337c14193f9070a00ac08842cf804212ec002846300221a1c27b864d059e2a6c2f9867901150b3e288858319f109c62ce9520800b004401084f70b7600141d592a722a2531a0e1cc9b06760ce475e4005800a004401084f7021324d466f40058042004400285a32ae9001601084f709760044084827103860a0c9fc800522a21e2a002c4bb059e139ca3c818f00090b3e115824b2316147c2ce8d008457082444e400585064fe4679844d059e0a0c9fc95f91a062ed42dd864d05ae08ac44e920903c607ec2a3838507120d1c7ee80051a1223ba16bc24b070a0e2401681cf03c612c428b8c54859f4544afb428387f20a0c04941c38022008427b84bb0212070c2f186790f1645449fc948b14ca0a9490181cd059e31d20e1c0210d0e070c00842718022008427b8cde838749341894021ad66193400885bb2726008467981c28443579c04f4021ad66008203ac1731b89016e7da8dcd02da3cfa010c011021216ec226864d093a33cc01083ab0b460f6c1ec858b0986117c1b38361044208740388063025205440a28559005e500c03a9151195e0d542dd864d048a08b40f482710c4219e416b838900b632fc66842d7a4f234bc93c8f9705ae15a4148832f141614ec7d542d785220cbc5068a111a363eaa138cb2701c6193407f82710712016c24b833b20e509c6a9f863f1846151414b81a10d2e409c6de402180ea200c00881090042178c33c878b023e0b448a893f92916299463a4021823e00820e4c8f92ab6249a0a1c29111c2105c4744021802251e4349861b04e21684401810905ae0084819827719bd0086965849d00420a941278203044208740a14021837e07241c48fdd0a962c64010896c85af0044a3c8cf30d26186c61c82712c2e4b2c40181090b76113432684c32bee3b6c0e581cd00c64ecc1228237102a038c8a88c8f117607a40e48c9705ae0c94475854b2326183216bcb19130625a44b0841b09a240ba141d3f907fe55f4100889c8407) (ReplayFast.packedGroup 6 0xac48c192030aa24e8c04f92970b3a239c040831304990ac600293d32922337c1c3800901aa027c01281e11992145c11c87a50de64492019c5a127cd00c62bd93b30d9d00260048145098200240a28005024e008c02093d300621e1c1db929905620aec2828425085602d401942bb9a7a0022158d491030606147b1868311ba1adcadf42ab8f0e092a004c2bb000a4f4c0188787076e002481983511f02482427385a32532151caba83871dba4ca40198389031a3f8c70682ab1ee500ce99483891cea58fc70687892231002601982b100120aec00280310f0e139c9e98505084a10ac05a94e9004e0ebc04283230846572c30683130b3e4b5c37d4423a5320e247f18f3d1c1a54447b942b1800a00c43c384bd089a4a641c48f3d02163bda019c2bb000a4ca2004c2bb08460014282840900621e1c9949583070e125c27386ef27a6127423d84010b36572c0ef812903d2002401994ad056241e419d90b6806700d40198b1e88f74a641c490791cea33047064423857631440c886ef000a4f4c0188787076e12f49c98fcd089a49c40ef82930a8e07a4655838500125a0c218855d0a421be4649803308450aeea48800527a600c43c3928d0f0a19fc34185e306464f0c67b81ab0a2e0a7c100831328290ac62a6853d130504cea6b85048173030c05c4031826600149e9803108020d4493882b10c1909161b89545048a41ba099c0050062511c099842f22b2524c2f188ea826700149e980310802077c1d3835124e207a415884bd09ce511c2ae8521191e11ec37c80330266149468c82bb2926063466f42bb870e53a4657832305760a4c1b4452589ce04cc0d386e5247a353443c42b180620014150d3d306a20e9c125d4910a2d07fe1588fba806307fc0028031176a092c8c192c70c19092e002885727a60a8400293d3049610bca6b93690c19092e00285052066145a018c005006207fc42b93d32922060434086830bc61e2c9e181ab05260dac125918324065392125c5710a2e4c94292403183fe00c48c19203049500c60ff800510ae4f4c018949311f22ed4150c0a529060b440e485050852183414f82011a4e23bc150926a8393072458c403183fe00142268031110a23b4273842f29ae4da406989c717fd00c6a48800527a60e1c0ff849d11fa061c0c2851701b60a7c1008d27006219fc3c583550ad123f6a48814f03fe001434194110ae216049e181ab00e64f3c28b41ff800a07fca49832311d123e6a48818719bd21de15c8a948df321dc23d41ff800a07fc37c48f181a610ba474c8e90c360c4a476c50508d907fe002845f03fe19842b8868311d70c8c47441ff83fe0014476845f1a324f4c474941f18a223aca7448ed88be001447388e891d7034c461c505272507fe00281ff0df31e2c340867f064615c48cf831283ff117c0ff4569918625c4460894b128e15142b441ffa922053c002838727a623a497c88e70be6525c177815d02be05fc0ff82d10a2e08dc8ba88c30de725c43798419082a42cc8088ef1206a04d437c46f3948e1bcc5cb48e987720c4a473c32311cb4be434185f32665230e6498f331c063bac8889129118639aa470c58f0b2224f2377c6ef1831237627c928c82e705cc0b88dba91af0e5c1c890f6918f0fa473348c19ede3bc40b48e08915b497c9b342f185e219344464885885a11b215ac2b51a452206a2393a290ef15740b7852083ff155c2a883a7240601940ff81bd04750cc685990eb06623f7a40fc5810ae2523c1274809818a032c05f8d9c80133e747188f0500123e32401c14d01fd1ec6701816f1dd511b67ef8e09224a11b47784787865a0e9a3a0c3d50b3e4b5c1eb83ad06d9026e04d85cd0e67168c11a858a8e4f04ac09a8f24856f3e741989046856b0adc75782b51d411bbe0638b7c8d9f15c4af546c7984e2f4a362c06504411ade06e80d525190f2683383c9017a399a359c0bd00110ed605e83b48c7f432c337912a8c3f4e7c704460d938e4a147ce8337208d01d603a8fde87930f24833408b822203cc045458588c62a6a2aecddf1c1a171470141018be60402290c5211d7515062ac85168a433bdc2e28eea823f047c28bd12520ea171489d4457a012345c77342db9d3e0cec76342d785ae0b6a0cecef11fbe058c7b74017833a115c00b905689673aec0b18f4a89533b9c6ff81691ecd11ee8bd8f9c834b33cc0d2445b8b7606341918403076605821a5c3d50f0a0eac375834b07f90f2679890a1205a399c1dac12f00110d8ea62825e86bf2cdc0c8435387aa009c1d79302869b3ef469d8c72868f0ebc047432da40652fa02dc05b00eb01d46f781651eb501d60b38074857712cc1a6912285073e5c6ee816f1d6d097e2b9858307a5088640988d706a5073e40481a4802f099480b4005800a150400284bd0442005c084c5bb01934a9c8a89674802f00141d38016814f4ee4a634017800a0d7c1418347000a088420084bd0192005c33d847b0cf21a1c053861f0b4619346ab845b27720422053c2210192005c33d83470c9a143c0538239045e558425440a7800a088425e864d068e032400b867b08020a0c33c80cd09ee346427d866b070e029c463918903d201ec0738af526ea0aec3518517192d029e33c80cd09ce19ac1e493b90396077403d80e70a52161435180a70b8a070c0b8904c802f)) (q (ReplayFast.packedGroup 6 0x134c4f2453d8a7a15644a684d51285156626984db12d514f64ba894509c2258a1a5d573251a15d41a54525829a192c07f807f06220582290c29106761bb4724447b99e61ccc2f2847a8a3f0eaca6344c38b1206f440a44b38bf217f454d412b9e763bd47399077206e04ac359447b99e6514423785f70e6510ae10e8220840f187c73841bb8bf2081c0dd4371a5ae1d041b84423a2aa224c2ac81bd0d89107e87690b5065e41da07dc3ff01f5106635b873e83df18749e341ed83da3dd40f78f8e87e3522cafc916887670c6c4d043a9923e330c47943879f520cd47db43599e220cec79042d5a8a60b52099c98502650d46a98835109c2137c5ec435197ca138c619432da37247043b042bb865a24d20dcc1b91ecd0ac66ff85c51c0d07360e68d2684e3431c85183371fa10936a0e819084970a7414d8072840f0d849d982ad055e0bac1a3802e816f13ecb04927523224f1405b824b040e0022125c1b90951081e02293770d7e12a41258169040e3792125ceb70b8a3bba103c03502d204d41d48e0683b307641038e9902ce3a0a103c1d902e2147a0eccecd1f6a058c7ad41cf9ed63bb40b18fda83733d1c2e28f6c82731974344411f99e608f407f953d2762073a054c3b32981020602881b90441015606e947a801b4f342e540099c22369c0b48e20800b001400680090296015425e949311f2166a03acfdf1c1205947b7405580aa00340048461000a45642f785bb2926507432693d3064602a48c1903329da1414b3a95f7010224d40c683f1060a01d41c4965881530014006800908c245642f181d9000a0034a49832300aa002423085bb283a047cb5984e7084a02040c68935015104ce92e8bb8815357dc16880a91fc604e470687cb1ee502a61c4955d20ea0cec7ef40818f8a00ec0c84055801a001447c9492801b0014006808127a60d42006c00901520014a0e800d049a0154138400d800a002423080a929224f142738081089a460c1c3849d056257dc11e803310ae04cc1db954b0d06060467e80bb0576081c05f841f0e961d1c394924524ae4ddc00683591ec904ce0028009283a118405494910102052c90482b101ae11341c393a301760e9c8928f6f1e7239c48598419126502a62118009000a02040a594950856118409986cf0cfe17cc0a5850501be32849e9829f0b46019410080a9049603c40c8442b800a02049e9903288470024002941d08c252441c3844d12fa0e9e8928f392272445488283e3187509c69e99346835f51ac85340818012052c2608081001200149e98c8d283a06bc0c88c5100a906be004846308c206bc0ecc2710aa106bea48811f800a145a07dc97d017624ba040c0810b46001404080fb023e10bc9b485710d0606049ab411f800a02042b8868301f6060408f40fb8102168c0048005283a03ec0c888f1023d03ee00280812922145c2ce85508103002400280fb035e0c8c0c0808122fe18320d7c00908c20014a0e93d3035e065ca7480a9118503ee0ec857b0012118c32680fb0cfa2a6a07dc00908c2001423180fb283a4f4c0cc80a90a2d076616881d884970f642c481bd10250766002868306460204002860d035f0014004846108c6092c07dd5210aa102060048005010102a606988f1016a0ebc1ec408188c619841894019918e442a004c00501024f4c0a283a7001245642dd80a9254e130a004c009084600140408019035e08f40a28127031608e407c822f05ee0e9c8e4802903b21274a7690330a0a102407d41afa5423464ab54019810200140c29493000a0e1ca48808102fa0e9c3c383b70846051402780090d021a0c95088e50bc645d42b88c8d0cc21e9426184c128fe139c94c8201047a006207dc0fb033a06ba1d3c0090846035c1d38080835f3ffc81190871da606bc7ae442381020514002842b0982002421183cd0f161a04261842528365244204849d06460b4447480fb250910ae21180050f0e145a211c081028a00240028423098220f48ac94fd29661e2a211c005023e020400480d5074f0514a358126823f141408f437989663e7205dc9712d0a4432054d1510f161302040c009000a12749e9808101521e1c12682d106f240cc1a8823d006614142048425079a0e1c64680fb01750de600280a9074e183205dd0db1caa3eec7698f2d21b2430c46b80bb06f10e9e0048081074e0014054824d0f0e4f4c189941b052612f41c292b30a0a32341e682a0849b4f4c191824d18a10e9e0548081000a4f4c004864d03220134646807d0b9a0aae2dd83ab0e650a86778913b1fbe41d47388f392272445446b80c706f102a6002800901aa4f4c0548401074e524414f8516840f03ec86540a9800a002415880d5029e02041db93d328360a840c0868129261e2ca488787070e0d9c9e184e7055608f411c829f1942081c42b80198c7e0aec6498971017e107c3a3924501520064337926b1a650aae00282ab01010a8600280812836002415883b727a6066419194910f0e23e494c838701aa4f142738517053e53b411e81e319260aec8928971017e252401a82a0857739d43378e548543125c4a4841f0e961c9c3534081801224d41508081001222040c842a1800a0a84040c009126a0014004808105764e8c0c842bba726036428240818012001404082b1a7a6061c126d4931919020600480d5000a) (ReplayFast.packedGroup 6 0x5a2a07cc06f03b9025e0b28ca6804b0b440124055832e54dc07b802e805b192c0778a9a804b00949e293570d260094016864b0cba015404b86910c5e03e4230810c81f31a4431784410cba197c325846f19e603e406682bb0b76331207cccf30d2218bc220846f278a0654043867b0646521411a8ceb16d5025e02a864b004a1a443178097126a03341b182aa812f00b401293c5038d015601293c5005a3f6455180f92b8600949b0802d03223f641fb804d15460f1c325809a804b009404b8055089a118c23080ff12fa36546c98a9b090e122c1d340ff8d26192c230846301fe043654d8205171103be2f388aa812f0094016809729b610cc216806101a6064424580ef0912205c8b68463153602de2be8587080d025e012805508c2025c086863a812f00b40129191027e064202ad4e1004b025c02a8025016e536c25b8575035902de04b8055004a11040f780b724ea01bc2a040b7a322025e02a9356811f186c96b866108de522c2b895f907f902061c48b2480ab00946798441005a11cc02a808107ba023c93a859b0d2201bc06784192a2e2014317872b0912157c45d80b70792050c131408f810200b40128055010e57d464782d719e612dc220844d0b361a44503869308de18bca3c872b249a197cb3c957300e6078c0da818f04f657e411891e3012e0b5c0e4841b059d021e1ff848903210206016802500aa33cc2208081010e49d42cd86910d2601bc03080cf100a18bc32f81bb03321a14092855f0b0215fc05b808f10fe06dc1c490a520d60cbc87141b797f206dc11d41bb804a021c348862f0e5602040168055096e06140dd84a91106558a0ddc87f012d021e0408025005a0b5c43f8055069a00940168055010e020416b887f096e063c04bcee715323cc2043c081005a009402a82d710fe3f3c83385211bfd0206016802500aa33cc22083d50f0a2f7c0f7808124ea1a44349806f0c5e197c04b824e81030094016805507aa117c22081ef0f0a33cc04086910d2618bc39588050cbe0f5c1d780b500de1b341524081896e11040ca834701c21a44317819106462014b3c8489024a0204a4780730aa2083202accf30882021c0dd8055086601bc0698191032a1224092859b0d221a4c23783230406201432f948b291e2fe20ddc42724ea03e607c83f50d2206d63179479031e520207cc19109125a0c348408799e611049df863b086210b40ca80610b361a44349846f100a18bc0c8867b0cbe0f1407c81ba804b00b4012808704aa0b5cb4882c2810f00b40da9191010d06d6012802d2d3211cc0da8187015a063c21983b71e723dbc7ef8ef11c1222fc91a81fc836b00b48c881c6804b095401240b7913202dc044c4a907ce0022012c02d004a021eae18192804b1a4c0f9818f009a00b4325865f004a02cc05880ad0b9a1a44317867b0932021c1a5859b011249949d7952081130d2c2a382d7048a148c682880d07120ac42a587cb1ed9021e325804d07ea51f430f849b088e20641b681b51e2a3b6a012c64b031e013416b863b0d2218bc33d930506be00940118087011254ac2c5887f1af107ce01681c7ab860642016c1c702fe00b40c6968e838f071c01681f30442186c12486608443071c25b918103e64f1411081f3005a089c9d18aa30ae9089e01681c7088207bc2a885170756514423d878b07e652040c5968e8443071c25b918103e63f640168227278a0882113c2431de242cc8088877224908860e381f31fb201fc07e84b7005a108c02780f7091208840b08227048602741504423a83e065a150c4230a2d07ce0e382a1005a07cc1ee84730bca14920f9c1c7005a07cc317960d05d2062ca40863f85260e0a0f9c1f3038e0a8625b918083e700b415081f301ba15d62af851683e70a840be802d08e610c40f942a1805a4ca429e92b683e70f84738913907ce44920e3c4b1005a15d41218235260a4e8c77890b320ea40440f982b924ea36547788d9308e63f7c0e385172d3251449db95c307e60a820e3c4c524ca051428a8f39038e03949cb94688c3f10cc2cf875e8bf31f9458c45e582fa0f822bac2550962149601693291fbe3824290907484c737747878eb704c638f21f0ce091de239c41318f38856f38ac74c8f011b9a098e1f087a8840f4ca4103403184c60adc82d402d806206340c480850a4a1104348862f28f21cac34280cd199a520405a85710b020e0c037855f005a4aaca6a4525806202140c686910c5e51e439593050169120e32583110bc900c6018814f230200c42cd818102fa120c220846f199a1a42241c2550061116e1ff942d090500c6a09859b0062110467981390b3a15d4503888e806300c407fc62f0d2100c6292859b0062281c2fc942d01fe116c34845f98a4a281c0c582e90d221a4c33d865f052601dc2fd86c88bcb200c0b041f5997a07d22cec48b032d166e32e86928a4b570c0cb40318a4a33cc09c803126fe1a4209cc6910d261934317867b0cba197c03b4031885a3f6429281970916166c2f285eb00621a1409c459b832e122c07b852508823f6467985750d221a1440f88048aeb193c99145258a4a5a622b4c64f0ad1149626293050d221a4c038930b0c5e197432f968306fe155c2ba85250ebd15d62dd864d0dd608c4a5d456985da20a4300455d800651a22acc55909b613544ed4559940a))) (q (q (ReplayFast.packedGroup 6 0x2d6216ec43705b9098e292846d16fe098c5b1862b16f616a433687d923ae599422d4525963a0bfc5848afd28961db2263c43b098e1e72290c1570e2e159cad345178546182c26344ef82ae1594a1944c78c9215aa25bc1572ad112ce21d95d6870f17bc1c3446d88da2c72253c1d10ded11b62368b1889330a44244c53b180111b658d846d1611121634883b888f716fcaa9446da5ee2bf202ac0b3011a0152230c17510a10b7630b82dc863b0c4c0ec41639da63eec0b18f5c804b0c7401287ae88bf0c449af445b96c62cf491d8b6e883702cc20d44538b524d0a223cb510d422a12219c2a3098e4d22213c3112199108e18c944f23e1106e2df824b2655106618c8562882b1eb47ed8eed047a05c4868436f91223dc2150c36f0541101e203887c86bf0d7c86a44079112373c0b88db8856334c40ca40fb882a171400482b101f601142dc43f7846a4eda1ebd0e720e20cbc85743b18c36198a1d7c58f23550dbe1b790830676413a1d3cfa71d320ae47be438ba09242e4197907c870f179c2fe85fb10b50df65ae84a516a90dc61b884a7093e2a021b8ca69094a29c21b7c339066e410a144c68921b1000eb158bb280030a2400086970d7e000c9b9436b8d86304a1b1c5f108cd0d7e7ef81711de10d4e06c93a2869f29d424f8a82869b0d34253849f13f10d364f584a513cd0d1e33891f0866718ac57e4331a61e26e2173d30f13790b7615182fd0ead0b3e53b844f18650aee253855a85573f5c7ed84e91f9d0a861c38f98853b13bc85442779fbe44c4275913884e71a3486a426f8c160a8c18c85e084c74e445bf42319dea382c0b78fe084573dc470581691de9089e76b8f6102d237d2104c31b22864c3a0e4c7c108b505ee0bd81c91f4d07be5278bb883af188c18c82a32bd2451a0e4c17b066618c20ddd0ed065e42d20d2c1d7050904e602f8397071635d208fc2c9143d0136026805307fd040e0cb82e90321034619d90ae816f0c5c16e408fa3b2195c3e391f3010f45043d9402d90660c643ec8102804b454c4294007804a001ca07802d029a15ec34987c8805b143c34894a31a26308c0d082aa800f02dc003811f01a200b408f8025281e001c068861b096e110432580b70cbe1a4431781bb26fe201454d823d02721f5cab9836b010e08dc1158eda805b506c30d84410cc2023c2b88577005a121c1fe412f84c63b1a08fc1a5004a047c003864b01a204bc31785850c36110440287d7062208dc6938a9c834b460c012411f800e192c068812f0c5e161430d8441100a59e4012940f096e02dc2cf82bb03de047c11e868529b20b5c173824b07123f742a581c8825f0094a07800701a202dc348941b2d2208f4097846112fa2b2a097d32910fe3f5489487b10a79034600380b7004a503c137823d26c23efc348822706e2034207dd0b1025e3cda068c97d2d224ca449b408186fe00ba003c007016e0094a07808104621a4c06880b3053e3e0410484c5039a5a44611913a81030094a078007016e08f407d80b3031a063c6778f81047e08240d281cd0d26020423095732d2201d44be893681030a84040968104e6277c6118f72834b009407d8007016609ba07dc025281e001c05b941f010d001e012940f053a12dc07d804d000e06340c4824b1db9001e012829d096e03ec44e820103c6013406888210456503c34980b7034a08f4003960d047e092c1a385c1251d001e068844d04ee063c05a8d27004e0dac70491251fbe441466b8075000d0696068804d047a190412583af016903ee05b829d0d260094a0782cf047a069425b838f06264604a0f82ed24a616749d9932901f5069611e940f096e0e3c1899181283e0bb42ce81a4859f0094a078693016e5a440c8848901762b7215dc23d25190a7615d8fbf0d1e0b3c012823d016e0a7493a936108d90b3e05b8025059e034493a834d04ee3efc11e83d52c321a3c198434d81a232341a980b4859f1a4c01280b7076e0aec11e829b053a49d47048e71190a183a15dc02504df3e04262420787ce0f8c71340b7804a4ef480683ab016e167c103937f05761a44b3f42078c96081c13782790b150aeeae38f80816f00949de82bb016e40341d582cf07ea0fdc0598f81069a1312167d191032d0aee012900d277a0eac15d82cf0d1d0d36a4085ed06090aee01293bd232202dc80683ab283e06441fb8d95060902de012900d277a051405b82c3090a192c24586010756122415d859f045a0c44a3e9191111a0652161c61b09890aee161820786220b3c19340b7a32200949de80b726fe1a3c027900d07ba0edc06f823f045a08f41a3947d0576081a1a5c60515150d1e4108d151ad2356a05bc025277a40341d5848905860b3c347823d030a122c1ee83b7031e02dc19382e706de081a167c64d24b619ec18242c384ee45a215dc48b22da118c6ca8a9a8557143c1c494a2854b15644ee42619cb609741308e3885433d0c74f8f0524d22a62139c4ed116a22c2131c16f1bd10916397837c847703aca344231a4a60ffa113d41b0e8108862699120841b08341a740c58c0a4712003c0c5000d08362f584b2840b07ec13942038c8e114a0fec66b2ae107ce0468160838f18bc3de41af81aa06ba0ddc3b1120506de27b900c836b177c8fc41318262584a0a1d255085d01ae19d806a821b13443f440ff8b4e) (ReplayFast.packedGroup 6 0x2f8c5eb8a61063213ba01dc0290076581417d8b0705cb2ba45898b330c4e146c51942cba5a656ca093c157074a138423e403b805216a4b0282fb059600ec0938afa80772f445ec8a5b02ae00ea165d60505f616a415384e323961f6c3ec87e10e12475c34f84b705960b860848a248597138c8e587d923ae12dc58742a78b5221d456d4287881a0ef2126c2ff06321db210ccbdd17d22fec533862704d107f6311826882cb18641654127874a13840ab846c82130c6431182a30c160b24ad486d481db189c28d403b8c461b52014c029158600a40768453024e19ac01d93d3021201ec57b4109a7a60aa40598109085213dc27e8218821302cc66f403b88a6049c076802900762c1417f958515ee07f43108b3116522c445968609094214ec153928a807700a4076812708a6561417f803b021213f4993410999be061c18990bc8077049c01480ed08a60424ac28b2d000a0bfc0b28429043202c449a83130076063402d42198b761f1404f82190526521c0b080f1262505960938029049a114a01dcfaf1bd620e40b2803b1ead093659680050a01086612682d6842f573423081fe83f7382486a81751de1049e0148126808324d49d1804083e7266c63d404180820ffa0e2c0ad2a2e01060208190824f2cd4588924105fe1db458240e986320b92062c19101e207ca014c45301da0b8408480e90b760314192872b0c422af41868029157e1204a0087e680532af4059864316562da45a08b750b1e1f9c21d83a30f8e53248f9820f2aae0a1ca85815303f60774a8f8199005206a409340c581d22b0455f899f0b5a0a44ad880c481d30c1c1ee810901d20c943958621038a2c0cb2993370f9e1e4c57f8481160107163958621064a0c1c0e28217266e1f3c3e3879323e612cc58684811615085e3028acd159e1264b3541c5860e2cac3f387c723e62b442598b0e81d30c1c0e28219042e269c302966b0f9e1bfc18b85ad108e03a210cc2191655071618381c5266e1f1c8f984b3161a212c42781b1135107164d08213062e071456442e1875e2cbc1d78ac5075e03b42298b070b1e0b841548b1315aa055c21d967126190b864da886105c10ebe1d78abf060e111c58640f781ee0582264c31b133d0ebe1d78ab70a4a16a43868ab8875f0c1c264862b06320eba264c307088e2bea253c6230c562da208dc62b09be10ec08d42e785ce4c3c4dd42e78c561c3417344998f9e1e4c240c5a70a7614c429781d106e61c2a170c30704260c5c0e28c67117206c20e2c3070876055c0e282e086670ddc286843b239e1fe4199876b0142083c3c984a7051511f617f846da6fa596c211444782ae158418c81c50f86467416f44138546132209ec713016d03b6076813d1585103e1bb95db0f1e1e548eb87450eba133c1f6848102a6028408c819887bf1e3c8eb9614827b04f4596437585fe56aa09ecb0515ce04f459495db0f1e475c2a08b10827b236463480a3190d03b60768ab71602163c1838b0328e61f3c3c98ad90b562bfc29880490279086618388a9114a06c44fc421798621a644fb413d908e04f2101c88b17b2276424c8bd481d30a4407481b081db03b41018b7316562d34b0a830d0ac5080e2c7830d156620bc55c40ed81da2cac5718b0d060e111a076c30704061814b3587cf0f8e1e4c8f980ed2bb6085a076c3070c0a59ac3e3916723e61f343b887cf0eea163c56d815705be03b410b4203860e080c2364217961658545704203a3e6079e587961515c9074e44589d7179612645e6413d8a1a190c2c786050a761894b358c010f9e1f343c987750ee214c429785c72b6618e40f3837508260f7c09e86a50ade1bf4109821703a5028e1bb85b10c5a143421d84dd074a15043b587690e861e4c3ad83ed07d61b6c3dd847d0902170c207853f29ea1f8c10186bf0432028a2b2d6150ac7477c3e8934a8abf13fc0d5842e8a97458cad7444789ba181422343af875e46e22a0c4dd096d14963ec869b27c1146e21d815709ba145c25b402586060092159c7710c1616342a182b30fdd1326083851a88db1f1c3f3445b8b1e1f9c41787c715d24504ad1445380062442171d24d0be64a7a001cb1902922bbc001961715fa2aec58b8b19162a151429d850d0c922c2421d8453144d079629d86250a1a192430582c9054658a4229952d0f6e10f421f870f0e0e0b8c15e8219042e0792229c60b27e1111ea7d844685bf0b7cace444782ae5404264400380062c5a12ec43b09ba111c8e7400396362c64001825d064654142c7860508a6116c3cc400b886a002c15f425d9636000c12e8325152e2c5ca82846d1631132632a87c723e6055c26584c90ada177c2ea446d8b1e181432a845b8f9e1e4c236425d952e2aec58b8b190c0a163c32a87cf0f8e1dd48f9916708b62c242ef81571356567458a825d0d8111b657e846d15b9097612e826a88db576c58a445b9612055c22d85d513e215b4232445b842617540ab8b0888a729e4542940914bd06c618b81b08007000c4884447a3be557a001c00316390cce1d291a52c29000e57e8003162d098e1d588d0800717e400196650b522b2cb158b0880072bf44b98b170666098c327845310560ccc4b985a900060f6c436866d0fb21a6c2238b1a8007000c584445388a62c2426f86a11635000e26f86a10005098e13185252d2a)) (q (ReplayFast.packedGroup 6 0x66c28341e5861e116a047c08f02f305e4588419f86ee1d0c3c983ed0f2e1bda0bccb1315f62b6c51281e5239504161648b0e811f0c34047811b15b1030e16484cd0bae177cb149147057a0afc1ce81f1020a1aa40cf817901860d120f2d6730fb107363f38bae821301ec5d140a3827e460403694e8806724d49d1806d056100a62298029014600ec3438033156e0b4455f8005156a2b042508725215900ee051803b0052114c0848ab6824f0c24b1641098b42049c8cf81e502122e3452285d916bd04260e6810883cb28ec5ab85d916e9049e55c8127158a0736ae3839f25c216a455f4127821221bc5c68b8b138a01ec31385ad05222d7cb028a450c160b240938b430b224f4429a8543170a3b6c0e68243046e20dc14193792081049eaa491fb06aa4fbc5c241098876129c26f81e5024e2704084930e824f10ec26f81e5094e16a4173810989be10ec3ec91d7242a1f6c3a98109024e55241aa8763119e29020f2c4a72c0a0bec0f28b2b138228fc98782c90fb61f64104877123ae066c8a39215093a1ac459f41e5ac0a0bec25385a905ce1f743ed87d90d761dc48eb921503ca55248fd8355157a07f49ed853b2c5228f20fec9c30b6e2e0a0f2c5a9168228d44db83b305920a443c14127968228d44db84a10766551c9b2914682132d6c4dc8b5d066228dc18d82910fc20c24164926281ef562c07b951e8147114c01d8029014616ec343867f27a6178c310810919ee00cc57d81e515d5042634385bb0cfe178c67b862127a600cc33282fb0212049c0f2c1e504d2262cad08a1c83cb2b44ad089b0824f10ec0ab8af5024e12cc28b8a20824f29245cf8cc3139104260848aec814707f458381fd08a600a401d821903ca113417f80a30b42049c10b84252aea4acc02684ff0802529a093c157024e564a10bca57042e2f1a10cc45303fa01ec0f2c1fd08a600ec01480a31666189c17f843b02ae0864154954906aa07945558a75133a47ec2d6829127de2a820f2c649054607946148a1723f651dc3888c7c83cb330c41281e51429086651982178c4e0bfc21d81570a2e12cc56a41fd805207f4051821916020c6417f821684330934051421782ae50bc3ec91d70e1e0b7a0fec0290146055c59585a910ea2a0436a8629188d028e0518b0c81d30a4c22540a381d2028c1678c36814703a421b80a2836b10a4a23850082ef2fb49d1821682ab511c96640e982aa2ff40aa8c3714ee30cc151862301d105560aa8aec82cb30ac53a8cc313d90566994941300e9055605185d70bbe2c3c58980e9ac0a0bec2d4831927ee1c1438d82e081472c3c3138b13144a0c0c137403b8052114c01d80a3157e2af400280e902aa05645598ab70c5a0ddc26e88d309422b020accb55168a2d741ef95da82ab2af45a48b6116ea4b545ab40e98d0e506c07440eda3be1f7c77040a380762afc051803b005203b45a98b8d16da2d7c21b8b7909ba473c3b487530ee21d8c1aa84a10c4e45349fe853525522e12076c03b014603b40aa8b4716aa2da4270854b2289055621d84df094e16a438687d923ae473c2d4870d0fb2475c3ed87710eb61d4c21d84df168a2d3c30484a12a824b648a6879d0ec64c842388391069214ec0aa81b481db00ec01480a301da2d845a4859f23961f6c3a9877116ae2dd4250851902ca2dc2076c0290076028c5a48ab70b52472c3ee86bb15620e845ab8b752b2e0a1c5b840a38076028c5a68b8b16ce16d431584e30cda1f648eb966f16e5028e014803b15662ae405180ed171a0e945b6862709ba10ec0ac8a4481db16ac01d84e1094e19b43ed877101da2da40bb9629147105de29a854325322d920acc64725ce1cb43b882b32c524fa45c240ed874a16ac97040a3874a16ac0518b8d16862db420696150ed61dd41de87f31709028e1d285ab09c2129c33687dd25c21dd41d285ab16722da420687f3077a2d9201dc02908a600ec34393d30066028c0768af3161a055c0bb876f0faa0bfcad289ae81db2b8c051c68727a603b4051815902ee1dbc3ea876b0f26055c10c854504d207f4aed8a22843359344d841fd935a28ac18195a482b32c3c58592d515f5028e576884315d6028c57841098c9228945878b0b054e2bea076c68727a6268c50f8cc315c903a62af8502807700ec074936d01da2f746058c4f186e2a0cb00826902ee041c3b487530e12115431a859481db03b410c82ff0212055c0bb81278ed21dbc38486e10faa10cc5194109951e31ac151815881d303a40fe8109059e055c0bb84e123be1f7c0938ee11501049e3b787d50dc21da43848303086504262da830681d318ac0748109086e289420c82e48213296453585b5024d03a60848303054603a430b83af082618ac18c82dd2b9d104e2278be4875f18ac0ab84c681d30a8c0748c1085cb093452e410982122c1c17f82e482b30b2436e8158854f143420940ed94ea30ac60a8bcf060603b2084c5a9054e04241838127059d0c1e0938bfc821316a40848875060e113c5124307860e2a2a084c4e30c5616a4084854123be1f7c1d741098b52304c53582ff06320a8c9fb87050e360422153c2a703fb2f2452d8bd903fa2f421d7c3190ce90b7616e87d8860f0c0c18c865a807700ec5978b2b0c460bfc18385b5063246dc3ed87d90fc21c248eb869f02122a242a08a7e860f) (ReplayFast.packedGroup 6 0x5e402580c30e360c248a0889b236d05e608f84e1020905de1888181219a17ac94f415586225814035402188a6006c01480210622484499c88c9290606040aa817682cf0b445918b1301860c2452b8a750a3a2a82061cde12a123e7a060c193027e0b5a010c31100420c7c8d8855501824afa010c1670622581410f85a102f206d40cf953b018600840e683150066117a0e6c671039a58ac4ea89cf2662274a0e6c9f513f2272c4f3926f13e5030e0cf8647043e0c44b02935905a2168403588a70ce20c6c98787d90fc21a7c06181cd09be10ecb1582a103de035c285938327464cec3d541cd96020c6c5819331059229ea0dad6050b42094c1288201053e06ac0da4179843e0c44b02935905a2041458988a70ce205e48db87e10d3e030c4d4416786225524a37955522a217acb43818d253d030e188821f0b42030c49a819f039a0a3406b833d06864e8c0b381711d01073618891d322f201a20cfd38f2aa901ae03d8af880d301a403581c302e240ea061c251051a012e1a1955106790126ae394191029006e01e801b00520c8c92685f3253a054c02492c51622030c92686210be6178c19188cb25fa2cb4594819f0a76169c4d991b10aaa0a3453281d100962eeca96861514a9067e6268b2b178a286421d85a723621554aab8a6503a21dac0f994fe81870c8c588924d0be64a740a992c5249a18844658b2916622cb42d9853b05222b4c025c5910b924f443d085d123ae555a024c453007a006c014924d0be60c8c94e81530646524c335807b061a49342f786210be6178c2dd83dd0c9e232c97e80490096030c0cf934b0f9e1f1c3c991f3039a10ec2329557073e0c148d691b1139e35644c741cd934e46c42408a6514fe3564620419f861a193c59587e70f9e1f1c3c991f3033e10ec2329557073e275418291b0833f2cac4fc91b10aaa29940e891d11885030e186864f033e18149a587cd0f8e1f443e987090ee247cc36f869f01860e7c1d18305236227420cfcaa5177e067c623404b861a04140e687cf0f9a1e4c3b88b0b03aa2cac50191b10aaa29940e891d118b5012618681e500922b34568934b0f9e1dd4adb8ace80930c342cb83a3266e1f3c3e687c70fa21f4c39e87930e121dc48f986df0d3e0f0caab84cb08ca17442ed843d087e13943b980c30b66211410a82110d2a012c0248532818711940618c4683cb0c3408281cd0f9a1dc45858b0f03ab1814ad98b0c833f10ec0cf408f8a1a16cc422403d807a023c3458b0505a24b1485a84df1621023e59a803d807a114c00d8029011e046c51184530052006c0478611263a452c3e6877116022c0c16495b315fd04160828a24811f289457d8b0d0c561844186858f0b521e64a9287cf0eea05e48d8828d0b96102404791fc807b2cbc229802900361a2c0f282d1164600f40ea8a32807b0c348438c790c9e46c42aa85bf01820c14a8e839f02a600f20eacb070b1e1f3c3ba8b33136a0a440f88c70833f59c496f4179863626a2047c5a90b1e0aa405981cd0f9e1dd42e5840919b100f658987e70f8e47cc2328b06804301ec4f6401b803600840148323011e00f45828b2d087647fc0a982250b7a2ca42d38ae7074a13740cf876b099d023e00d808f16222c1416892c52cc242d2047c01b0042114c014803d160a2cc4596862708760c8c335888b00f62b9c1d284dd081e0e943238a13154e309414892e70e5a1dc4159962918ee14d494c8bc10ece4a8c90a403d98d231845f38c35151a3194313853b2bb64b4cb14401b8052114c010801b23fe054c8fa82fb27a61cac31085e3044a0c8c01e808f1602163c3f387cf0f9a1f1c3e887d30f261dd4384877123e61b7c34f8b030c0a2b641d285ab2afe132c061853b03a9030e53e88551142030a047d1ff02a647d417d882b0b7a193c12e843b0b1e1f9c0fe882f0f9a1f1c302811f0ee247cc42495b308ca58cc5c9403d95f60bec335803d15122f8c62e8b2b0592356403d837718b230449b78a650a6a09d4693403d84122b6a00dc453005200840bc8323011e215c47292f905f6054c31082191602163c58186052b82080c3e787cd074a1dd43b8803d042e006a10cc21904bb2cac2b28ae284330b442c781fd105e047c85941fd8b1e20bc572408f88a600a401081790cd6023c58081fd0c0a57043e787cd0eea1dc4101807b0036189410bc53b285658a44c9401b8c0a29f44fa8c03003654543fe884c84070c3410141fd93f22a045ec8c470c22006c03d87fd0a6a14dc6038bab2532310a047c08f1656181457194fb2c29023e2c7808f0c0a194ca0487cd0ee2047cad98ae0811f163c0478ae482f32bec0bc81fd10ae0bec5868209961e1814b3587cf0f26576c58541fd8cd60c340fe820915123174595807b059235641bb8c1118b24fa49b742098b1e08243e786550f320d2a104c7930eea0824aed89ff150e01ec00d9515181e14d494c8c5684132a2c5018c5f00f6006c38a8c130a6a4a6462d41fd861a07343e787930eea2c340fe82092bb658d44ff4209ac6a280a0fecbb12bb62eb20bcca5d13b62f945f0886317c500860108b3500422c140bc80212c3e2b9a0f2d31d15562abc30295c0811f0c34417402182f2023c58381e514ce2aac186802083cb09740f28bf683e34eec3e9869f0f9a1dc4204830f0c4e0b248a38345093a)))) (q (q (q (ReplayFast.packedGroup 6 0x139c0d081ef185a079c16481050d96043457241ef834205e2034c1a105a201a401281e789ce3e9c9e194db017b42bc85484e9214101a6010811b034202f2000c2d109ce4f2c0348187030a07448279083219e394439b80011e51074616884d1020a41fc23b8f1680d30b440e884d1209e01a484141d185a2041483d81d120fd05be1688fb702ce3e7a05ec16f07ba139c0bc93c3017a0c94059916f035a4c2c66f40bd85a2139c9e581e7030e06140f790af1e6a41c48968e6d0e6e000616382c5094602f400041ef85a2134408290a908ee3c7a0f3c2d107ae1344082908b215207462528c0d140505e61688fdb02ce3e9a08dc01b0342046c0e884e7085a05e461a81cd04422f6a0bcd65f02f22f9c5fa80871731074600d84e7023610b40e881cd0d2644920e8c01b263a1f1c8f987cd0ee2046c8a481e68237006c27380212a0a0c9419183130236068427383091f6a4f2cab6904c8237008400d84e72a0a0c8c189831507ba0684184931d0fa61a7c1a0833f058e3ed40c08187030a3d6c72795271e4d00961648b02804300945198025160e008401e802502361344636931d0f9a1dc48a48c6a8237008401e81a1004a046c98e87d10d3a4bd4599411b804a008459a4025804200940e88a31023628920e8c025144500ee17f830d14850096010803d0342009401d84d909aa2e94273868f18a63f7ca6d828e8077008401e84e723d900960128021007a139c2d1803b09aa13644368c3504c618444f78c2f18a60c6c31b403b804200f40d083090b46009401d81d104c607bc98e87c722820d1c906831b13e907be4fd9621189507460e88b008077008401e81a10612168c012862b0076098c338866d0fb21a6c98e8b2d2c4226ca01dc021007a139c0d08309007613d40f7811b107e2c320f7c247165900ee3bc87770d36450498e9623165900961848021007a139c1898272804300940018021007501860308ce483cb12f47d941278636262a061c4e706e212f489640498c460b24151831927ee238a012c025146600945978025160e00940d0804916262b54043c4d1082e1faa024c0250342139c02484d103aa599457c4049804a2c4a016c311009100960168a230186139c01688650b520094043962b143a588c3ef869d22d6127c0d08a2113161ab4a864087ac461f743ba85a90342265418d962105220becaf88a4b2a1a07c2012d6230fbe1a742d484e7005a219401281a1144a2164b1592f514a6167c1318a62805b00b4580802d010e135457d4087804a00b44008127134e16a40d08afb158e021c2c8841715b246c4146820283a32bec0438ad8824f167c01680250342200457d8087134e098c56c402d805a030e26c862b03422c3421d92b50eee4bd4595402d8c56588c3ed87712c4a00b40d081d115a100b62cf96230fbe1a7426c88010342075401284e709ea1044b3285a915da4b841cf89a510561e6c56b4025804a2c1c01280c309ce29fc5b38c3118a60c2401640c3804a139c2d480c31472219453b82ff10661f6433940c3804a030c55b4087882213d43bc877723ae021a061c3090b5200941518afb09aa055c21140258342139c012812701862aac5228a5710ca2a3c17f8417106647ba061c025024e06840618025165e009409381e509a22c4a0f2c1a106122b5420b84f50ef220cc5894127804a5a7c0d084e70c96506c0938a4514ea0d3c43289fd151d049e63c81a104020792012d69f024e07bc26c8309034218ac2738025040a10ec95a877709ea082412c4025ad3e049c01281ee824f1364a0d81fd0c960534093421791d2520a061c89f17162d0c06184172425082655f84d90b5258840e892e10de226da102cb7303a22cea012c4d90612068431582a3049a0c6401293f70e361ddc1a0833f058e0b1427a84f3040a032c25188af11660a62102c1d11591080e67d84f48403068410083db040a099c6338203185108164f68a05040713440ea420183421fb40ea8c15185221645e7412789b20c240d0820104060f6c093962103aa26e2101c2032396588c5a642038fb61f643a991d70d5e2d5cb0a8b4484030c2412683190cb62bb20fec1a10c5607f451d8a370876127c95a889483fb0684126831903e34bfc53541ef834207bc1268a3f03a228d20f7ca8903a2292a0f2c89f16be0756357849f0ef5074626c88692c4507360e68b8f082e2f5a0e6c411175106d626b84112bc5067e21690c682f3139c0bc840b178505e6216912082df0c8c171416789a204120aac4530052006c19186872925049e26c862b02aa10ec95a81270ea21abc5ad415596e6219c50041278c560c0c15188670a422802061d14123e659ec5a140b9a0ee40dc85a8e73076a3cea019c0b129850086010803280d30cbc85f4065817220246f1404b9d863e9c0b78de480670c4410f85a12c0a4d64019917124224ce4464831f0302054c9da804b037e0b440b382390c1900ce1888033063e4afc2f590cc806755540bb815d0622087c0aa88a72c0a4d642d0814d006651bc5da85eb013a4a7c18a804b23a60a341028f81234e06f42608065119a14042d283cd236e1f8434f841505a20d440bc812721222882019d3b5009600cc20388390636030a025c1b305a20c540c6804b04720a841a8817900d2030eb2a84df09c22762025c8a705a20944203828d06a2) (ReplayFast.packedGroup 6 0x125406e85fb00ce021e082810d010e56f2033c65f11fe42bc84c806701aa0fdcaa940679d863c7c03390a881bb1a1c1849081020a043408380871d9d019e03390a0818700441918187030a00a400080bd8c5e1934220861b290233ac1c14033800e00ca014c2d100023efc317866b06260c2401288ff0052420403d810c80534f2c7938ecd209a393c8408ffb076a06cc8104025a3461a4a008c0010c5e0b4400880250d0e00a40be813f0182226484c80ab820a021e1648b1909a62b92019cb2b05924262014c0010c5e532c0a796170989009600882d1000218bc342857f0b0215c47df864d0cd64bb427384fd09f606ac014817d027e060cb3482f905ea00840f085eb0bfe463417d919911aa148caa5807b004a078c1c18027003a22646819099095237ec00480890726011405f82c7258a074c9144025853e144c00b802508ad00a631792ed09f6532a012c9c913d210344eb401185a2000431786850af63efc32680110d0e4f2ca1b855700521974100802502fa208c0609099020a0b245958ac102ae06e2012c62f2996009412a402980023efca1b93cb0c5e1a142c08571005205f40608250805318bca65814f098a0b0c012c62f0d0a15ec3268441092a223c0a7889680230b44000862f0cd64bb4008831309f6532c09f80210037006c84040218882217c234401baace0432001c2d11e863eb408281571435000600d8003004200040f780288037006c000c001000600840528a2c8007021c010800309ce00cc01282ff05f6000432680ab017a47d49e5832326be05349c78093843e16841b280930b1502f65208a39147628d41608a3e8157008401282ff000202ac1918a1a8157000c27380330002009417d950d06e24f0c61690e5065242a2012c025010f000c00081a102f2288a012c0250006139c9e18c2d034200040f38a23020a1344043912c804b008400184e7006602f49e180610cbe1974000864d01860e1c07980ab064a19e40c3867b27960804012846911320d8407483852d061af414895628157093405540c389ce4f0c6168371018642a40b38a22817b000c0d0800101ea02f400184e7000230b49e181a103ce288c08284d1219e021e2528a53010e2caa05ec033000606842738001017a543461693c30186046c0a08185035a036c06e411b83a2288a07ac16f144503a654484d114fd030606a80cd035a05040cc40bd89ce54341b881e480d3047c531402582360f442344001804201a401282d10002506c05e802924aa178c97c40bd89ce029406040018042009416880010036068405280bd0f722caa05ec0a509ce4f4c0c0817f286e524c0ef8b2b27960b2420f904704c21af2012c0bd000606841688fa7034205e401240bd817a00cc188802100d2000400184e7278602f401980f30cba06040bf814d09ce50dc616864d01d21c04149888f03ba19dc0ea81f1046603d485741f1870a5a0a0ead3cb045a0a2a07ac223002e1af2079c59f269e0604a1b844527ae11a4395868506ce4f2c2c083110e021164a6a40bd800205f400184e7185a4f0c03483090066543447f80bd03aa074401240bda1063af40e8810715d500ce90b8002800301a401082d1000202f427380a50066239c189941b018312f407940338042000405e8033048d02f647380288067008400082d100d2139c05293c30066030419180bc81e72cac99e92ea8183029447280bd96560c4c164941b267a42b2019c0a506121d3c595400185a201a418480210c9a000c27381a1000202f4349859f0cba030433c867b029a03cc09f820d24c203d495c81910556018ca3383f528fa00cc21540f3829a0b5c90c8733075608ca060c193018204fc121823d243221cc1978552817b3e7c0b7802480b3065406680c08007008400186870035000616880690042193427393c300b20c8c33c867b00020c4c0a6865d040207c406a8733035a0eac05e400180b206140c380210cf2139c9e182d100d20c24326800111fe539c0a38f63035a044410480d501e611741ea400180b206140108323064a139c9e182d100d20c2490b950d03fa0f740008025210107f61848233210641fc75e81d10d7a4cf40838b551986301a02cc4e727860b4403480210c9a093402c81f101aa06b40a080bd03320eac2dd88270e6507c644c909902ce009205ec4e70466519c05e40ab8c9a5adc9eb81fd28f21a140cc857f019a194202cc4e727860b4403483090042016405585bb0b7a08cc9e58203207502ae273824d05a20c241028141035a035406d80ab03e1081601086850bde01a416884e7049a19340cc8219075602cc102421989ce08cc10c405989ce0162126c13f028e283c0cc424783424d72119c2c916560094082885915c905a67638f5502d237a210cc8ff185a4f0c1848f4d1d7a41fc083836b26be055c1be41d583420b2401281d515e907c69e193cb040607c2104c5111a96336c6b083811aba009208dc46b290a046a102d3c306124f2c10181f104660ad2101c203267a0a441a64203a0fe0cbc85d4201828e4ae206ec0dd097e0e2c274907f209642ea0fec141226507c67588dd902d23d1208dc443043a5adcab0846880d3008408d8069000600a434381ef86464be434185e30ae219820e6c2c9215504361648af480d3043403481a109ce10b40e68fcf185a0094850410d80d2)) (q (ReplayFast.packedGroup 6 0x428084b526c2073c90c80ad03225554082938901f703cc2708b22815b04940c793ab07fe02b4079c11f15c901a603482d10975030e8e993b929ca491c19340bdaa920f4c1d686c880d303a40c6818b00fe035432580010a0212d49b084e70cba0ba407e81c90486120c05e848705a207b4061806f27460edc0798d1116ee01a47d240f385a2151c64c86c701e602b420283e51c5903ce1689543071a3a547d1802100d1030e38081dd018503a6168817a81ab002434540cdabda3c9a061ce2b1f123c047d383b51f2d03061c69542817b00d401b8e8881630f8c1f38e62815b081c6884059824a5652020c059008244741cb90f880b30e6402c40ab90322074080802e814f468c04c40a39daa05ac7af4093945e28a43d38a2a811300d401c81c31d25021e5718a4d15bd01de5ca8b9127c62e5a033c691004a2cbc03d816516bd01661c9839b220101061ca839d21f900ee004869080530534049402586321322010c10702190076184803a80370004220862f0c9a076409f8191092a033423181a3153500260008fbf0c5e11cc004801b07ba4dfc926801d00421a1c1688025013201640d08fa7020a00a40c5818d0e023c0415b8e2b03c201fc7c480a3076a4c648d38f968053076416b8f3f047a055ca9f8a3f05222632012c0210d0e000400d80090c5e1934220861b004a04fc24a814d15350096000864d0c5e4934220861b0b761114679846f111e035416b823528a255840e280408043000400d801d0c5e49347df866b0042030200ec0010c5e006c2dd937f001219340128687003a026401480670cba197c0a6807680cf18bc04c82d10612030c840402985a2076416b9219047a090ca9f833b074d00760128687000218bc00d924d26fe002432684410c3659e400e818b111e125467994392875007630d8001088218bc3268029027e520424a8191153615e405680b107f20fd400e943a80531104168844503b2486400382c916550096000862f00364934335831306121a4c05e80218002006c317924d06264dfc0048025027e062c0ec401b8036008401480090d0e01640d082d11f4e3f6c03484d3020901665368b188053008400d866b2ace2882010c0010c5e193422080210c3600a409f9481092a320454d40298042186c34380010882006c317864d00520c8c235846f00ce0352014c0210c360004317844100121a14014857b01550086000862f0042009200dc00900023efc317864d00361a1c044809900b2021c191867b0316029c32e865f029a4af2053d431176a01fc05193052d324c6414f93a3219a0a4c38093c106da029a043c059000218bc044809900361a1c004868501e615c42c0812501ea0b4404380e881eb19a45da85eb00af01fc02b4059800218bc044809900360b44343800900b1030e18480c281e73efc31794e9260a532a061c10d0592041c58c81a11d1d022600d8009000218bc32684410c36022409f849528262a6c0c880cd2875022600d861b0002110434380090c5e33cc402808905e202ae31796790c9a1a142b8888f0ad219a2044c2d100b3073c0559218805300043178058803700243358089027e030c0c5801b00520b44ab3810d01d3012c11e817a805300040448021827e1a4c25a80208037000431780890186062c3428581027e1a4c335802905e6037416883090035037625a91f680530224061813f0002049400480288187022409f800901860c8c18e40c3801200043178195019a0b5a044c693000218bc335802501120c8c1898309017b01ec168810d2101028e317961d0929026608b811526c20482044c2d1001200047df862f0326028c0cb8edd019a00ce1419279065e012a014c31302c201fc5da4011800218bc008813f03b20b5c18980cd06460652008c0010c5e064c0c88323019a0c4c02d400980023efc317864d00224dfc2dd924d062a06040c3818505a200a4019868727960184a1b8089017a23fc12a8493092a17a42ff85fb0892077c2ab80990cd2289400494db07de530c2c5821d1039002617d85bb07ba3d8c20184c304860f24ab1800901860a4412d8a6f147e567c52840c3933203ec4c740bd8112110424a913f00cf001c516403380520004008937f030a18bc9268fbf018500a6000801126fe06041688185030e18bc92685bb1f7e19340148687279650dc01988ff04aa12542f485fb03be02243348067021a041c75b8e111cf60ed475640898b3e536ca7740338d0e0b44317864d0882186c24a9191278a50b4a778201006619a2008c001011206140088687017a18bc12a94ca817b00440008089030a0c8c05e40d58c365434a188a9c802302240c28323002200047df862f018719ac01280c181d20352044c2d10022000431780c30d0e50dc06e88ff04aa532c0be81831046030404440dd8186000434394371f7e077c9e5862f0d0a15ec2b880110c9a110430d820101ba060c89f8445000e005c4cc40dd8c9a18bc342857b0c3608042208ccd08dd030e000862f0d0a160416880111f7e19ac06188ff0d2613f427d80d501ba05f40c180e905f20bd48d98017047a022644c9099011201a2074c03b2ace29cc51b8835106206c453740dd800218bca6540d5aace2642061c62f004a04fc34984fb00410046000862f0c9a00441918181030e061433d82d100521a1c06188ff04aa) (ReplayFast.packedGroup 6 0x23fc02d8691088213ec01d807f0925016e0048691071e000400c801711fe11040a3813f001213ec0d5803b0926119c1c3868b101e466432f805b030e585c193827d2b8e086c14d95d9236a0fc202dc019002e23fc27d8009027e00043458493088200ec2339199269e066405984fd09ce1134b0b805b05a2009420e8b23162627140ab8f5080b7439c8708f611e5e43941cc8ba680af00bc40c963a809b013404083fe808b124c029881a802f002400b8690807f06040be802b092900ee2f185e90929005e00b801900121a2ca1880012d2e13ec27e82d10076123c249817d03060ffc01f90811d8605ac7a8403b802e0064004868b28620004b4b84fb0aa20b44a18803b008242048588b9d268100ee16880010e72424419490cd0bc617a424a817d030a22dc05140359026531a019c32f2a66049a00bc01909f6000400b849300a600d441b80090d165a5c01981a900760c4402281870166019c113404589260dfc029819901520c9c05585bf0436092c0d2403b8002006401a84fb002e124c0298033071e00ec49a83fb07f2026a01dc01900121a2c32f838f035613f40cc942d06220c9c166847a806b0004273801909fa13ec01980090d165a5c00b8035000211cc273849305a23c7c8508f51215203ac1cc8cad2332424201ac009000211cc0828b2301e6020c02091211dda44b479a914501ca0e64076811c802f000400c80090d165a5c01981a9009e061401d8017008a089a00bc04f003213f40c1803b106e078c1ee82d1006613ec00b8034808b0c4420d8066806b42847a88ec32152392401a81370732011405f94ae802f000400c838f09fa060c01d942d00121a2c32e83ff091a0614092804f2d2e00cc0d48017020901060868a20802f0024168868b048608f4188841b284e019c00b8f61117a055c4c6403b85a200cc004803b1132020c84c403b80120064000868b2d2e061401d8183024a197c32e838f09fa090c11e814d0622019c1409523284e12342a882d1007e428485890af0162021a01fc0f30106444a01dc2d121ce020c84540338032002434584fb000205f4249803306fe13f40bf94ef007655d4a68836913c2014c1b9818102a60bec0d4819b02ee106c380806703c200fc146806b06821c8438f871d157a1e4c3879349012500fe1688056806700640be800109f6124c8cc801900121a2c0bb865f0cba05f400095e1007613ec249805302fe06040d484fd00820a3411b852b00660f5401f90e11cb2439c08483e700ed010600c800909fa0b440be800109f6124c0bf818109ce11cc46a804103ea0b44032810500b62c8a032d0911e3e019485480470261016e07984e107ad00ee000801909f605f4249800909fa06a40d5818102fe00ec1bf93a30a3e08f4ac6824301fa1a2c168865d2d2e4a7ca5d80671126015e82b8e5921163cbc1da90248077124c07e868b253e18fa00cc03b00ae006400084f700d2016c0ec813f014e517c0c98191092617b449a927f095e09fc77c4069803213dc0008057001201a409f80a728be064c0c884930bda034c1fa868b2c2249fc257842f0cbe0f6413f873280d3006427b805700120b5c0e780d901aa01a449a842505a24864041c0fb020901a60e782d7032a0b4490c81051646138407986b1013e020caaa95ba80af002434880190012000427b806900ae04fc5f6918109261104b2b807f8d16119ca18946f2bf1015e034801909ee00045da80570002006427b8069176a0d4c21294cf078e00248df807f063e170203fc01900d22ed410f815d06a60f3c00480f50d1501a600c84f7000200241c78069027e2fb48c080f128be124c220965724421a2c23396110706197c08183f32b3101a600c84f700020024034941f03160ba4249807f07de56ea03fc001003213dc03482e9031618fc2494069803213dc000800900d20c4cb4b82d100ae49e43d6804b00ce041459184e101e603dc04695c680af0a4c1a99595084a015a034c00905da4a7c3454057824a4a4a015c5ff0892015a00cc03b0012000428084b526c212e400c8bb505ae50ec015868b071e197c1888069064e09e4125801f2b3101a60048bb50d160c44a9b92790067092c033402b8002140400c84b526c21eb425c80d500560b4416b8bb505d2063407088710cbe00240258105064e2c8c10d84e1049e03cc0fc95d88057000428084b500320b449b080328033000428084b526c2002400c802b047a0762015c5010972035c65084b5047a4e8c117824104721a2c86694310bc617a42f59689037a00ac07a88130316531c2479640805712d4015812506da02f200cc0010a0212d49b0801900d20b4490c406980d2000428084b526c2006419d953e80330b440bd818d031601a406a800100120064a1890cd2c82030c0008501096a123c9b080cd0d8e151c2399197231607a4351808900fd027602386e30dce1b442ae86a680ff011c07381c30736363200cc17b031a1b1c0008501096a4d840c5854700fe01a406a864b0972139c00484730cba197c17480fd2b2a0a4c38083270392007c07182430906095c243849700324e8c1b4952f00de581c75281dd03ea0f242948697248a1b44a34835929e2387419d8e1a8033027403981e3076e1b1c42080ad0032034483840ad81e64284060909a803302c400c406981aa0024074806905a2))) (q (q (ReplayFast.packedGroup 6 0x954001802100c250dcb06805728fe048c00d401980120004001960d0022005ca9480232422007414987010032009c02a95c6803343b400c908e804f009401a80308047002405f801906dd00869a7824c802f004400480032422085a001c0090022000c0c09339029a16843258001002e06a48cf81ab022e008492d832704fa16fcaa988c0804300442d08009002e467c00181a9022e06ac0008181030a00843e4857f25ae1984b20803b091e0e0c8c883d3004e027c46040218012019200bc0090022000c0c285a10002005c12a801b8076198200bc003001200440c09339042d000e00885a10012000c46483112672006cb23860c800700442d080090046467c18a814d0c960004010925b25664e2419380170b7e086c00180bf006a01fc38095d901f2554a001c0110b4200248cf95c7073e000492d810516460104001843902a613343b791df0faa1f7c8f38abd269228aa010c0092166002400885a10046467c000802b1f7e18bc04c80f30006062c1498701031a078404083832c8202ec06f814280070024055837905b60cec010800280570024011803f00221684004919f000242d47f092b7066e02a486c823d0461008e00885a10012008c1888666804700440a6864b00120004011925b27120c9cae383db043616fc004800124b600cc0158019017e00d403f8701050a03e49d1402b827e0312011c009004600cc0158fad034217e2015c02b020900ce85a8fe103422172015c85d09a603ca011c009042e004200ec5f903423f8402d8fac8037026c1d88bec80230004004801d263600ac00d813f024a013c008802302fa060c0c2929d2cd217cc019823d05d600dc0b48083045500de93b804d09f22072019c01d0036008c0c2817d26bd008e0088023047a002400d813f26510076004801b003a05f4189813f0125007600080090036049409f8313003a058caca81fe805700ac008823d00020024189931b0036048c8ca813f006a0064118402b8002004400d8123232a008e00d813f0045006e0088009000211cc00d803300560c4c11e931b006d00ae019801b00220004051802b2796503c18f826d28324afc0af80448067004400d80db001200040a381ad00664d3c03380a280370044004801b00d208f499440698036008e004835e8037004400480010036577c054401b8022006c11e823f071e0024000815900ea00eca0f80768037000400880090036496c01190b300ce2174a098276803700240328001010e18bc04c84952826006a033c21f04da0bdc7c082af0221019603290b28057002401581fa80af0024115801902d100d6034807f047a421a011c313003a09ca008c0570012008c008813f02fa2302008c023006a0c4c00080092636015c0088473006600de859806507ba23040bf83e080670c4c98d81a911fe021c053808b096a178c18f84ff0926119c035927f011210948d695f8804700d4189800100124c6c02b8011004604fc0be8185253a03748598b23008201948d8803321d5008e01a824904860c4c000821f00124c6c1c7801100ae06ac0d48023015a019c8c890b300120004239895320223bc479c9075224a00dc15c8135008e1ea406586d90dae1bd49029363073640d4449913a80cf0004273800908e613fc0338493011a463c9038065215a3b1c7929091212a03941ca8cac80cb020c89c403f810642ca01ac057001200d409f817d012500d602b80110012028c0158035269e07ea01ac0010012024c47f84b5043e0192015c00103520024011821f007e4644049818102fe057c0ae938f28320bcc015804d0be659e401a849a807f087c032818110f600fa051c009003a4352046c3cd2941008e47f8087014e044425a85e3004613fca588466808b17cc02240658926014c032407f825e3eb202bc0b100ae507c004803080af0004004801101620c4c0ce80572826140a02bc13f014e17cca8e805680d33eb40b88ec680af04fc051808d0321004600480010022015c7df925b2c1a4c6c0c281870626030202bc0092166015c1898011286e002400c9077037606140c3831f03be02e202bc011286e018400480010186007403f817d03024d3c0bf815f02ba506497e81dd0be60a0402b806880ff030c00e821f0002193c0089437001202f4136911f26be0bdc22081db030a061c2f585f30bfa125405c8201278a006403f40c380120a2400c9086818300747968e55210e414c86c83b501e6408c1f4882d218500460088009018202c2008c0090002030c92d8010818700240618b2310ba041426a92b68187002485940c1a83e00c205fd27b1f5902f600488ff012502c6004860c81532fb405440ada946322454940ab801200040ce80a9827e4574051409b813607fa051c13f022e005c9b093f3095e124a04dc1731ba605d474f40939de23dbc0b590d4811b12d424984af0a0d02261f985c0810f17a42fb85f10bf611049304069825601a4130905b2036099472040819e7240d48599075076a39c2032d3df00c900960128b2280ff01fc0b681751d0101fe6d6816b1b8501dea9b813f17da03c4a0981972cc62044249816105de09ec035c44108ce46642494069854a1564504406780764c4201ad1990069019624a803b0bfe08a202dcb2309b603ca00cc1051646135442e4017827e2fb40c840098012000400c8017027e) (ReplayFast.packedGroup 6 0x4f5c988846909221874afc40338522237a00bc0171f7e00d40028007007e00ca01ac017006a001c01f8b16806b005c0598fbf0c9a2cac5808b0d006a009c5674035894a13443c6876923e61d6c3bb92312701005e0008917000e011c34380010b76005c3aa8034808f16ec34183230002005a020c001122d00d6002803385a20004229890f11de243448c84d1094a073200bc8df120a246466188ee800f005c00393d31f7e1a4c2738155122d001e00b8b2d000e005c55f801700660c5c1098b0d1656181435a8916806726bc00bc0170b7600d402080470065005e020858f006a19249e98325002e1a4a023c291008d005e9bf84e702aa51e431085bb1232005c48a40478602163c32485ad04260c5c02986550b9e174c02380b701421c4c3ba856f18e20e7c8e34053842616b432487cf0f8e1bfc3ba9167299a31c431980a1081255e2020c04100aa029402940558d260104273805382aa246a020c0350b763efca0381c700aa010415182fd15ee4b1459484411076278c50c83730c160072020c5bb00a6501c0e3805526fe010457b844113c60dccafc84670c062ab4962801d154d015625a8af680a72ca401a8fbf1366084c2dd87c916221a4c0e38af7123647ec1ba8ad30e2616440474051882e0e8c46d40418b76322c0c386b0806b001c00fc0011209005e24087910f4602cc00b826b041e591200bc50d0b4e14ec240878f0f220b4c3d1839f2341001e00b80070069005e19195050b761d5406440078b761d54028800708a6000492685f10bc616ec19194930eaa19ac27d801f00a5001e00b85bb06460b4492685f30c9a54dc94e815d02f645d497e8007046e130a00bc05100020c8ca49924d0be217cc2f185bb0eaa19ac8fa91b12a3a0bec1468453002e1f4c34f8055033613ec00f956700820d1202ac0012b16346409f846b00a7559c48540518646014200fd49309fa119c00f915102fe0ffa01ac91b064616ec3aa803500a3139ca82404f8002240201dc49300764664972400b8c46002a026c5e306c501260248e4b21460f9484e4049809239141f18e4680930f9c66a403180623c72023c317115a02da022c301042617742e785d302b604f2021c5a7091100fe34393d28017003c24e82a305fa4b24384860b0592002c2f0403d8a7631fa01cc001006f1a1c48e403582aa00f2019c00111bd00961e583c5004900c623c84772139001e00383048057001c8994027800e0f6a012c0070b15008e00386008043188c48c4017a66e005a00fc5bb190645442c493f8803b0b2c312801b8b4e56d200cc3191209005e3f38938802b479c48a401185fa0122007c2fd03ad00262c888c4800f001c4bb8d92800f017c1aa85730a2251046c880070012481c1c18024800f001c27d8d9280130024653800f0bea0e1c47f8006801f361c2fa8387000e017c667845100560eecb5c8d78801317d41c38007035e008a003cd0d000e00242fa801100360e1cb2784732d7e014c09c804f001e0144021805f0072338c69a8d711b2204b40f583490a5a091434b4011800e018c0048cf3098a0042003c0170012017c01c83551a1a02bc00c844d19e6052c1058d91072e001c1db825f05b25acc06c943908e601cc67a81e3002a338c023812d255a08ea00ac47300be34ac00a8d8f1ae201f439883e9196d001e00b801919e6052c00e8021000e007a010c1b71b25007e4c0943d2889001e06c800700e500761058009003e51c46c840199a1a02bc00b8009097a4c1498c847300e6017c9c68d91072e00e4094814b02a205146678d5519c603940fb8886802f00242fa83870a1e1c6400e8d0d1b0e13ac6c74011a69a5afc0298051009e364469a8d7119ba0062004c00901de004427b85f5070e17bc2fd802700450046004805f06aa097c28785e70aa215cc3348d791b1e364400883bb194e24d465b942d07ce005c1218d36802f143c5f78bf30a762fc2004c021001213dc6c940118a1e04cc5db8d1b1779002602f835504be008427385111a1a35e405796c11b22141400483851a560e0c23984b519c60f74a16812d0062069c49a801709620042018c12d00be0e4c057850f0dd2027439a8095084100266c785830af635c41fe8d7907c6364402f835504be1274273850f03e600240998031173a0d5c5f9940517dd00c625a80050d15002602f83490a1e2cac004853917e100ae2878b9a804f0094ae496ac804b363c28785511b22361c2f785fb092235c423a8aa88043364c28785511b2217d41c380212c6e1a2a011c50f0aa217d41c3805f1b0e364466784510043143c5ce850f1835007e6c78d7909da343200ecb190292305a00dc01f00c6044a00cc52d1145005e686809719e90046a268d0c80130e341bd87230841001e037807128c5000e003800480030b44008800900021684001960d2422005c00c81a900361984b44841b21660094875401b80120004001960d00c900660008009002216848cf8003242258340a6864b2a52067400c801b024a5654acc8df90b7e009a00dc0170022002400c92b3000616848cf952900024844b0681972b1624d40138df8803300240088003242216848cf9529033a0a4c000960d003201640cb893524aa0e0cb2040198462020c03f40178012004400085a1002e006412a801d02fa006a00ec001001200442d080170032)) (q (ReplayFast.packedGroup 6 0x1c49a7801500da10c485040118002004200ac29d1f4d00460058910801f003c2a1803a8013004400483a88017002c00092d70aa2005400982d121610076000890e8017002c01c4011801224ea005c0250022245c168801b0592002c03040118022002ca1885a106320084a8c8543266200ec10d898a8023002c00f90cd0bd61684a18821f253e0c5499880208017197400080110632006c227800b1215004632e8427003d001e345869300821a1c00880250002243c003891b1212163c02288df1f7e243400e8914804b000448c4011803e0044009c00100c900460128029005a05f40bf800109f613f4168802b0d0e001c008846925d2004a016c02500520c8c27d8001253a47dc0154029804a06a43438007064600a48ff813f28c2019a014d34f0049004e009804900022502012c323004a00a409f819680530c8c01282d1005a095c11285bd235e0c848fa80290bc608f4532804b002a379c3768e4c805b1a1c000801b1236237c48c830b008224541488042805719ac2934025864600b4326866b0002064c012941d253a17ac2f985ff005605142358526804b0094000802d064618bc3aa858105f217fc0188501095e1242018c66b006100b619180250cd60214016937f29be1404000803180f6011a016c687004a021400394df005a1402012d1ff031208942de91f505f60c84a8782d10d0e58dc01885010812017406980250026300c6028c09180e29a42d3803c8027004c78e8f2108ea3c62012c64d009a0094003842e8063543c016c005008100a68c192a50aad009e26b802c80430004489401b800223ba00ac38912f22caa009c1190061004631791a2801b0004488400992120024006891b123a476c00988f6801b00844848009122a003446f891b2c6a1e8434d93bb01fe013a006c909001224542c885bd0e563efc1928621121a0ddc008800d130d00462c8853b00361d64acd400d8b56190c00e896909ba0cca004c90900420edc008800d002a009c2168911001226fc48580112c0900260138911006a00a4160800928622552004c91109a6164401b87fb0ffe25746bd8fbf11be014400440378c3624442d580570efa244426984f5033616641db890d00b609c47df833926d2514c14f9068806b24443b28029a8622592013c68722e2244c34380770cc90056006801112120e8401080150d0e45c4a41897b12ae184c02c8982802b00340088909074216ac01083b7085a244400a897b0c3216641de876b0efa25a4269803f0f1a13c427a843512c212740cd862f092a09c409182d4802b145401387750029009e488876b0a2a142c40588070b2200543cf80271f7e237c4b495b909a60022013c9610f1a25a200ac5ab0b220e242e3400d80222424010800d002a58144ab4015a86225ec28589890c8a0e842d5859106ae009c1df8091002a1f742d087750ade172c1078702804f009c39d400d80222424010800d006e00d432583a10b22241400a87dd0e7a1dd41e0876701220a340144035a862433430d8034806f00dc8b8948300e5003600895fd12222424006807512aa0aec4bf4075937e56244ad877f0f3d00360108909122211340068909122256243cf914106562472006c3a10b5616444bf87fb0ffe188c19584db0ab621ac3ee800d095612b4063873d0e861dd41ad83eb27d60d742a792da8023004430d86190c0624241d0802100ea25ec4ab8389021d01d6008865d0c32242403a80778c361e04485407580420edc47d82c9216644949b4842e80e725fc3c0895a806b0c645488955089e23ea008c011122201cc2428003084e0edc216802122361294aea890d1f7e00d446f8923198623d2039c01112220edc2168909004208844b4401192320bec48485ab004216440398075002a1f743ed87750e121d9c2e38295052e15343fa88ef0c46182c16482a30022113c36a8079057d01d601b83b880e7109c4824071a30200ca037c153006500b62688942804f450400a401380264eea010c40d1211004e3e3869b2282004a00cc4d5121d005600c89050632005200cc01323ae006448487b3121d006600c88df00261a6c00a83150a1223bc01693bb1235004e00988df003300849874013802600643d080210c9e16a48db866d062a142448784e11212009c8d8802d051a23842e5401980de004e00c801280df1024487878f00424c3c60e88df121202cc2aa891518420ffa01dc60b06320b2435c4035888200ec09f803480d71aac3da863c80d304fc24593d680cf06640c980cf0169019648c82c911dd00ce019800108be0c8c48e406380022472019c3110002245c136800111be0c6c136800100be54340198907004250c42c883890659017e02f8af280c30c24840405f80be0c4486685eb06464a7a02fc05f062243342f5929f00020c7c46f895b2a32255a02fc311286200044aa4013a85e479c4c140098b22105c63887a123ae0a442d683a3001248542658211042a10f421f801280b7139c1ee84d3033d016629b810e801f181c311831905fa0a8c1648011001e164c9fb805502761c6c3da81c1067a58a406385490531015e1d18417077900762c786052bb60ddc3c78791003a1a6c3d1966b066a09aa02ac2a306320bf4b3686d2808f12d4485402d808e00b2029c047103900be017804780021fda006c5a9001900fe26991ce806b) (q (ReplayFast.packedGroup 4 0x416482d1002200248a487bf0d3a06d44b34011801600347df801109a6243a008c8df07ba002c48b84110522428c9de9042801300044864005874a1d24037940c8007001400080111256000c48691490f7e1a7400481b51241002600b800e80070014000892b0022003c00180171241000e7df899f00020f740048003124a1d9449140058002002c002891080071104317800b2a1a000c24a813f2d19001600a8041001e002caea82c905461924000860b1986237c7df8005121a189c21b8d8500d50056020800f002e0bf430582a3059200040078cc311be3efc48691490f6e1c1c15f87b50e9a12943138027002a10ec00e4015821611fa007c0010016244403180190002018c311800f2c521ed48a0920d1229003e000806500c6188c3058535002a01543f887f5037e003c76d8912802b000403180150b5e245200ac001001624440318021002a129448640158016000403189110042575400a8abd0a7624aa00ac00100c6002c4888021093a192c019805f02be186c2208015003e008c1568052803f0054019815d02be017c000806300162444010849d003e0dfc0178535122a14e448981cb1db5008631191470f6a243c8a08658803f01a4249401580be1104019800100160194168891100c6188c29e866d0fb61dc48a3849d088a) (ReplayFast.packedGroup 1 0x20b4400990b28003001c00d8025001e005c0008909001e002c00680030592000416880110012452426b87b723ae0014007800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30224 : (runProg 6 (evenMask 217) (s30224,get4 s30224 0) p30224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h64 h78 h79 h86 h90 h91 h96 h100 h109 h110 h111 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4031 u78 78) u115 115),Z7533,(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R (R Z5288 u109 109) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2026,Z5755,Z2026,Z2026⟩,⟨(R u121 Z2945 121),Z6872,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4506,(R (R Z7693 u46 46) u110 110),(R u65 Z207 65)⟩,⟨Z1176,(R (R Z5387 u90 90) u124 124),Z1176,Z1176⟩,⟨Z2215,(R Z5861 u124 124),Z2215,Z2215⟩,⟨(R Z3260 u111 111),Z7057,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z436,(R (R (R Z4796 u78 78) u90 90) u124 124),Z7810,Z436⟩,⟨(R u32 Z1504 32),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6302,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3550,(R (R Z7198 u46 46) u110 110),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1813 u100 100),(R Z5572 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u117 Z2745 117),(R Z6669 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3763,(R Z7410 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4244 u124 124),(R (R Z7593 u46 46) u110 110),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z5317 u27 27) u90 90) u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2055,(R (R Z5779 u115 115) u120 120),Z2055,Z2055⟩,⟨Z2999,(R (R Z6928 u46 46) u110 110),Z2999,Z2999⟩⟩,⟨⟨Z281,(R Z4603 u115 115),(R (R Z7719 u46 46) u110 110),Z281⟩,⟨Z1235,(R Z5407 u90 90),Z1235,Z1235⟩,⟨Z2245,Z6002,Z2245,Z2245⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨Z523,(R Z4815 u78 78),(R (R (R Z7837 u46 46) u110 110) u111 111),Z523⟩,⟨Z1594,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1594,Z1594⟩,⟨Z2606,Z6378,Z2606,Z2606⟩,⟨Z3619,(R Z7245 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z5210 u27 27) u91 91),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u53 Z1874 53),(R Z5669 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6722,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3827,Z7435,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4322 u27 27) u91 91),(R (R Z7639 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1118 86),(R (R Z5337 u90 90) u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2112 121),(R Z5803 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3078 u64 64),(R Z6981 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4674 u115 115),(R (R Z7744 u46 46) u110 110),(R u4 Z345 4)⟩,⟨Z1314,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1314,Z1314⟩,⟨(R (R Z2292 u100 100) u124 124),Z6122,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3386,Z7122,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z577 68),(R Z4850 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5529 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2675,Z6470,Z2675,Z2675⟩,⟨Z3683,Z7305,Z3683,Z3683⟩⟩,⟨⟨Z879,(R Z5231 u120 120),Z879,Z879⟩,⟨(R Z1948 u46 46),(R Z5700 u115 115),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2857 u115 115) u120 120),Z6754,(R (R Z2857 u115 115) u120 120),(R (R Z2857 u115 115) u120 120)⟩,⟨Z3864,(R Z7460 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4365 u27 27) u91 91),Z7667,(R u68 Z160 68)⟩,⟨Z1137,(R (R Z5369 u90 90) u120 120),Z1137,Z1137⟩,⟨Z2177,(R (R Z5830 u109 109) u115 115),Z2177,Z2177⟩,⟨(R Z3205 u110 110),(R Z7013 u111 111),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z384,(R Z4772 u78 78),(R (R Z7783 u46 46) u110 110),Z384⟩,⟨Z1471,(R (R (R Z5459 u27 27) u91 91) u115 115),Z1471,Z1471⟩,⟨Z2415,Z6214,Z2415,Z2415⟩,⟨Z3458,(R Z7151 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4873 u78 78) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1743,(R Z5551 u109 109),Z1743,Z1743⟩,⟨(R u53 Z2725 53),Z6550,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3729,(R (R Z7366 u46 46) u110 110),Z3729,Z3729⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z5265 u124 124),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1981,(R (R Z5727 u109 109) u115 115),Z1981,Z1981⟩,⟨(R u57 Z2929 57),Z6829,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3886,(R (R Z7487 u64 64) u111 111),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4038 u78 78) u124 124),(R (R Z7553 u46 46) u110 110),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5297,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨(R u57 Z2949 57),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4522 u109 109),Z7699,(R u65 Z214 65)⟩,⟨Z1180,(R (R (R Z5393 u90 90) u109 109) u120 120),Z1180,Z1180⟩,⟨Z2224,(R (R Z5867 u115 115) u124 124),Z2224,Z2224⟩,⟨(R (R Z3311 u120 120) u124 124),Z7068,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z461,(R (R (R Z4802 u27 27) u78 78) u91 91),(R Z7817 u64 64),Z461⟩,⟨(R u32 Z1512 32),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2507,Z6326,Z2507,Z2507⟩,⟨Z3566,Z7205,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4902 u78 78) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1817 u115 115),(R (R Z5581 u120 120) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u117 Z2751 117),(R Z6678 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3780,(R (R Z7419 u46 46) u110 110),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4254 u27 27) u90 90) u91 91),Z7612,(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5321 u27 27) u90 90) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2065,(R Z5785 u120 120),Z2065,Z2065⟩,⟨(R u57 Z3010 57),Z6940,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4611 u124 124),(R (R Z7723 u46 46) u110 110),(R Z306 u15 15)⟩,⟨(R u57 Z1254 57),(R (R (R Z5412 u90 90) u120 120) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,(R Z6018 u111 111),Z2256,Z2256⟩,⟨Z3355,(R (R Z7091 u46 46) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z546,(R Z4820 u78 78),(R (R Z7841 u64 64) u111 111),Z546⟩,⟨(R u32 Z1607 32),(R (R (R Z5501 u27 27) u91 91) u115 115),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2610,Z6394,Z2610,Z2610⟩,⟨Z3635,(R Z7254 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u53 Z1891 53),(R Z5676 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),(R Z6728 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3833,(R Z7441 u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4334 u27 27) u91 91),Z7646,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1122 86),(R Z5353 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u121 Z2125 121),(R (R Z5811 u120 120) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6988 u46 46) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4686,Z7757,(R u4 Z352 4)⟩,⟨(R u32 Z1407 32),(R (R (R Z5446 u27 27) u91 91) u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2318 u46 46),Z6142,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3415,Z7128,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4855 u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),(R Z5534 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6486,Z2680,Z2680⟩,⟨Z3690,Z7341,Z3690,Z3690⟩⟩,⟨⟨(R u86 Z891 86),Z5248,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1957,Z5708,Z1957,Z1957⟩,⟨(R Z2881 u64 64),Z6784,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3874,(R Z7471 u111 111),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4406 u120 120),(R Z7675 u111 111),(R u68 Z165 68)⟩,⟨Z1152,(R Z5373 u90 90),Z1152,Z1152⟩,⟨(R Z2184 u110 110),(R (R Z5835 u109 109) u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3209 u110 110),Z7025,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4777 u78 78),(R (R Z7792 u46 46) u110 110),(R u1 Z395 1)⟩,⟨Z1476,(R (R Z5463 u27 27) u91 91),Z1476,Z1476⟩,⟨Z2459,Z6238,Z2459,Z2459⟩,⟨Z3472,Z7161,Z3472,Z3472⟩⟩,⟨⟨Z657,(R (R (R Z4880 u78 78) u109 109) u124 124),Z657,Z657⟩,⟨(R Z1760 u100 100),(R Z5556 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u53 Z2731 53),(R Z6600 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3737,(R Z7387 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R u4 Z978 4),(R Z5273 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1995,(R Z5731 u109 109),Z1995,Z1995⟩,⟨(R u121 Z2933 121),(R Z6838 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z3954 u115 115),Z7502,(R Z3954 u115 115),(R Z3954 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4210,(R (R (R Z7563 u46 46) u64 64) u110 110),(R u1 Z17 1)⟩,⟨(R u53 Z1036 53),(R (R Z5304 u115 115) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2038,(R (R Z5764 u109 109) u120 120),Z2038,Z2038⟩,⟨(R u57 Z2953 57),(R (R Z6897 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z228,(R Z4542 u124 124),(R (R Z7708 u46 46) u110 110),Z228⟩,⟨(R u32 Z1191 32),(R Z5397 u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2236 u111 111),Z5958,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7073,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4806 u27 27) u78 78) u91 91),(R Z7822 u64 64),(R (R Z487 u78 78) u90 90)⟩,⟨(R u86 Z1535 86),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6342,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,(R Z7235 u111 111),Z3593,Z3593⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z5198 u90 90),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1828 4),Z5657,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),(R (R Z6694 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3787,Z7424,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z35,(R Z4273 u90 90),(R Z7622 u64 64),Z35⟩,⟨(R u86 Z1107 86),(R (R (R Z5325 u27 27) u90 90) u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5792 u109 109) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3060,(R Z6945 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4634 u109 109) u120 120),(R (R Z7728 u46 46) u110 110),(R u79 Z322 79)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5419 u27 27) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2267,Z6054,Z2267,Z2267⟩,⟨Z3373,Z7108,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z555 4),(R Z4839 u78 78),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u4 Z555 4)⟩,⟨(R u32 Z1612 32),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2635,Z6426,Z2635,Z2635⟩,⟨Z3644,(R (R Z7279 u46 46) u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1909 117),(R (R Z5684 u109 109) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),Z6740,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3841,Z7447,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4342 u27 27) u91 91),Z7650,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1126 86),(R (R Z5359 u90 90) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2151,(R Z5817 u109 109),Z2151,Z2151⟩,⟨Z3158,(R Z6998 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4698 u115 115) u124 124),(R (R (R Z7763 u46 46) u110 110) u111 111),(R u68 Z366 68)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R Z5451 u27 27) u91 91) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2402,Z6162,Z2402,Z2402⟩,⟨Z3422,Z7135,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4860 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),Z5540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),Z6510,(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124)⟩,⟨Z3707,(R (R Z7349 u46 46) u110 110),Z3707,Z3707⟩⟩,⟨⟨Z917,(R Z5253 u115 115),Z917,Z917⟩,⟨Z1969,(R Z5717 u109 109),Z1969,Z1969⟩,⟨(R u57 Z2917 57),Z6791,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3878,(R Z7476 u111 111),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4470,(R (R (R Z7682 u46 46) u110 110) u111 111),(R u68 Z171 68)⟩,⟨Z1158,(R (R Z5379 u90 90) u124 124),Z1158,Z1158⟩,⟨(R Z2188 u110 110),(R Z5839 u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3234 u64 64),(R (R (R Z7033 u46 46) u64 64) u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4785 u78 78) u90 90),Z7797,(R u65 Z418 65)⟩,⟨Z1485,(R (R (R Z5468 u27 27) u91 91) u115 115),Z1485,Z1485⟩,⟨(R (R Z2475 u46 46) u64 64),Z6270,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3491,(R (R (R Z7169 u46 46) u64 64) u110 110),Z3491,Z3491⟩⟩,⟨⟨Z664,(R (R Z4885 u78 78) u120 120),Z664,Z664⟩,⟨(R Z1764 u100 100),(R Z5560 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2737 117),(R (R Z6638 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3750,(R (R Z7396 u64 64) u111 111),Z3750,Z3750⟩⟩,⟨⟨(R u4 Z986 4),Z5278,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2007,(R Z5739 u120 120),Z2007,Z2007⟩,⟨(R u121 Z2937 121),(R Z6845 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R (R Z3989 u27 27) u78 78) u91 91),Z7516,(R (R (R Z3989 u27 27) u78 78) u91 91),(R (R (R Z3989 u27 27) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4230,Z7576,(R u65 Z22 65)⟩,⟨(R u53 Z1043 53),(R Z5310 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2046,(R Z5769 u115 115),Z2046,Z2046⟩,⟨(R u121 Z2977 121),Z6904,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4574 u120 120),Z7713,(R Z254 u22 22)⟩,⟨(R Z1205 u22 22),(R Z5402 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2240 u111 111),Z5978,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3325,(R (R Z7078 u46 46) u110 110),Z3325,Z3325⟩⟩,⟨⟨Z493,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R Z7832 u64 64),Z493⟩,⟨(R u32 Z1557 32),(R (R (R Z5491 u27 27) u91 91) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,Z6358,Z2581,Z2581⟩,⟨Z3613,Z7241,Z3613,Z3613⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5204 u90 90) u120 120),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u4 Z1836 4),Z5661,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),(R Z6710 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3803,(R Z7431 u111 111),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4296 u90 90) u115 115),(R Z7632 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5331 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2089 57),Z5796,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3073 u64 64),(R Z6970 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4647 u109 109),Z7735,(R u4 Z335 4)⟩,⟨Z1302,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1302,Z1302⟩,⟨Z2275,Z6094,Z2275,Z2275⟩,⟨Z3380,Z7116,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4845 u78 78) u120 120),(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),(R u4 Z563 4)⟩,⟨(R u32 Z1620 32),Z5523,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2668,Z6449,Z2668,Z2668⟩,⟨Z3651,(R (R (R Z7289 u46 46) u64 64) u110 110),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),Z5225,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z5695 u124 124),Z1931,Z1931⟩,⟨(R u53 Z2822 53),(R Z6745 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3860,Z7451,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4354 u27 27) u91 91) u120 120),Z7658,(R u4 Z154 4)⟩,⟨Z1131,(R Z5363 u90 90),Z1131,Z1131⟩,⟨Z2164,(R (R Z5824 u109 109) u120 120),Z2164,Z2164⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7005 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4721 u124 124),(R (R Z7767 u64 64) u111 111),(R u68 Z373 68)⟩,⟨Z1450,(R (R Z5455 u27 27) u91 91),Z1450,Z1450⟩,⟨Z2407,Z6186,Z2407,Z2407⟩,⟨Z3428,Z7143,Z3428,Z3428⟩⟩,⟨⟨(R Z620 u15 15),(R Z4866 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1734,Z5544,Z1734,Z1734⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z6530 u64 64),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨Z3716,Z7356,Z3716,Z3716⟩⟩,⟨⟨(R Z964 u91 91),Z5259,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1975 u110 110),(R Z5722 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2922 57),Z6819,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3882,(R Z7482 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4486,(R Z7687 u64 64),(R u1 Z180 1)⟩,⟨Z1164,(R Z5383 u90 90),Z1164,Z1164⟩,⟨Z2198,(R Z5856 u115 115),Z2198,Z2198⟩,⟨Z3244,Z7042,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4792 u78 78) u90 90),Z7803,(R u65 Z427 65)⟩,⟨Z1499,(R (R Z5472 u27 27) u91 91),Z1499,Z1499⟩,⟨Z2498,Z6286,Z2498,Z2498⟩,⟨Z3501,Z7173,Z3501,Z3501⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4890 u78 78) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1787,(R Z5565 u109 109),Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R (R Z6658 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3759,Z7402,Z3759,Z3759⟩⟩,⟨⟨(R u68 Z999 68),(R Z5282 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2016,(R Z5750 u124 124),Z2016,Z2016⟩,⟨(R u121 Z2941 121),(R Z6855 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z3994 u78 78),Z7525,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4034 u78 78) u120 120),(R (R Z7535 u46 46) u110 110),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R (R Z5289 u109 109) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2027 u111 111),(R Z5756 u115 115),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2946,(R Z6873 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z208 65),Z4514,(R Z7694 u111 111),(R u65 Z208 65)⟩,⟨Z1177,(R Z5389 u90 90),Z1177,Z1177⟩,⟨Z2217,(R (R Z5864 u115 115) u120 120),Z2217,Z2217⟩,⟨(R Z3261 u111 111),(R (R Z7064 u46 46) u110 110),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z440,(R (R Z4797 u78 78) u90 90),(R (R Z7813 u46 46) u110 110),Z440⟩,⟨Z1506,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1506,Z1506⟩,⟨(R (R Z2503 u110 110) u111 111),Z6306,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3559,Z7200,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4895 u78 78) u115 115) u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5574 u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u117 Z2747 117),(R Z6670 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3775,Z7411,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4246,(R Z7596 u64 64),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5318 u27 27) u90 90) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2056,(R (R Z5780 u115 115) u124 124),Z2056,Z2056⟩,⟨(R u57 Z3000 57),Z6934,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4604 u115 115),(R Z7720 u111 111),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),(R (R (R Z5408 u90 90) u115 115) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2247,Z6006,Z2247,Z2247⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z526 79),(R Z4816 u78 78),(R (R Z7838 u46 46) u110 110),(R u79 Z526 79)⟩,⟨(R u79 Z1595 79),(R (R Z5497 u27 27) u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2607,Z6379,Z2607,Z2607⟩,⟨Z3620,Z7246,Z3620,Z3620⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z5211 u27 27) u91 91),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u53 Z1879 53),Z5671,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6724,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3828,Z7437,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4329 u27 27) u91 91),(R Z7640 u111 111),Z88⟩,⟨(R u86 Z1119 86),(R Z5338 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 Z2117 121),(R Z5804 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6982,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4676 u115 115),(R Z7753 u64 64),(R u4 Z346 4)⟩,⟨Z1394,(R (R Z5429 u27 27) u91 91),Z1394,Z1394⟩,⟨(R (R Z2293 u100 100) u124 124),Z6125,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3390,(R (R Z7124 u46 46) u110 110),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4851 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5531,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2677,Z6474,Z2677,Z2677⟩,⟨Z3684,(R Z7306 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R Z885 u22 22),(R Z5232 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1949 u46 46),(R Z5703 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2871,Z6768,Z2871,Z2871⟩,⟨Z3866,Z7462,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4366 u27 27) u91 91),(R Z7670 u111 111),(R u68 Z161 68)⟩,⟨Z1143,(R (R Z5370 u90 90) u124 124),Z1143,Z1143⟩,⟨Z2178,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2178,Z2178⟩,⟨Z3206,(R (R Z7018 u46 46) u110 110),Z3206,Z3206⟩⟩,⟨⟨Z387,(R Z4773 u78 78),Z7785,Z387⟩,⟨Z1472,(R (R (R Z5460 u27 27) u91 91) u120 120),Z1472,Z1472⟩,⟨Z2418,(R (R Z6218 u46 46) u110 110),Z2418,Z2418⟩,⟨Z3469,Z7156,Z3469,Z3469⟩⟩,⟨⟨Z653,(R (R Z4876 u78 78) u109 109),Z653,Z653⟩,⟨Z1744,Z5552,Z1744,Z1744⟩,⟨(R u53 Z2726 53),(R (R Z6554 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,(R (R Z7373 u46 46) u110 110),Z3732,Z3732⟩⟩,⟨⟨Z970,Z5266,Z970,Z970⟩,⟨Z1982,(R (R Z5728 u109 109) u120 120),Z1982,Z1982⟩,⟨(R u121 Z2930 121),Z6833,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3930,(R Z7488 u64 64),Z3930,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4039 u78 78) u124 124),(R Z7556 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R Z5298 u115 115),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,Z5760,Z2032,Z2032⟩,⟨(R u57 Z2950 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4526,(R (R Z7701 u46 46) u110 110),(R u65 Z218 65)⟩,⟨Z1181,(R (R (R Z5394 u90 90) u109 109) u124 124),Z1181,Z1181⟩,⟨Z2225,(R (R Z5869 u120 120) u124 124),Z2225,Z2225⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7070,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z462,(R (R (R Z4803 u27 27) u78 78) u91 91),(R (R Z7819 u46 46) u110 110),Z462⟩,⟨(R u32 Z1513 32),(R (R (R (R Z5483 u27 27) u91 91) u109 109) u115 115),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6330,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3570,Z7219,Z3570,Z3570⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1822 4),(R Z5583 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z6682,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3782,Z7421,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4258 u90 90),(R Z7615 u111 111),(R u65 Z32 65)⟩,⟨(R u86 Z1103 86),(R (R (R (R Z5322 u27 27) u90 90) u91 91) u115 115),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2071,(R Z5787 u124 124),Z2071,Z2071⟩,⟨(R u57 Z3011 57),(R (R Z6942 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4618,(R Z7724 u111 111),(R u79 Z315 79)⟩,⟨(R Z1256 u27 27),(R (R Z5414 u90 90) u120 120),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2259,Z6022,Z2259,Z2259⟩,⟨Z3357,Z7093,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4822 u78 78) u120 120),(R Z7842 u64 64),(R u4 Z548 4)⟩,⟨(R u32 Z1608 32),(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2611,(R Z6398 u64 64),Z2611,Z2611⟩,⟨Z3637,Z7255,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5215 u27 27) u91 91),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u117 Z1900 117),(R Z5677 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2809 53),Z6734,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3835,Z7442,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4337 u27 27) u91 91) u109 109),Z7647,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1123 86),(R (R Z5355 u90 90) u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2131 u109 109),(R Z5812 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6989 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4690,(R Z7758 u64 64),(R u4 Z353 4)⟩,⟨(R u32 Z1412 32),(R (R Z5447 u27 27) u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2319 u46 46),Z6146,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3417,Z7131,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4856 u78 78) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z5535,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,Z6494,Z2681,Z2681⟩,⟨Z3691,(R Z7342 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u86 Z897 86),Z5249,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1962,(R Z5712 u115 115),Z1962,Z1962⟩,⟨(R Z2883 u64 64),Z6787,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3875,Z7472,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4410 u124 124),Z7676,(R u68 Z166 68)⟩,⟨Z1153,(R (R Z5374 u90 90) u109 109),Z1153,Z1153⟩,⟨(R Z2185 u110 110),(R (R Z5836 u109 109) u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3211,(R Z7026 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4779 u78 78) u115 115),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u1 Z398 1)⟩,⟨Z1478,(R (R Z5464 u27 27) u91 91),Z1478,Z1478⟩,⟨Z2461,Z6246,Z2461,Z2461⟩,⟨Z3475,(R Z7162 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z658,(R (R Z4882 u78 78) u109 109),Z658,Z658⟩,⟨(R Z1761 u100 100),Z5557,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u53 Z2732 53),(R (R Z6614 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,(R (R (R Z7392 u46 46) u110 110) u111 111),Z3738,Z3738⟩⟩,⟨⟨(R u4 Z980 4),(R Z5274 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1998,Z5732,Z1998,Z1998⟩,⟨(R u121 Z2934 121),Z6839,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z3958 u120 120),Z7506,(R Z3958 u120 120),(R Z3958 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4214,(R (R Z7565 u64 64) u111 111),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z5305 u115 115),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2040,(R (R Z5765 u109 109) u124 124),Z2040,Z2040⟩,⟨(R u57 Z2954 57),Z6899,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z249 u22 22),Z4546,Z7710,(R Z249 u22 22)⟩,⟨Z1192,(R (R Z5398 u90 90) u115 115),Z1192,Z1192⟩,⟨(R Z2237 u111 111),Z5962,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7074,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4807 u27 27) u78 78) u91 91),(R (R (R Z7827 u46 46) u110 110) u111 111),(R Z488 u78 78)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z5487 u27 27) u91 91) u109 109),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6346 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,Z7236,Z3594,Z3594⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z5199 u90 90),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u4 Z1831 4),(R Z5658 u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3789,Z7426,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4274 u90 90),(R Z7626 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5793 u109 109) u124 124),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3061,Z6953,Z3061,Z3061⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4635 u109 109) u120 120),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u79 Z327 79)⟩,⟨Z1290,(R (R Z5420 u27 27) u91 91),Z1290,Z1290⟩,⟨Z2268,Z6078,Z2268,Z2268⟩,⟨Z3375,Z7109,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z557 4),(R Z4840 u78 78),(R (R Z7847 u64 64) u111 111),(R u4 Z557 4)⟩,⟨(R u32 Z1614 32),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2639,Z6430,Z2639,Z2639⟩,⟨Z3645,(R Z7282 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5220 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),Z5691,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),Z6742,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3854,Z7448,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4346 u27 27) u91 91),(R Z7651 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1127 86),(R (R Z5360 u90 90) u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2157 u46 46),(R (R Z5819 u109 109) u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6999,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4702 u115 115),(R (R Z7764 u46 46) u110 110),(R u68 Z367 68)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R Z5452 u27 27) u91 91),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2403,(R Z6166 u64 64),Z2403,Z2403⟩,⟨Z3424,(R Z7136 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4861 u78 78),Z599,Z599⟩,⟨Z1706,Z5541,Z1706,Z1706⟩,⟨(R (R (R Z2715 u100 100) u115 115) u120 120),Z6514,(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R (R Z2715 u100 100) u115 115) u120 120)⟩,⟨Z3710,Z7351,Z3710,Z3710⟩⟩,⟨⟨(R Z938 u27 27),(R Z5254 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1971 u110 110),Z5718,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2918 57),(R Z6792 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3879,Z7477,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z4474,(R (R Z7683 u46 46) u110 110),(R (R u68 Z174 68) u100 100)⟩,⟨Z1160,(R Z5380 u90 90),Z1160,Z1160⟩,⟨Z2189,(R (R Z5843 u115 115) u120 120),Z2189,Z2189⟩,⟨(R Z3235 u64 64),(R (R Z7035 u64 64) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4787 u78 78) u90 90),(R Z7800 u111 111),(R u65 Z421 65)⟩,⟨Z1495,(R (R (R Z5469 u27 27) u91 91) u120 120),Z1495,Z1495⟩,⟨(R (R Z2477 u46 46) u64 64),Z6274,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3493,(R Z7170 u111 111),Z3493,Z3493⟩⟩,⟨⟨Z666,(R Z4887 u78 78),Z666,Z666⟩,⟨Z1765,(R (R Z5562 u109 109) u120 120),Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R Z6642 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3753,(R Z7397 u64 64),Z3753,Z3753⟩⟩,⟨⟨(R u4 Z987 4),Z5279,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2009,(R Z5740 u124 124),Z2009,Z2009⟩,⟨(R u121 Z2938 121),(R Z6847 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7518 u46 46) u110 110),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4234 u115 115),(R Z7577 u64 64),(R u65 Z23 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z5313 u27 27) u90 90) u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2047,(R Z5774 u115 115),Z2047,Z2047⟩,⟨(R u121 Z2978 121),Z6905,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4578 u124 124),(R (R Z7714 u46 46) u110 110),(R u86 Z264 86)⟩,⟨(R u86 Z1209 86),(R (R Z5403 u90 90) u115 115),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2241 u111 111),Z5982,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3331,(R Z7079 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4811 u27 27) u78 78) u91 91),(R (R Z7833 u46 46) u110 110),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1562 32),(R (R Z5492 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,Z6362,Z2582,Z2582⟩,⟨Z3614,Z7242,Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R Z5205 u90 90) u124 124),Z758,Z758⟩,⟨(R u4 Z1837 4),Z5666,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),Z6716,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3806,Z7432,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4298 u90 90) u120 120),Z7633,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1115 86),(R (R Z5332 u90 90) u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 Z2095 57),(R Z5798 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3074 u64 64),Z6976,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4650,Z7736,(R u4 Z339 4)⟩,⟨Z1305,(R (R Z5424 u27 27) u91 91),Z1305,Z1305⟩,⟨Z2281,Z6102,Z2281,Z2281⟩,⟨Z3382,(R Z7117 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4846 u78 78) u124 124),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u4 Z564 4)⟩,⟨(R u32 Z1623 32),(R Z5524 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2671,Z6462,Z2671,Z2671⟩,⟨Z3671,(R (R Z7291 u64 64) u111 111),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z854 65),Z5226,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z5696,Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R Z6747 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3861,(R Z7452 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4358 u27 27) u91 91) u124 124),(R Z7659 u64 64),(R u4 Z156 4)⟩,⟨Z1132,(R Z5364 u90 90),Z1132,Z1132⟩,⟨Z2166,(R (R Z5825 u109 109) u124 124),Z2166,Z2166⟩,⟨(R Z3183 u46 46),(R Z7008 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4722 u124 124),(R Z7768 u64 64),(R u68 Z377 68)⟩,⟨Z1459,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1459,Z1459⟩,⟨Z2409,Z6194,Z2409,Z2409⟩,⟨Z3430,(R Z7144 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z621 u15 15),(R Z4867 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1735,(R Z5547 u120 120),Z1735,Z1735⟩,⟨(R u53 Z2721 53),(R Z6532 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,(R (R Z7358 u46 46) u110 110),Z3719,Z3719⟩⟩,⟨⟨(R Z966 u115 115),(R Z5260 u109 109),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R Z1976 u110 110),Z5723,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2926 57),Z6823,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3883,(R (R (R Z7483 u46 46) u110 110) u111 111),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4490,Z7688,(R u1 Z186 1)⟩,⟨Z1165,(R Z5384 u90 90),Z1165,Z1165⟩,⟨Z2207,(R Z5858 u120 120),Z2207,Z2207⟩,⟨Z3246,(R (R Z7049 u46 46) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4793 u78 78) u90 90),(R Z7805 u111 111),(R u65 Z428 65)⟩,⟨Z1500,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1500,Z1500⟩,⟨Z2499,(R Z6290 u64 64),Z2499,Z2499⟩,⟨Z3503,Z7190,Z3503,Z3503⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4891 u78 78) u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1788,(R Z5568 u120 120),Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R Z6661 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3760,Z7405,Z3760,Z3760⟩⟩,⟨⟨(R u68 Z1002 68),Z5283,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2022,(R Z5751 u124 124),Z2022,Z2022⟩,⟨(R u121 Z2942 121),(R (R Z6859 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4025 u78 78),(R (R Z7527 u46 46) u110 110),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4035 u78 78) u120 120),Z7546,(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z5291 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2028 u111 111),(R Z5757 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2947 57),(R (R (R Z6878 u46 46) u110 110) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4518,Z7695,(R u65 Z212 65)⟩,⟨Z1178,(R (R Z5390 u90 90) u109 109),Z1178,Z1178⟩,⟨Z2219,(R (R Z5865 u115 115) u120 120),Z2219,Z2219⟩,⟨(R Z3263 u111 111),Z7066,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z452,(R (R (R Z4799 u27 27) u78 78) u91 91),(R (R (R Z7814 u46 46) u64 64) u110 110),Z452⟩,⟨Z1507,(R (R Z5479 u27 27) u91 91),Z1507,Z1507⟩,⟨(R (R Z2504 u110 110) u111 111),Z6318,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3563,(R Z7201 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5576,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u117 Z2748 117),(R (R Z6673 u46 46) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3776,Z7412,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4249,(R (R Z7601 u46 46) u110 110),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5319 u27 27) u90 90) u91 91) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2058,(R Z5781 u115 115),Z2058,Z2058⟩,⟨(R u57 Z3001 57),Z6935,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4609 u124 124),Z7721,(R Z303 u15 15)⟩,⟨(R u57 Z1244 57),(R (R (R Z5409 u90 90) u115 115) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,Z6010,Z2248,Z2248⟩,⟨Z3352,Z7087,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4818 u78 78) u109 109),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u79 Z532 79)⟩,⟨(R u79 Z1599 79),(R (R (R (R Z5499 u27 27) u91 91) u115 115) u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2608,Z6382,Z2608,Z2608⟩,⟨Z3632,(R Z7247 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5212 u27 27) u91 91),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u53 Z1885 53),(R Z5672 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z6725,Z2806,Z2806⟩,⟨Z3829,Z7438,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4330 u27 27) u91 91),Z7641,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1120 86),(R Z5339 u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 Z2119 121),(R (R Z5807 u115 115) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6985,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4678 u120 120),(R (R Z7755 u46 46) u110 110),(R u4 Z347 4)⟩,⟨(R u32 Z1405 32),(R (R Z5430 u27 27) u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6126,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3412,Z7126,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z581 68),(R Z4852 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5532,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2678,(R (R Z6478 u46 46) u110 110),Z2678,Z2678⟩,⟨Z3686,Z7333,Z3686,Z3686⟩⟩,⟨⟨(R Z887 u22 22),Z5234,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1951,(R Z5705 u124 124),Z1951,Z1951⟩,⟨Z2878,(R (R Z6775 u46 46) u110 110),Z2878,Z2878⟩,⟨Z3868,Z7466,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4382,(R Z7672 u64 64),(R u68 Z162 68)⟩,⟨Z1146,(R Z5371 u90 90),Z1146,Z1146⟩,⟨Z2182,(R (R Z5833 u109 109) u120 120),Z2182,Z2182⟩,⟨(R Z3207 u110 110),(R Z7021 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4774 u78 78),(R (R Z7787 u46 46) u110 110),(R u1 Z389 1)⟩,⟨Z1473,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1473,Z1473⟩,⟨(R Z2426 u15 15),(R Z6222 u111 111),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3470,(R Z7157 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z654,(R (R Z4877 u78 78) u109 109),Z654,Z654⟩,⟨Z1746,Z5553,Z1746,Z1746⟩,⟨(R u53 Z2728 53),Z6578,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,(R Z7376 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R u4 Z973 4),Z5267,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,(R (R Z5729 u109 109) u124 124),Z1984,Z1984⟩,⟨(R u121 Z2931 121),(R (R Z6835 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z3943 u109 109),Z7495,(R Z3943 u109 109),(R Z3943 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4194 u27 27) u91 91),(R Z7560 u64 64),(R u1 Z14 1)⟩,⟨Z1018,(R Z5300 u124 124),Z1018,Z1018⟩,⟨Z2033,(R Z5761 u109 109),Z2033,Z2033⟩,⟨(R u57 Z2951 57),(R Z6883 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4530,Z7703,(R u65 Z219 65)⟩,⟨Z1182,(R (R Z5395 u90 90) u109 109),Z1182,Z1182⟩,⟨Z2230,(R (R Z5870 u120 120) u124 124),Z2230,Z2230⟩,⟨(R (R Z3313 u96 96) u124 124),Z7071,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z466,(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z7820 u111 111),Z466⟩,⟨(R u32 Z1516 32),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6334 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3589,Z7220,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R Z5194 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1825 4),(R Z5585 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),(R Z6686 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3784,(R Z7422 u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4266 u90 90),(R (R Z7619 u46 46) u110 110),(R u65 Z33 65)⟩,⟨(R u86 Z1104 86),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5789 u109 109),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 Z3013 57),(R Z6943 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4626 u109 109),(R Z7726 u64 64),(R u79 Z316 79)⟩,⟨(R u121 Z1279 121),(R (R Z5415 u90 90) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,(R Z6026 u64 64),Z2261,Z2261⟩,⟨Z3359,(R (R Z7103 u46 46) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4823 u78 78) u124 124),(R (R (R Z7843 u46 46) u110 110) u111 111),(R u4 Z551 4)⟩,⟨(R u32 Z1609 32),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2623,Z6402,Z2623,Z2623⟩,⟨Z3641,(R Z7256 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z5217 u27 27) u91 91) u115 115),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u117 Z1903 117),(R (R Z5682 u109 109) u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2810 53),Z6737,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3837,(R Z7443 u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4338 u27 27) u91 91) u109 109),(R (R Z7648 u46 46) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1124 86),(R Z5356 u90 90),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2136,(R Z5814 u124 124),Z2136,Z2136⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6990,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4692,(R (R Z7759 u46 46) u110 110),(R u68 Z361 68)⟩,⟨(R u32 Z1413 32),(R (R (R Z5449 u27 27) u91 91) u115 115),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2320 u46 46),Z6150,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3418,(R (R Z7133 u46 46) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z589 68),(R Z4858 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),(R Z5538 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,Z6502,Z2683,Z2683⟩,⟨Z3692,Z7343,Z3692,Z3692⟩⟩,⟨⟨(R u86 Z903 86),Z5251,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1963,(R Z5714 u124 124),Z1963,Z1963⟩,⟨(R u57 Z2914 57),(R (R Z6789 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3876,(R Z7473 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4414,(R Z7677 u64 64),(R u68 Z168 68)⟩,⟨Z1154,(R Z5375 u90 90),Z1154,Z1154⟩,⟨Z2186,(R Z5837 u109 109),Z2186,Z2186⟩,⟨(R Z3232 u64 64),(R (R (R Z7031 u46 46) u110 110) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4781 u78 78) u124 124),(R (R Z7795 u64 64) u111 111),(R u1 Z404 1)⟩,⟨Z1479,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1479,Z1479⟩,⟨Z2463,Z6254,Z2463,Z2463⟩,⟨Z3488,(R (R (R Z7167 u46 46) u110 110) u111 111),Z3488,Z3488⟩⟩,⟨⟨Z660,(R Z4883 u78 78),Z660,Z660⟩,⟨(R Z1762 u100 100),Z5558,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u53 Z2735 53),Z6630,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,(R (R Z7393 u46 46) u110 110),Z3739,Z3739⟩⟩,⟨⟨(R u4 Z982 4),Z5276,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2003,Z5737,Z2003,Z2003⟩,⟨(R u121 Z2935 121),Z6841,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z3982 u78 78),Z7510,(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4218,Z7567,(R u65 Z20 65)⟩,⟨(R u53 Z1039 53),(R Z5306 u115 115),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2042,(R Z5767 u109 109),Z2042,Z2042⟩,⟨(R u57 Z2955 57),(R Z6900 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z250,Z4550,(R Z7711 u64 64),Z250⟩,⟨(R u32 Z1200 32),(R (R Z5399 u90 90) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2238 u111 111),Z5966,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3321,Z7075,Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R (R Z4808 u27 27) u78 78) u91 91) u115 115),(R (R (R Z7829 u46 46) u64 64) u110 110),(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,(R (R (R Z5489 u27 27) u91 91) u115 115),Z1553,Z1553⟩,⟨Z2560,(R Z6348 u64 64),Z2560,Z2560⟩,⟨Z3595,(R Z7237 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z5200 u90 90) u109 109),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1833 4),(R Z5659 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3791,Z7428,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4275 u90 90),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1110 86),(R Z5328 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,(R Z5794 u109 109),Z2083,Z2083⟩,⟨Z3062,Z6964,Z3062,Z3062⟩⟩,⟨⟨Z330,(R (R Z4638 u109 109) u124 124),(R (R Z7731 u64 64) u111 111),Z330⟩,⟨Z1299,(R (R Z5421 u27 27) u91 91),Z1299,Z1299⟩,⟨Z2269,Z6082,Z2269,Z2269⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4841 u78 78) u109 109),(R Z7848 u64 64),(R u4 Z560 4)⟩,⟨(R u32 Z1617 32),(R (R Z5508 u27 27) u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2666,(R (R Z6434 u46 46) u110 110),Z2666,Z2666⟩,⟨Z3647,(R (R (R Z7287 u46 46) u110 110) u111 111),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5221 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),(R Z5693 u115 115),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2820 53),Z6743,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3858,(R (R Z7449 u46 46) u110 110),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4349 u27 27) u91 91) u115 115),Z7654,(R u4 Z152 4)⟩,⟨(R u86 Z1128 86),(R Z5361 u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2159 u46 46),(R Z5822 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3180 u64 64),(R Z7000 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4714 u120 120),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u68 Z371 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5453 u27 27) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2404,Z6174,Z2404,Z2404⟩,⟨Z3425,Z7140,Z3425,Z3425⟩⟩,⟨⟨Z606,(R Z4862 u78 78),Z606,Z606⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨(R (R (R Z2716 u100 100) u115 115) u124 124),(R (R Z6518 u46 46) u110 110),(R (R (R Z2716 u100 100) u115 115) u124 124),(R (R (R Z2716 u100 100) u115 115) u124 124)⟩,⟨Z3713,(R Z7352 u64 64),Z3713,Z3713⟩⟩,⟨⟨(R Z941 u27 27),(R Z5255 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1972 u110 110),(R Z5720 u115 115),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2920 57),Z6798,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3880,(R Z7478 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z175,Z4478,(R (R (R Z7684 u46 46) u64 64) u110 110),Z175⟩,⟨Z1161,(R Z5381 u90 90),Z1161,Z1161⟩,⟨Z2194,(R (R Z5854 u115 115) u124 124),Z2194,Z2194⟩,⟨Z3237,(R Z7036 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4789 u78 78) u90 90),Z7801,(R u65 Z422 65)⟩,⟨Z1497,(R (R (R Z5470 u27 27) u91 91) u124 124),Z1497,Z1497⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6278 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3495,(R (R Z7171 u64 64) u111 111),Z3495,Z3495⟩⟩,⟨⟨Z669,(R Z4888 u78 78),Z669,Z669⟩,⟨Z1771,(R (R Z5563 u109 109) u124 124),Z1771,Z1771⟩,⟨(R u117 Z2739 117),Z6646,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3756,Z7399,Z3756,Z3756⟩⟩,⟨⟨(R u4 Z989 4),(R Z5280 u115 115),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2010,(R Z5748 u120 120),Z2010,Z2010⟩,⟨(R u121 Z2939 121),(R (R Z6852 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R (R Z3991 u27 27) u78 78) u91 91),Z7520,(R (R (R Z3991 u27 27) u78 78) u91 91),(R (R (R Z3991 u27 27) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4238 u120 120),Z7578,(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z5315 u27 27) u90 90) u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2050,(R Z5775 u120 120),Z2050,Z2050⟩,⟨(R u121 Z2980 121),Z6906,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4590 u109 109),(R Z7715 u111 111),(R u86 Z270 86)⟩,⟨(R u86 Z1211 86),(R (R Z5404 u90 90) u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨Z3337,Z7080,Z3337,Z3337⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4812 u27 27) u78 78) u91 91),Z7835,(R Z515 u15 15)⟩,⟨Z1568,(R (R Z5493 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2585,Z6374,Z2585,Z2585⟩,⟨Z3615,Z7243,Z3615,Z3615⟩⟩,⟨⟨(R u32 Z770 32),(R Z5207 u90 90),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1838 4),(R Z5667 u115 115),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6719,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3823,(R Z7433 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4302 u90 90) u124 124),Z7635,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1116 86),(R Z5334 u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2100 57),Z5801,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3075 u64 64),(R (R Z6978 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4658 u120 120),(R (R Z7737 u46 46) u110 110),(R u4 Z340 4)⟩,⟨Z1310,(R (R (R Z5426 u27 27) u91 91) u115 115),Z1310,Z1310⟩,⟨(R (R Z2289 u100 100) u124 124),Z6106,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3384,Z7118,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z566 4),(R Z4847 u78 78),(R (R Z7852 u64 64) u111 111),(R u4 Z566 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5525,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2672,Z6466,Z2672,Z2672⟩,⟨Z3675,(R Z7292 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z859,(R Z5227 u109 109),Z859,Z859⟩,⟨(R Z1945 u46 46),(R (R Z5698 u115 115) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2847 117),Z6749,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3862,Z7455,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4359 u27 27) u91 91) u124 124),(R (R Z7663 u46 46) u110 110),(R u4 Z157 4)⟩,⟨Z1134,(R (R Z5365 u90 90) u109 109),Z1134,Z1134⟩,⟨Z2171,(R (R (R Z5828 u109 109) u115 115) u120 120),Z2171,Z2171⟩,⟨Z3197,Z7009,Z3197,Z3197⟩⟩,⟨⟨(R u68 Z378 68),(R Z4726 u124 124),(R (R Z7772 u46 46) u110 110),(R u68 Z378 68)⟩,⟨Z1469,(R (R Z5457 u27 27) u91 91),Z1469,Z1469⟩,⟨Z2412,Z6206,Z2412,Z2412⟩,⟨Z3446,(R (R Z7148 u46 46) u110 110),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z637 79),(R Z4870 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1736,(R Z5548 u124 124),Z1736,Z1736⟩,⟨(R u53 Z2722 53),Z6542,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3722,(R Z7361 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z5261,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1977,Z5724,Z1977,Z1977⟩,⟨(R u57 Z2927 57),(R (R Z6825 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3884,(R (R Z7484 u46 46) u110 110),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4498 u120 120),Z7691,(R u65 Z202 65)⟩,⟨Z1169,(R (R Z5385 u90 90) u115 115),Z1169,Z1169⟩,⟨Z2210,(R Z5859 u120 120),Z2210,Z2210⟩,⟨Z3255,Z7051,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4794 u78 78) u90 90) u115 115),Z7806,(R u65 Z430 65)⟩,⟨(R u32 Z1501 32),(R (R Z5474 u27 27) u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2500,Z6294,Z2500,Z2500⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z732 79),(R Z4892 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1789,Z5570,Z1789,Z1789⟩,⟨(R u117 Z2743 117),(R Z6662 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3761,(R (R Z7407 u46 46) u110 110),Z3761,Z3761⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5285 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2024 u111 111),(R Z5753 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2943 121),Z6861,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4026 u78 78),Z7529,(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4037 u78 78) u124 124),Z7550,(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R Z5294 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2029 u111 111),(R Z5758 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2948 57),(R (R Z6879 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4520,(R Z7696 u64 64),(R u65 Z213 65)⟩,⟨Z1179,(R (R (R Z5392 u90 90) u109 109) u115 115),Z1179,Z1179⟩,⟨Z2223,(R (R Z5866 u115 115) u124 124),Z2223,Z2223⟩,⟨Z3293,(R Z7067 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z459,(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R Z7816 u64 64) u111 111),Z459⟩,⟨Z1510,(R (R Z5480 u27 27) u91 91),Z1510,Z1510⟩,⟨(R Z2505 u111 111),Z6322,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3564,Z7204,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4901 u78 78) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5578 u115 115) u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u117 Z2749 117),(R (R Z6674 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3778,Z7417,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4250,(R Z7604 u64 64),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5320 u27 27) u90 90) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2060,(R (R Z5783 u120 120) u124 124),Z2060,Z2060⟩,⟨(R u57 Z3002 57),Z6939,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z304,(R Z4610 u124 124),(R Z7722 u64 64),Z304⟩,⟨(R u57 Z1253 57),(R (R Z5410 u90 90) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,(R (R Z6014 u46 46) u110 110),Z2254,Z2254⟩,⟨Z3353,Z7089,Z3353,Z3353⟩⟩,⟨⟨(R Z543 u91 91),(R Z4819 u78 78),(R Z7840 u111 111),(R Z543 u91 91)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R (R Z5500 u27 27) u91 91) u115 115) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2609,(R (R Z6386 u46 46) u110 110),Z2609,Z2609⟩,⟨Z3633,(R (R Z7253 u46 46) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z5213 u27 27) u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u53 Z1888 53),(R Z5675 u115 115),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),(R (R Z6727 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3830,(R (R Z7440 u46 46) u110 110),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4333 u27 27) u91 91),(R Z7642 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1121 86),(R Z5352 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2123 121),(R (R Z5808 u115 115) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6986,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4682 u124 124),(R Z7756 u111 111),(R u4 Z351 4)⟩,⟨(R u32 Z1406 32),(R (R Z5445 u27 27) u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2316 u46 46),Z6130,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3413,(R Z7127 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z583 68),(R Z4853 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1659,Z5533,Z1659,Z1659⟩,⟨Z2679,(R Z6482 u111 111),Z2679,Z2679⟩,⟨Z3689,(R (R Z7339 u46 46) u110 110),Z3689,Z3689⟩⟩,⟨⟨(R Z890 u22 22),Z5247,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1954,(R Z5706 u124 124),Z1954,Z1954⟩,⟨(R Z2880 u64 64),Z6781,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3873,Z7468,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4398,(R (R Z7674 u46 46) u110 110),(R u68 Z164 68)⟩,⟨Z1151,(R Z5372 u90 90),Z1151,Z1151⟩,⟨(R Z2183 u110 110),(R (R Z5834 u109 109) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3208 u110 110),(R (R Z7023 u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4776 u78 78) u109 109),(R (R (R Z7791 u46 46) u110 110) u111 111),(R u1 Z392 1)⟩,⟨Z1474,(R (R Z5462 u27 27) u91 91),Z1474,Z1474⟩,⟨Z2454,Z6226,Z2454,Z2454⟩,⟨Z3471,(R (R Z7159 u46 46) u110 110),Z3471,Z3471⟩⟩,⟨⟨Z655,(R (R (R Z4879 u78 78) u109 109) u120 120),Z655,Z655⟩,⟨Z1755,(R Z5555 u120 120),Z1755,Z1755⟩,⟨(R u53 Z2729 53),(R (R Z6586 u46 46) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,(R (R Z7384 u46 46) u110 110),Z3735,Z3735⟩⟩,⟨⟨(R u4 Z976 4),Z5268,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1986,(R Z5730 u109 109),Z1986,Z1986⟩,⟨(R u121 Z2932 121),Z6837,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3950,Z7501,Z3950,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4206,(R (R Z7562 u46 46) u110 110),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5303 u115 115) u120 120),Z1023,Z1023⟩,⟨Z2036,(R (R Z5763 u109 109) u115 115),Z2036,Z2036⟩,⟨(R u57 Z2952 57),Z6895,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z225,(R Z4538 u120 120),(R Z7704 u64 64),Z225⟩,⟨Z1189,(R (R Z5396 u90 90) u109 109),Z1189,Z1189⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨(R (R Z3314 u96 96) u120 120),Z7072,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z470,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z7821,Z470⟩,⟨Z1519,(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6338 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,(R (R Z7234 u46 46) u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z748 79),(R Z5196 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1827 4),Z5654,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R (R (R Z6690 u46 46) u110 110) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3786,Z7423,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4272 u90 90),(R Z7620 u111 111),(R u65 Z34 65)⟩,⟨(R u86 Z1105 86),(R (R (R (R Z5324 u27 27) u90 90) u91 91) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5791 u109 109) u115 115),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3037 121),Z6944,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4633 u109 109) u120 120),(R (R (R Z7727 u46 46) u110 110) u111 111),(R u79 Z321 79)⟩,⟨(R u121 Z1280 121),(R (R Z5416 u90 90) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,Z6042,Z2264,Z2264⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z554 4),(R Z4838 u78 78),(R (R Z7844 u46 46) u110 110),(R u4 Z554 4)⟩,⟨(R u32 Z1611 32),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2634,Z6422,Z2634,Z2634⟩,⟨Z3642,(R (R Z7261 u46 46) u110 110),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),(R (R Z5683 u109 109) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),Z6739,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3840,Z7444,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4339 u27 27) u91 91) u109 109),(R Z7649 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5357 u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2140,(R Z5815 u124 124),Z2140,Z2140⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6997 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4694 u115 115) u120 120),(R Z7760 u111 111),(R u68 Z365 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z5450 u27 27) u91 91) u120 120),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2321,(R (R Z6154 u46 46) u110 110),Z2321,Z2321⟩,⟨Z3420,(R Z7134 u111 111),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z590 68),(R Z4859 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1698 65),(R Z5539 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z6506,Z2684,Z2684⟩,⟨Z3696,Z7347,Z3696,Z3696⟩⟩,⟨⟨(R Z914 u90 90),Z5252,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1966,Z5716,Z1966,Z1966⟩,⟨(R u57 Z2916 57),(R Z6790 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3877,(R (R Z7475 u46 46) u110 110),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4420,(R Z7681 u64 64),(R u68 Z169 68)⟩,⟨Z1157,(R (R Z5378 u90 90) u120 120),Z1157,Z1157⟩,⟨(R Z2187 u110 110),(R Z5838 u115 115),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3233 u64 64),(R (R Z7032 u46 46) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4784 u27 27) u78 78) u90 90) u91 91),(R Z7796 u64 64),(R u65 Z415 65)⟩,⟨Z1481,(R (R Z5466 u27 27) u91 91),Z1481,Z1481⟩,⟨Z2472,Z6266,Z2472,Z2472⟩,⟨Z3489,(R (R Z7168 u46 46) u110 110),Z3489,Z3489⟩⟩,⟨⟨Z663,(R (R Z4884 u78 78) u115 115),Z663,Z663⟩,⟨Z1763,(R Z5559 u109 109),Z1763,Z1763⟩,⟨(R u53 Z2736 53),Z6634,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3741,(R (R (R Z7394 u46 46) u64 64) u110 110),Z3741,Z3741⟩⟩,⟨⟨(R u4 Z984 4),(R Z5277 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2004,(R Z5738 u115 115),Z2004,Z2004⟩,⟨(R u121 Z2936 121),(R (R Z6844 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z3984 u78 78),(R Z7511 u64 64),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4222 u109 109),(R (R Z7574 u46 46) u110 110),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),(R Z5309 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2044,Z5768,Z2044,Z2044⟩,⟨(R u57 Z2956 57),Z6902,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z251 u22 22),Z4566,Z7712,(R Z251 u22 22)⟩,⟨(R u32 Z1202 32),(R Z5401 u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2239,Z5974,Z2239,Z2239⟩,⟨Z3323,Z7076,Z3323,Z3323⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R (R Z7831 u64 64) u111 111),(R (R Z492 u78 78) u90 90)⟩,⟨(R u32 Z1555 32),(R (R (R Z5490 u27 27) u91 91) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,Z6350,Z2576,Z2576⟩,⟨Z3596,Z7238,Z3596,Z3596⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z5202 u90 90),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u4 Z1834 4),(R Z5660 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z6702 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3801,(R (R Z7430 u46 46) u110 110),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4290 u90 90),(R (R Z7631 u64 64) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1113 86),(R Z5330 u90 90),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2086 57),(R Z5795 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3072,(R (R Z6967 u46 46) u110 110),Z3072,Z3072⟩⟩,⟨⟨Z334,(R Z4642 u109 109),(R Z7732 u64 64),Z334⟩,⟨Z1300,(R (R Z5422 u27 27) u91 91),Z1300,Z1300⟩,⟨Z2272,(R (R Z6086 u46 46) u110 110),Z2272,Z2272⟩,⟨Z3378,(R (R Z7114 u46 46) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z561 4),(R Z4842 u78 78),(R (R (R Z7849 u46 46) u110 110) u111 111),(R u4 Z561 4)⟩,⟨(R u32 Z1618 32),Z5521,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2667,Z6442,Z2667,Z2667⟩,⟨Z3649,(R (R Z7288 u46 46) u110 110),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),Z5223,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z5694 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2821 53),(R (R Z6744 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3859,(R Z7450 u111 111),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4350 u27 27) u91 91) u115 115),(R (R Z7656 u46 46) u110 110),(R u4 Z153 4)⟩,⟨Z1129,(R Z5362 u90 90),Z1129,Z1129⟩,⟨(R Z2161 u46 46),(R (R Z5823 u109 109) u115 115),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7001,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4718 u120 120),(R Z7766 u111 111),(R u68 Z372 68)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z5454 u27 27) u91 91),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2406,Z6182,Z2406,Z2406⟩,⟨Z3427,(R (R Z7141 u46 46) u110 110),Z3427,Z3427⟩⟩,⟨⟨Z609,(R (R Z4865 u78 78) u124 124),Z609,Z609⟩,⟨Z1729,(R Z5543 u109 109),Z1729,Z1729⟩,⟨(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),Z6526,(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124)⟩,⟨Z3715,Z7353,Z3715,Z3715⟩⟩,⟨⟨Z944,Z5258,Z944,Z944⟩,⟨(R Z1974 u110 110),(R Z5721 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2921 57),Z6818,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3881,(R (R Z7479 u46 46) u110 110),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4482 u109 109),(R (R Z7686 u64 64) u111 111),(R u1 Z176 1)⟩,⟨Z1163,(R (R Z5382 u90 90) u109 109),Z1163,Z1163⟩,⟨Z2196,(R Z5855 u115 115),Z2196,Z2196⟩,⟨Z3242,Z7038,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4791 u78 78) u90 90) u109 109),(R Z7802 u64 64),(R u65 Z424 65)⟩,⟨Z1498,(R (R Z5471 u27 27) u91 91),Z1498,Z1498⟩,⟨Z2497,(R Z6282 u111 111),Z2497,Z2497⟩,⟨Z3498,(R Z7172 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4889 u78 78) u115 115),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1782,(R Z5564 u109 109),Z1782,Z1782⟩,⟨(R u117 Z2740 117),Z6654,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3758,Z7400,Z3758,Z3758⟩⟩,⟨⟨(R u4 Z990 4),(R Z5281 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2013,(R Z5749 u120 120),Z2013,Z2013⟩,⟨(R u121 Z2940 121),(R Z6853 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R (R Z3992 u27 27) u78 78) u91 91),Z7524,(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4242 u124 124),Z7586,(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5316 u27 27) u90 90) u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2052,(R Z5776 u124 124),Z2052,Z2052⟩,⟨(R (R Z2998 u90 90) u124 124),Z6910,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R Z276 u78 78),Z4598,Z7716,(R Z276 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5405 u90 90) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2243,Z5994,Z2243,Z2243⟩,⟨Z3339,(R Z7081 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4814 u78 78),(R Z7836 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨(R u79 Z1593 79),(R (R (R Z5494 u27 27) u91 91) u115 115),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2602,Z6377,Z2602,Z2602⟩,⟨Z3617,(R (R Z7244 u46 46) u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z5208 u27 27) u91 91),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1871,(R Z5668 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2787 117),Z6721,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3826,Z7434,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4314 u27 27) u91 91),Z7637,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1117 86),(R (R Z5336 u90 90) u120 120),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2102 57),(R Z5802 u115 115),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3077 u64 64),Z6980,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4666,(R Z7738 u111 111),(R u4 Z341 4)⟩,⟨Z1311,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1311,Z1311⟩,⟨(R Z2290 u100 100),Z6114,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3385,Z7119,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z574 68),(R Z4849 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5528 u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2673,Z6469,Z2673,Z2673⟩,⟨Z3677,(R (R Z7303 u46 46) u110 110),Z3677,Z3677⟩⟩,⟨⟨Z864,(R Z5230 u115 115),Z864,Z864⟩,⟨Z1947,(R (R Z5699 u115 115) u124 124),Z1947,Z1947⟩,⟨(R u117 Z2848 117),Z6751,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3863,(R (R Z7457 u46 46) u110 110),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4362 u27 27) u91 91),(R Z7666 u64 64),(R u4 Z158 4)⟩,⟨Z1135,(R Z5366 u90 90),Z1135,Z1135⟩,⟨Z2176,(R (R (R Z5829 u109 109) u115 115) u124 124),Z2176,Z2176⟩,⟨Z3199,Z7010,Z3199,Z3199⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4769 u27 27) u78 78) u91 91),(R Z7773 u111 111),(R u68 Z379 68)⟩,⟨Z1470,(R (R Z5458 u27 27) u91 91),Z1470,Z1470⟩,⟨Z2413,Z6210,Z2413,Z2413⟩,⟨Z3456,Z7150,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4871 u78 78) u115 115),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1738,Z5550,Z1738,Z1738⟩,⟨(R u53 Z2724 53),Z6546,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3725,Z7365,Z3725,Z3725⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5263 u115 115),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1978,(R Z5725 u109 109),Z1978,Z1978⟩,⟨(R u57 Z2928 57),(R Z6828 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3885,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4502 u124 124),Z7692,(R u65 Z206 65)⟩,⟨Z1175,(R (R Z5386 u90 90) u120 120),Z1175,Z1175⟩,⟨Z2212,(R Z5860 u124 124),Z2212,Z2212⟩,⟨(R Z3258 u111 111),(R Z7052 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4795 u78 78) u90 90) u120 120),(R Z7807 u64 64),(R u65 Z431 65)⟩,⟨(R u32 Z1503 32),(R (R (R Z5476 u27 27) u91 91) u115 115),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6298,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3540,Z7196,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z733 79),(R Z4893 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1802,Z5571,Z1802,Z1802⟩,⟨(R u117 Z2744 117),Z6666,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3762,Z7409,Z3762,Z3762⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5287 u109 109) u115 115),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2025 u111 111),Z5754,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z6870 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4027 u78 78),(R Z7530 u64 64),(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30224 ok30224)
