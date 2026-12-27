import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s9543 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1007675) (lf 140748226986004) (lf 1204357)) (node (lf 118207768879251) (lf 3359091) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548474) (lf 86866653331484) (lf 1548474) (lf 1548474)) (node (lf 68725987057749) (lf 837765193840148526) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1187975) (lf 3547567) (lf 114361827065936) (lf 1187975)) (node (lf 52228882882575) (lf 3441023) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436416071) (lf 102259682131996) (lf 5436416071) (lf 5436416071)) (node (lf 53332690051153) (lf 6443139124) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1155085) (lf 3309881) (lf 140750106165284) (lf 1155085)) (node (lf 3825541159) (lf 95666437521454) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784583) (lf 117654187327516) (lf 52232238784583) (lf 52232238784583)) (node (lf 909421) (lf 102261024456762) (lf 909421) (lf 909421))) (node (node (lf 10805715085) (lf 3211609) (lf 114361826508880) (lf 10805715085)) (node (lf 97318457376912) (lf 102263507877946) (lf 97318457376912) (lf 97318457376912)) (node (lf 12544200348022960848916) (lf 1144001175226859550) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7449927759) (lf 117656066457686) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1155205) (lf 208915598770268) (lf 882786896999645204) (lf 1155205)) (node (lf 3825410071) (lf 3187075) (lf 3825410071) (lf 3825410071)) (node (lf 105015844126878) (lf 1144001175226662940) (lf 105015844126878) (lf 105015844126878)) (node (lf 68725718556749) (lf 95665833754670) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1187973) (lf 3195157) (lf 107764891516996) (lf 1187973)) (node (lf 12819095703) (lf 9060139036) (lf 12819095703) (lf 12819095703)) (node (lf 7047159881) (lf 102262903357468) (lf 7047159881) (lf 7047159881)) (node (lf 1585320401457348688) (lf 139646433230900) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 783713206245908614) (lf 3473723) (lf 140750240481328) (lf 783713206245908614)) (node (lf 11879653543) (lf 8926117940) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 8322318364) (lf 53331750412365) (lf 53331750412365)) (node (lf 909355) (lf 102262903521338) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 3375457) (lf 17181409374) (lf 14027202705)) (node (lf 31339638464533) (lf 8926298196) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 837756398552432670) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657385143260282928) (lf 140748226920460) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 122887) (lf 1720444884832075870) (lf 140750106050582) (lf 122887)) (node (lf 14563877013) (lf 3416479) (lf 14563877013) (lf 14563877013)) (node (lf 2621496) (lf 95662746484764) (lf 2621496) (lf 2621496)) (node (lf 53332690001999) (lf 6442893364) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1253521) (lf 3277079) (lf 972891879459455056) (lf 1253521)) (node (lf 10805821592) (lf 126452897726492) (lf 10805821592) (lf 10805821592)) (node (lf 14564270277) (lf 6443073564) (lf 14564270277) (lf 14564270277)) (node (lf 13134568226422340206660) (lf 102261024309302) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1140973581) (lf 3408193) (lf 882806688208945208) (lf 1140973581)) (node (lf 97318390243469) (lf 8926494772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712328) (lf 86865042898974) (lf 1712328) (lf 1712328)) (node (lf 893005) (lf 102261293056058) (lf 893005) (lf 893005))) (node (node (lf 46732801187861) (lf 3514795) (lf 936857580453101638) (lf 46732801187861)) (node (lf 11437512781245968695334) (lf 126452763508832) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 118761685827734) (lf 86869740716062) (lf 118761685827734) (lf 118761685827734)) (node (lf 8523800631) (lf 140746884349964) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1237127) (lf 2089150) (lf 96767761416240) (lf 1237127)) (node (lf 12483543186) (lf 3539325) (lf 12483543186) (lf 12483543186)) (node (lf 13423386756) (lf 102258474139676) (lf 13423386756) (lf 13423386756)) (node (lf 53332689936415) (lf 6443073588) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 1646745) (lf 3457327) (lf 118757993988184) (lf 1646745)) (node (lf 1351717) (lf 86870478929950) (lf 1351717) (lf 1351717)) (node (lf 51132727140365) (lf 139646433083420) (lf 51132727140365) (lf 51132727140365)) (node (lf 15503769766) (lf 1144031961552699446) (lf 15503769766) (lf 15503769766))) (node (node (lf 9731956877) (lf 3457357) (lf 114361961513040) (lf 9731956877)) (node (lf 104465350049934) (lf 8926167094) (lf 104465350049934) (lf 104465350049934)) (node (lf 5839167571) (lf 1144001175226843166) (lf 5839167571) (lf 5839167571)) (node (lf 8389500973) (lf 8322285644) (lf 8389500973) (lf 8389500973))) (node (node (lf 10201768068) (lf 3285391) (lf 10201768068) (lf 10201768068)) (node (lf 12416516248) (lf 783713199668314140) (lf 12416516248) (lf 12416516248)) (node (lf 12691760790363645214744) (lf 1144001175227432990) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2105529) (lf 140750105985038) (lf 2105529) (lf 2105529))))) (node (node (node (node (lf 1204359) (lf 208915598884972) (lf 1153018271562596372) (lf 1204359)) (node (lf 711652314142883974) (lf 3424627) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551866543) (lf 86867055984668) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555767837) (lf 837765194645454894) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 1253511) (lf 3383707) (lf 12617777244) (lf 1253511)) (node (lf 10805829783) (lf 3473791) (lf 10805829783) (lf 10805829783)) (node (lf 5436416069) (lf 102259816349724) (lf 5436416069) (lf 5436416069)) (node (lf 53332690018385) (lf 117654187327540) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 94567664820356) (lf 3359035) (lf 140750106181670) (lf 94567664820356)) (node (lf 3825606697) (lf 95666437537838) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 126450683084828) (lf 44535523106831) (lf 44535523106831)) (node (lf 893027) (lf 102262903504954) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 3277145) (lf 114361826525264) (lf 14026940557)) (node (lf 3691421747) (lf 8926494796) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 837756397210255390) (lf 1761367) (lf 1761367)) (node (lf 7449927727) (lf 1144031961553010774) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1220741) (lf 2089087) (lf 792721505414152214) (lf 1220741)) (node (lf 5972893719) (lf 3219847) (lf 5972893719) (lf 5972893719)) (node (lf 139650796044446) (lf 95661135872028) (lf 139650796044446) (lf 139650796044446)) (node (lf 51132995575837) (lf 95665833803822) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 1253509) (lf 3162391) (lf 118760007794776) (lf 1253509)) (node (lf 855771900802154638) (lf 102263641554972) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490512069) (lf 1144016568389681180) (lf 13490512069) (lf 13490512069)) (node (lf 827491) (lf 139646433460276) (lf 827491) (lf 827491))) (node (node (lf 86871083442310) (lf 3506491) (lf 1153029268558086192) (lf 86871083442310)) (node (lf 11879653541) (lf 8926167092) (lf 11879653541) (lf 11879653541)) (node (lf 5436465229) (lf 139646433263644) (lf 5436465229) (lf 5436465229)) (node (lf 811051) (lf 102261024522298) (lf 811051) (lf 811051))) (node (node (lf 1543675923) (lf 3408225) (lf 140753059151976) (lf 1543675923)) (node (lf 1387139475112869924) (lf 8926494804) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441649815) (lf 837756398820868126) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 140750105968652) (lf 974931) (lf 974931)))) (node (node (node (lf 188423) (lf 14093884496544902529118) (lf 104465417109552) (lf 188423)) (node (lf 12416458905) (lf 3441021) (lf 12416458905) (lf 12416458905)) (node (lf 2621488) (lf 95663954444316) (lf 2621488) (lf 2621488)) (node (lf 69825498701911) (lf 102259816349748) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1384593) (lf 3293463) (lf 114359947460688) (lf 1384593)) (node (lf 10805821584) (lf 9060712476) (lf 10805821584) (lf 10805821584)) (node (lf 15638012101) (lf 8322121756) (lf 15638012101) (lf 15638012101)) (node (lf 13134568224772871192612) (lf 139646433083446) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 3288473615) (lf 3473729) (lf 8560172056890246201400) (lf 3288473615)) (node (lf 846773498580074636) (lf 139646903238708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712272) (lf 86866653511710) (lf 1712272) (lf 1712272)) (node (lf 8389501029) (lf 102262903668794) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980732527781374738436) (lf 3424613) (lf 114355518275664) (lf 83418980732527781374738436)) (node (lf 3825655861) (lf 8926494820) (lf 3825655861) (lf 3825655861)) (node (lf 14430027926) (lf 86869740781598) (lf 14430027926) (lf 14430027926)) (node (lf 7986798679) (lf 792721504877281294) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1368199) (lf 2105598) (lf 96767761432624) (lf 1368199)) (node (lf 51129237020685) (lf 3359103) (lf 51129237020685) (lf 51129237020685)) (node (lf 13423386756) (lf 5234933788) (lf 13423386756) (lf 13423386756)) (node (lf 69825498701855) (lf 139646433067060) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1646761) (lf 3375413) (lf 10738188380) (lf 1646761)) (node (lf 1368103) (lf 963857190736281630) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 6443139100) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 8322285622) (lf 1908841) (lf 1908841))) (node (node (lf 10805715087) (lf 3424597) (lf 17181425852) (lf 10805715087)) (node (lf 1450033) (lf 8926298166) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 86867056181278) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040495) (lf 139646433460302) (lf 1040495) (lf 1040495))) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414197357163462698) (lf 86864908501020) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 12691792317210438467608) (lf 95663954493486) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15638143161) (lf 103364831641620) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 172037) (lf 208915598884956) (lf 8560117993903508357140) (lf 172037)) (node (lf 963857191810515078) (lf 3252619) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140200551866527) (lf 86867861291036) (lf 140200551866527) (lf 140200551866527)) (node (lf 68725987057741) (lf 837765196524503086) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 1384583) (lf 3260681) (lf 12617777246) (lf 1384583)) (node (lf 10805829775) (lf 86870478536732) (lf 10805829775) (lf 10805829775)) (node (lf 5973286981) (lf 102260219002908) (lf 5973286981) (lf 5973286981)) (node (lf 53332555800657) (lf 1144031961552699444) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9664831620) (lf 3391803) (lf 855785096081768496) (lf 9664831620)) (node (lf 7046832169) (lf 95666438111278) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 8322285596) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007725) (lf 1144016568389828666) (lf 1007725) (lf 1007725))) (node (node (lf 11879587985) (lf 3342681) (lf 140751448539216) (lf 11879587985)) (node (lf 3959857203) (lf 117656804573262) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 837756397344473118) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523735119) (lf 139646433460320) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1351813) (lf 14093884496544902529118) (lf 103364831658006) (lf 1351813)) (node (lf 10805780631) (lf 3375485) (lf 10805780631) (lf 10805780631)) (node (lf 21475295280) (lf 837765192095219740) (lf 21475295280) (lf 21475295280)) (node (lf 68725718556701) (lf 963865986091106350) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1384581) (lf 3211543) (lf 17181425824) (lf 1384581)) (node (lf 88521290481808) (lf 8926167068) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270279) (lf 5235114012) (lf 14564270279) (lf 14564270279)) (node (lf 843875) (lf 102259682132022) (lf 843875) (lf 843875))) (node (node (lf 95668115988614) (lf 3350935) (lf 936845485690978352) (lf 95668115988614)) (node (lf 12416589993) (lf 8926265396) (lf 12416589993) (lf 12416589993)) (node (lf 6510223439) (lf 139646433460252) (lf 6510223439) (lf 6510223439)) (node (lf 893029) (lf 963872581281824826) (lf 893029) (lf 893029))) (node (node (lf 1220755) (lf 3440993) (lf 1153035866970128452) (lf 1220755)) (node (lf 1387139475112869908) (lf 139646903238740) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14497276102) (lf 837756400431480862) (lf 14497276102) (lf 14497276102)) (node (lf 13651140118577370775602) (lf 1153029266142167052) (lf 13651140118577370775602) (lf 13651140118577370775602)))) (node (node (node (lf 581639) (lf 2097407) (lf 936845490254381104) (lf 581639)) (node (lf 14563942553) (lf 3473789) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 95665833492508) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 102261024309300) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1646737) (lf 3326231) (lf 114359947477072) (lf 1646737)) (node (lf 88521290481808) (lf 139646903238684) (lf 88521290481808) (lf 88521290481808)) (node (lf 51132727140421) (lf 6443089948) (lf 51132727140421) (lf 51132727140421)) (node (lf 108203214782563297027211302) (lf 6443139126) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3522881) (lf 936849883737489464) (lf 5435957263)) (node (lf 1433647) (lf 8926101558) (lf 1433647) (lf 1433647)) (node (lf 14027391120) (lf 86867861471262) (lf 14027391120) (lf 14027391120)) (node (lf 7315693645) (lf 117653516173388) (lf 7315693645) (lf 7315693645))) (node (node (lf 83418980840614172431630340) (lf 3457381) (lf 140751447752784) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 139646903238780) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 1144001175227105310) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 103364831592462) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1630343) (lf 3416479) (lf 140749300826160) (lf 1630343)) (node (lf 156136825397268) (lf 3383707) (lf 156136825397268) (lf 156136825397268)) (node (lf 56630687948871) (lf 6442893340) (lf 56630687948871) (lf 56630687948871)) (node (lf 52232641437727) (lf 6443089972) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 7379454317793767374980) (lf 3424565) (lf 17181179996) (lf 7379454317793767374980)) (node (lf 56628540203047) (lf 1035914784774340638) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285802504260) (lf 8322187292) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7047274597) (lf 139646433230902) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879456911) (lf 3490133) (lf 140750643232836) (lf 11879456911)) (node (lf 401455) (lf 8926494774) (lf 401455) (lf 401455)) (node (lf 51132995510293) (lf 86867861487646) (lf 51132995510293) (lf 51132995510293)) (node (lf 909391) (lf 8322285652) (lf 909391) (lf 909391))) (node (node (lf 84023517438318590189256710) (lf 3457393) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 172631513325618) (lf 86865042718748) (lf 172631513325618) (lf 172631513325618)) (node (lf 119311374549144) (lf 95663954509870) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 104464343269396) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 565253) (lf 1711436586065690716) (lf 140750106034196) (lf 565253)) (node (lf 1677910037) (lf 3449251) (lf 1677910037) (lf 1677910037)) (node (lf 140200551768223) (lf 86869740339228) (lf 140200551768223) (lf 140200551768223)) (node (lf 68725987057693) (lf 95662746730542) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1646727) (lf 3244303) (lf 17181409440) (lf 1646727)) (node (lf 12819112095) (lf 8925921308) (lf 12819112095) (lf 12819112095)) (node (lf 7047094345) (lf 102261024309276) (lf 7047094345) (lf 7047094345)) (node (lf 1585320401457348696) (lf 8322285620) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81605370651179753903570950) (lf 3440955) (lf 140750106263600) (lf 81605370651179753903570950)) (node (lf 7046897705) (lf 8925921332) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 139646433230876) (lf 1712209) (lf 1712209)) (node (lf 892971) (lf 102261024473146) (lf 892971) (lf 892971))) (node (node (lf 14027071633) (lf 3318163) (lf 140751985410136) (lf 14027071633)) (node (lf 3959873587) (lf 9060483150) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 837756397747126302) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657385143260479536) (lf 103364831576076) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 1613957) (lf 1720444884832141422) (lf 87970997321750) (lf 1613957)) (node (lf 10805780629) (lf 3391869) (lf 10805780629) (lf 10805780629)) (node (lf 21475295280) (lf 95662612267036) (lf 21475295280) (lf 21475295280)) (node (lf 68725718491165) (lf 95665833902126) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 1646725) (lf 3227927) (lf 108862389338182) (lf 1646725)) (node (lf 88521290481808) (lf 126452763508764) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399365) (lf 5637767196) (lf 14027399365) (lf 14027399365)) (node (lf 57731139018789) (lf 102259816349750) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187857) (lf 3375425) (lf 140750106329144) (lf 1187857)) (node (lf 3959808043) (lf 126452763508788) (lf 3959808043) (lf 3959808043)) (node (lf 6510223437) (lf 6862972508620426952734) (lf 6510223437) (lf 6510223437)) (node (lf 1024109) (lf 963872583160873018) (lf 1024109) (lf 1024109))) (node (node (lf 1237139) (lf 3490145) (lf 140750642446404) (lf 1237139)) (node (lf 31339772698647) (lf 117656804655190) (lf 31339772698647) (lf 31339772698647)) (node (lf 14497276054) (lf 86867056361502) (lf 14497276054) (lf 14497276054)) (node (lf 8523800663) (lf 1153035863212032012) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1171591) (lf 17181958334) (lf 972874287273410608) (lf 1171591)) (node (lf 1532063) (lf 3506557) (lf 1532063) (lf 1532063)) (node (lf 55531042086981) (lf 5100699676) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701903) (lf 5235114036) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1384601) (lf 3490077) (lf 118757993971800) (lf 1384601)) (node (lf 10805772432) (lf 139647037456412) (lf 10805772432) (lf 10805772432)) (node (lf 44535388872717) (lf 8322138140) (lf 44535388872717) (lf 44535388872717)) (node (lf 15571148966) (lf 117654187327542) (lf 15571148966) (lf 15571148966))) (node (node (lf 5436219409) (lf 3260743) (lf 1044936275599786040) (lf 5436219409)) (node (lf 11142328842871013457958) (lf 9060335670) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14027391120) (lf 86869740519454) (lf 14027391120) (lf 14027391120)) (node (lf 8389501005) (lf 6443139148) (lf 8389501005) (lf 8389501005))) (node (node (lf 10000416900) (lf 3408231) (lf 10000416900) (lf 10000416900)) (node (lf 11511025036863824265240) (lf 774706000279355420) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 86869740879902) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2105561) (lf 87970460450830) (lf 2105561) (lf 2105561)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 12752224416) (lf 79791760605869320014184452)) (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 139646432886812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690051161) (lf 139646433083444) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1006739467) (lf 3424567) (lf 1153018272636338212) (lf 1006739467)) (node (lf 1384489) (lf 86870345089054) (lf 1384489) (lf 1384489)) (node (lf 12249124504285802504204) (lf 139646433132572) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 128108541313192) (lf 102259816497210) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14026940559) (lf 3178841) (lf 140750777450566) (lf 14026940559)) (node (lf 401453) (lf 139646903238710) (lf 401453) (lf 401453)) (node (lf 12544200349672429731860) (lf 86869740535838) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 909359) (lf 139646433460308) (lf 909359) (lf 909359))) (node (node (lf 84023517546404981246148614) (lf 3482023) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819341499) (lf 86866519113756) (lf 12819341499) (lf 12819341499)) (node (lf 53332555767885) (lf 837765193437495342) (lf 53332555767885) (lf 53332555767885)) (node (lf 1040507) (lf 87970863087636) (lf 1040507) (lf 1040507))))))
set_option maxRecDepth 524288 in
private def p9543 : Prog := (q (q (ReplayFast.packedGroup 6 0xbc014800d005a003c070815d087d003e06e80f0801703c406e815d017600bc014800b001a003c01680e108060b44074810f04a60bcc13281cd035e01fa0aec20b043503c601782c5017702ec078818904d503c605d80f1039e08140e0828d05b202cc14082db03d6045c0b082a681e30b1c13e82ca805f00bc07881d3005e0be414680b30016003c1318117031210240d98249005600b410780f9058e03a422840f1849202ee143828d0166083c16a407f83b6079a017c2d1005e098c16e81d3049207c414082a3054209d411f80f1017606dc03f82e2805f074c0158029001600b401781bf02ba0b3c157807104260bc20aec2d104c6074c015802d01f2002c00782dd037a03cc22b815d08a5098e179824904c60a1a0e9c1d305d109ae0c782ac83a709ac0e982ea84d70a340598249041e0b62131c28d0166083c16d4249841a092c000829d0131084e05b818307fd083615a82ed05ea06341698205052608f413841f583e20c62030c06103e902b604980ac83e703fc08041e38126084a04dc40101360fa20f0c20d040d03c60f880f082e7006400e8172835b007413140bd817a06b413b824508fd035e0f180d6835b07cc0d641b385f209cc0d940d788fe02f412480d6835b07840d6425d80e20fea0d7c44b035e10fa0f6c28d016607b20bfc18302fe0cca0e1c1cd0312045c12e82f8837706ec0e1425d85360972031c1f100c508e611c826a850702c421941bb8506072a03fc1bb00fd071e07981c6827b0a5412c8149027907160e2820483d305340f441d1829e07440f4430d829e0e5a0ffc19703fd018e073806284fb06240e0410d83b60432106c27d052507060ed81c083cb0794106420384060e6217cc1890385080e0a5839c836b0f640c5834480c7018c0da41fd831a081201dc46708ba056c2034035806a00ea0d5c46907f20284208415982b206aa0fac0950169072e06e81df03d106ae0fe80e703ea06ac0e5820285bf045c09e427184f20b7a0dcc01b003a06e212ec14b027902b605380ac844b089413280d703ce02ec138411982620462088c11104cd093e1fa840d0142109211dc09b0845072620d840b01420fca0aec15d080906d6101828d02a607c40da81c9061d07060e781c0821b073c086420f83b6083a111c08b049d047e043811e84130824186408f811e01e207dc0dd01f5071e06e847d050d070612e820e821b088c10740fb821a04aa031c1c1038e03ea021c0630085017602e80488283019c24040ed81ca04ac11d80ec82470a0c0f44115806e0cec0c48330806f063c0c683d6802b048c08a8141002900ce01b8032800f001c091801e84c704b401e4133803e098c0bd403f82660462008c03f00a2004200ac1690029002600480610079092e083821881fb03f404e8237049508ee0a9823a806700cc05b407b832a01ec2074209862608241888313012e0be40cc8151070f02c421a430f8446091a104c14f061d02060c0820880b302040b7404580b20112127c15b008f01ac023406980d2055a018c037006100e60338155007202da088c153049e0442148c14d029e0e1a032c06501c200dc05b403b80760382128c25504a20a1e0e7820281f7091c23b80fa81d7038c07980ea850b06041024091812201e20afc17500e205640af427f845208b213ec23d01d909e607980e304db01c407641b383aa06ca018c03101c1069e13681a68367045c0d94271837606da133c0e701f902360468082821703fc085425d853e08e610e8206844708e4101416180e20584103825d052d080610181c5844603f203fc1d500fd070e0eb8206836301bc041407f822e01fa0d5c1c5038504ae100812a823f004c23d40cd819a099a03fc1ab036101f6009807e80eb004c03e4047800a01d2008c011008d01ce0028072802b005408f425784f2095a117c285045d0976138825c846f09c411b426584fe09f211ec2870479096e143825a849b093413241ff83fe0a4207dc20101f503f610080fc840f07f410341b3835606ca042c01901090116004804480ef002c03b404d802e0132024c0170091020e00c80828233003c08c447983fa11e2025c0170095046e007811a8097017c0254481812a02da0e9c1d3040707f410144418882101c074844e88ff033c0da420583fa0812095c0cf025511f614c8221021d0436145810c81e3038c07980f084930894124428b82a6093a13ac27f04e909ce139828705250a2612f822b851208aa133c09304cd059e0b382e484530a2c114447b80d601f211fc287047d0a3e04a826780ca00f2121c1870351088e0a9828c836b080412141ad835a06d200fc223003d09061338240843b0874147429d82060862108c1ff04210a460f2821084df044c128c28f0522094210fc21f04dd0216037808483db076c0f6420f83fe07c4107429b852a096613f825885070a3c148827a8503076c123c1ff041d08e611c829a836b04740da424381ce03ea106c1ff041908e614e828c844b09fc11c422384f20892109c065016d01e600580788087002402141ed83fe07c410941cb851a088c121828101f6072c0f641c38386071c0f680fb05060a1c1234153853a090a0a8c151006a054a12ac0f302210886110825488f307641014477853e091614882448257039407d411b8256046a059c29d053502c605880310165) (q (ReplayFast.packedGroup 6 0xf419d402f8312035c0174041866e054419a818500820ce408984730336002404b832300c60c6a020c11302a20cd401ec185016a00be054824b0505009e143828d016600960ed8211041e0c6c0cb831c804706140a78269035100860a8824b0042008c0128149070d0096010802304960db40cc83c880470f4c010c021078e03040e183d080430084125802303320ebc1288392804706141b28367022e03ba010c18503ae053c07d401d86fe0e0c1c0814d01520e141428297043e02f401c834e80130bf41838009061200840f6801c804300241848301032e028a00ec2ff03ae081c0c280a28013002417b830708f20a5413280a303b2037c067830080130c1c17d801d05fa071c004401d860e0bec08080a3039e0a1c14a82930532096411e822105fa03cc075810f0172036c069804105fe04e40c2813e80130a7405440038006002200dc0030199006600180ba802f000c01e400d883601dc20a400382e6005c001801b001a00e4001400d8106005c00682b8802f007400c802f02e2027c0118021004e02bc0aa80250092005c1774049833a065417340258042009c0aa8023013e02bc00e8019005e05c4012402f82e6008c013817c804b007400c842f081e10e40178166803703b40514017813e006400682d700f60b92006c1b9003a003415e81730576064408e814d08e100360cc804880070acc1548003021a0ada001c1b90562008c01080b7000602a406e80170556003415440178042009401180b70006038400b80190036041409d401b8046008405b84128007006c00b80d90006026400b8019015503be0eb813d0101033e0ee81e8814f062c20b40a386ee0d74060830503fa0a4c11e827906a9023620e80b1083a029c224406f80de028c0464047808e047a060c3a107ba0a1c14c822104aa0ed205ec199048502a6104830b01ce0c54034c1cf040100d601a806880f3039403880fc808b011403c824e8113022406080ee8107009c010815680f301bc04c404784fe011a01cc039015201e4051808280f302a403c8106815301e40bd842700f302a410d40778346105a02cc07900ee024402c40a9817a02a410c40bd807207dc0b7408380c205ba01cc15f010600e40a880f7084100e6053803901ee1162041c0bd0106025c080824b01e2061c06740f182220f3c078838c822305440958463032204441e4412b82920534088c0f10711033e0418097020202f4102828d02a6025c0a884610016092c0958290810702f4067808307560e941cd839f032205fa041c0cf017a020c1f18187040a0a6411082550771020e05e81110322020c0c380cf040a0a6411082550765044604b81108107033c05e808303220f6a041c0cf017a020c1ef41118202086c23440cf812e033a083c0a708b5033e08080bd0436054423280cf032611a207cc0f30221020e0c1808302ea03e2067c14d029e0f5205ec09701da033c193818101da0cd41a0834304960c4c05e831c819f03b419381810286041c18980cf0689050e10c818081db025c0c0814307a60e9c1dd83dd00e2092c1c780f301d9050e0ac839507620f2c0e78143031a01c407981e082b3067c1d183a102b20e420cfc24b050e0a340a9819f034b09441be418183020d140c0831d030204341a34181812e06020b2c46708220594234419f88fe04ac1c8418f81ce0e420c0c18107ca0ef412883a8830306041e683d303b607bc123829f043a063c102418183020f840f78281053e091413383ba8303073c0ed8181061d062e20c819f0835045608a818a8343061c0c1838a830307bc0f883b6805b00b40c0411786ce0dac08b8362831f063c1e0418b836a0f720c0c4370876068c219402d830200b2062c0c5003d00b601684388303067c0d0843082930f240a483c282ff075c0c2814901f5048e0e78123040904d604f80b0801b0374006409b826a026a023c087008d01f6043807c81370c1c182818106050186048815f013601840fb817b83e610b204dc15102be07dc058809a82330374226409b8232026a09ac13506e2062c1b9416183ee08520afc097020104ee0e482a4826b063c0c6836e813710f409a809b065e01fc198413985fe053c182413787ce08ec1fd41138226053c0a6832c81e3037407840f78406053418640d982060362077c0ef01ed02ae08380aa80fb01ac03e4135827604dc1f8813507d904de09b813908dd04ee23683ef027611d20aec12f02ad052e04a817c8287039407183b082270cc40a583348017002c1e0814d077d03ee11c81a881f3096c0d3408b811605ec144800e819f033c0ef80dd039e089414a828681e3044c145812a81d3073c06e826f040d035e0a580b4800300040d640cd80020a3a05dc001019900f6000803c816b075c0dd40a183aa0b7a041c18302bd01fe0c0817e809300bc0118021016900be00e8017086a0fdc0a1842e805b069421a402b86d20d8c0c2836c8053065c0f2400f811601d2005c14f02960f1a000c00100160832000c02f0002003c16282870532088412a82c280030374007802f005600a401680e100fe0b1400080f905ba03cc222810501f60b82000c07f005e0afc0148049000101fe1378286801f00bc16082d1039e0b24166814d039609ec10e82850595000601680e10056000405a83f308360284041840a801b033c06b400b8016) (ReplayFast.packedGroup 5 0x2cc004809d003209540ff835280330d6c0388350802f00e4005c005039e002c00180e50401005605884228017009400a832b0652002c0a78016802b07d400a828d016600a41914015864a0ca417c8013875a002c1e2810d0785002e00580390641002e00583c70182004c1e983c10312035a005c015001600640cc802b06da0d8c06b801080330f241df80178022061405a401582a2002c1c3401387820046010801c801f093c051400784360404000400580460cca001c023062d00062138003000a0fe4029844700a20fac02a8465009e000402084110092101c0b281ab008603440f1803f0882011a002c0a50161000e0008467000e000c02c846480070014000846700821044024840700d6021c0b281ab001e109c11a8067007e09340018178800b0004233800708d2068c232804b0002119c00384690346119402f8427008205942088049080e01ac04380050026027c007822d046208a4001801f002200ec01c8072802304bc05f80110126005a003c0010082059400380030002119c02084110092101c035808b084e01040d5805b015a116a003c0030002119c02084110092101c0438005002604cc227800108ce01042088049080e021c008845d007605dc12f8261045608a403e80f50445000e0008467024a04a40014001884e04d40308041082201242038001026204b422f8007023e05a4234400788ba119402084110462095c00a846880030184232804108220124203806b010e001400984270296058c03a82330462090400c844f000e0224221803d011a015c061801f0242117c0198000803301042088049080e021c0028013003207ec046846b00ae049c0624007808210440248407010e0014009844f0882006c04680570186007c00381270007000c22e40618282109a02cc1a308d101260478426808301bc213403f82ba00ea008c44f018e000e01f846a800304b40a5816b0822058c04a8469000600041f5806700b611941fc81ab028a0044113822f023e0244203401b8196006a01ec0c9003500be08a802f007a030401280b10082016402480ff04ba03a41d340498182107c030816d023610a41fe815b08550106017803d01aa042410c403d807a01041c7829d07a5010601e8041053a00841e04041834a0dea01ec03d039e0094060818d00f2063c100403d877603e41d3402f807200961988023805e00f4012802302260a8c14f8259043a0be4020807f0689010605083488047010419e80250046065c06040238166008c060403d80820d3419f81c3069500be089802f067a05441a2807f02c20d14141824b005a02a40328118805f01040898151005e))) (q (ReplayFast.packedGroup 3 0x9940ef80dd03a2004a008c0110025003e004800f01ce026c0e2400f86a20394034800986e60d7c00e81f105020d5c07980e3054208f413680088003086c000400d8432003408180a901fe041400a81a1006e0e3a006c097001a0354032803100ba086407f81b1006a003c0b0802c801b0374006809f0162007c006809f01aa01340e4401f801a027c00f80b103ee0084053802e8043027c042400d803e008404b80a303be00240c380b1024607dc0a3800c8043082c04b801c803f085c07f8000803b0de41af83710146026c0a78151042a07e422a80f306ad006e13c80088033028c04d82050532088414b8237051a) (q (ReplayFast.packedGroup 2 0x2c40024001800e0002002c10b0859000e00281cf004a0024013833f01020a64110800304aa0c7a003c00d000d0026006800a800f005c0588101002e001c0228101001604dc00b806d0131001e0048007001a003c1ac8287052608f41b0801b06e9003e00c8008800f001c0078011014600240078287052a) (ReplayFast.packedGroup 0 0x6001c10d80010072))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9543 : (runProg 5 (evenMask 217) (s9543,get4 s9543 0) p9543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h16 h30 h31 h32 h56 h64 h78 h91 h96 h102 h109 h111 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u110 := (R (R (R (R (R Z2400 u78 78) u102 102) u106 106) u112 112) u126 126)
  have u101 := (R (R (R (R u109 (R Z2342 u105 105) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2344 u105 105) 109) u110 110) u111 111) u125 125)
  have u119 := (R u117 (R u101 Z2744 101) 117)
  have u85 := (R u117 (R u101 Z2751 101) 117)
  have u69 := (R u101 (R u77 (R u65 Z219 65) 77) 101)
  have u13 := (R u77 Z599 77)
  have u37 := (R u101 Z1871 101)
  have u103 := (R u117 (R u109 (R u101 Z1911 101) 109) 117)
  have u97 := (R u117 (R u109 (R u101 Z1914 101) 109) 117)
  have good : Claims4 f s9543 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u53 Z3123 53) 57),(R (R Z7081 u16 16) u64 64),(R u65 Z21 65)⟩,⟨Z523,Z3833,Z523,Z523⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R Z4740 u78 78) u103 103),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨Z2360,(R Z5225 u106 106),Z2360,Z2360⟩⟩,⟨⟨(R u68 Z160 68),Z3339,(R (R Z7447 u16 16) u30 30),(R u68 Z160 68)⟩,⟨Z723,Z3883,Z723,Z723⟩,⟨(R u4 Z1825 4),(R (R Z4814 u78 78) u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2456,(R (R (R Z5375 u90 90) u106 106) u112 112),Z2456,Z2456⟩⟩,⟨⟨Z228,Z3586,(R (R Z7530 u30 30) u64 64),Z228⟩,⟨(R u4 Z978 4),(R Z4190 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1982,(R (R Z4869 u78 78) u112 112),Z1982,Z1982⟩,⟨(R u53 Z2721 53),(R (R Z5525 u102 102) u112 112),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3726,(R (R Z7755 u30 30) u110 110),(R u68 Z371 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4414 u126 126),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2161 u58 58),(R Z4965 u91 91),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u53 Z2818 53),(R (R Z5800 u112 112) u126 126),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z7148 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z554 4),Z3866,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z4750 u78 78),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2365,(R (R Z5266 u103 103) u126 126),Z2365,Z2365⟩⟩,⟨⟨(R u68 Z164 68),Z3413,(R (R Z7453 u16 16) u31 31),(R u68 Z164 68)⟩,⟨(R u77 Z743 77),(R (R Z3992 u78 78) u91 91),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u4 Z1838 4),(R (R Z4824 u78 78) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5402 u90 90) u112 112),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩⟩,⟨⟨(R Z328 u69 69),Z3594,(R (R Z7659 u31 31) u64 64),(R Z328 u69 69)⟩,⟨(R u68 Z1002 68),(R (R Z4270 u90 90) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R (R (R Z4892 u78 78) u114 114) u126 126),Z2032,Z2032⟩,⟨(R u53 Z2729 53),(R (R Z5540 u103 103) u126 126),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3758,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u68 Z379 68)⟩,⟨Z1302,(R (R Z4566 u106 106) u114 114),Z1302,Z1302⟩,⟨Z2207,(R Z4972 u112 112),Z2207,Z2207⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z6792 u16 16) u64 64),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3235 u31 31) u64 64),(R (R Z7256 u30 30) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z587 68),Z3875,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z4773 u78 78) u103 103),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨Z2406,(R (R (R Z5320 u90 90) u91 91) u112 112),Z2406,Z2406⟩⟩,⟨⟨(R u68 Z168 68),Z3427,(R Z7474 u16 16),(R u68 Z168 68)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4032 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1859 68),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2581 u58 58),(R (R Z5424 u91 91) u112 112),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u4 Z335 4),Z3615,(R Z7708 u110 110),(R u4 Z335 4)⟩,⟨Z1114,(R (R Z4306 u90 90) u126 126),Z1114,Z1114⟩,⟨(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R Z4937 u90 90) u91 91),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z5566 u112 112) u114 114),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z459,Z3763,(R Z7820 u111 111),Z459⟩,⟨(R Z1363 u31 31),(R Z4654 u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z5000 u102 102) u126 126),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3012 57),(R (R Z6880 u64 64) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R (R Z3263 u111 111) u119 119) u123 123) u125 125),(R (R Z7430 u16 16) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u77 (R Z646 u69 69) 77) u78 78),Z3879,(R (R u77 (R Z646 u69 69) 77) u78 78),(R (R u77 (R Z646 u69 69) 77) u78 78)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R Z4799 u78 78) u91 91),(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨Z2410,(R (R (R Z5356 u90 90) u102 102) u112 112),Z2410,Z2410⟩⟩,⟨⟨(R u68 Z172 68),Z3540,(R (R Z7480 u16 16) u111 111),(R u68 Z172 68)⟩,⟨Z864,(R Z4080 u103 103),Z864,Z864⟩,⟨Z1939,(R (R Z4858 u78 78) u103 103),Z1939,Z1939⟩,⟨(R (R (R Z2665 u113 113) u119 119) u123 123),(R Z5480 u91 91),(R (R (R Z2665 u113 113) u119 119) u123 123),(R (R (R Z2665 u113 113) u119 119) u123 123)⟩⟩,⟨⟨(R u68 Z361 68),Z3675,(R (R Z7735 u30 30) u31 31),(R u68 Z361 68)⟩,⟨(R (R Z1181 u85 85) u119 119),(R (R Z4330 u91 91) u106 106),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R u57 Z2086 57),(R Z4951 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2762 53),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3823,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z4734 u78 78),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R Z2266 u60 60),(R Z5056 u126 126),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u122 Z3091 122) 124),(R (R Z7000 u30 30) u64 64),(R u124 (R u122 Z3091 122) 124),(R u124 (R u122 Z3091 122) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z7117 u64 64),(R u65 Z25 65)⟩,⟨(R Z540 u91 91),Z3837,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1594,(R (R Z4741 u78 78) u106 106),Z1594,Z1594⟩,⟨Z2361,(R Z5228 u112 112),Z2361,Z2361⟩⟩,⟨⟨(R u68 Z161 68),Z3341,(R (R (R Z7449 u16 16) u30 30) u110 110),(R u68 Z161 68)⟩,⟨(R u77 Z732 77),Z3884,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u4 Z1831 4),(R (R Z4815 u78 78) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2459,(R (R Z5383 u90 90) u112 112),Z2459,Z2459⟩⟩,⟨⟨(R (R Z275 u69 69) u78 78),Z3589,(R (R Z7596 u30 30) u64 64),(R (R Z275 u69 69) u78 78)⟩,⟨(R u4 Z987 4),(R Z4194 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R (R Z4884 u78 78) u112 112),Z1984,Z1984⟩,⟨(R u53 Z2722 53),(R (R Z5530 u102 102) u126 126),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3729,(R (R Z7756 u30 30) u111 111),(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),(R (R Z4506 u102 102) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z4967 u102 102),Z2189,Z2189⟩,⟨(R u53 Z2819 53),(R Z5816 u126 126),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3211,(R Z7190 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z555 4),Z3868,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z4769 u78 78) u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2366,(R (R Z5275 u106 106) u126 126),Z2366,Z2366⟩⟩,⟨⟨(R u68 Z165 68),Z3422,(R (R Z7456 u16 16) u31 31),(R u68 Z165 68)⟩,⟨(R Z756 u111 111),(R Z3996 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1848 68),(R Z4825 u78 78),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5417 u90 90) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z329 u69 69) u103 103),Z3595,(R Z7666 u64 64),(R (R Z329 u69 69) u103 103)⟩,⟨(R u68 Z1008 68),(R (R Z4274 u90 90) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u56 Z2033 56),(R (R Z4893 u78 78) u114 114),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u53 Z2732 53),(R (R Z5544 u106 106) u112 112),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3759,(R (R Z7768 u30 30) u64 64),(R u1 Z389 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4582 u106 106) u126 126),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2224,(R Z4973 u114 114),Z2224,Z2224⟩,⟨(R u57 Z2921 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3237 u31 31),(R (R Z7425 u16 16) u31 31),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z589 68),Z3876,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z4777 u78 78) u112 112),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨Z2407,(R (R Z5329 u90 90) u103 103),Z2407,Z2407⟩⟩,⟨⟨(R u68 Z169 68),Z3428,(R (R Z7475 u16 16) u110 110),(R u68 Z169 68)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4044 u78 78) u126 126),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1860 68),(R (R (R Z4847 u78 78) u102 102) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2585 u58 58),(R (R Z5463 u91 91) u103 103),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u4 Z340 4),Z3617,Z7710,(R u4 Z340 4)⟩,⟨(R Z1123 u85 85),(R Z4310 u90 90),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R Z4941 u90 90) u103 103),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u53 Z2758 53),(R (R Z5570 u112 112) u126 126),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z462,Z3778,(R (R Z7837 u110 110) u111 111),Z462⟩,⟨(R u32 Z1395 32),(R (R Z4686 u114 114) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z2241 u105 105) u111 111) u123 123),(R (R Z5019 u106 106) u126 126),(R (R (R Z2241 u105 105) u111 111) u123 123),(R (R (R Z2241 u105 105) u111 111) u123 123)⟩,⟨(R u57 Z3013 57),(R Z6934 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R Z7431 u16 16) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z670,Z3880,Z670,Z670⟩,⟨(R (R (R Z1762 u97 97) u106 106) u114 114),(R (R (R Z4802 u78 78) u91 91) u103 103),(R (R (R Z1762 u97 97) u106 106) u114 114),(R (R (R Z1762 u97 97) u106 106) u114 114)⟩,⟨Z2411,(R (R Z5362 u90 90) u102 102),Z2411,Z2411⟩⟩,⟨⟨(R u68 Z173 68),Z3563,(R (R (R Z7483 u16 16) u110 110) u111 111),(R u68 Z173 68)⟩,⟨Z917,Z4088,Z917,Z917⟩,⟨Z1942,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1942,Z1942⟩,⟨Z2666,(R (R (R Z5492 u91 91) u112 112) u126 126),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z365 68),Z3710,(R (R (R Z7740 u30 30) u31 31) u64 64),(R u68 Z365 68)⟩,⟨Z1182,(R (R Z4346 u91 91) u114 114),Z1182,Z1182⟩,⟨Z2151,(R (R Z4956 u91 91) u106 106),Z2151,Z2151⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R Z5752 u103 103) u126 126),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z4735 u78 78) u90 90),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2267 u60 60),(R (R Z5201 u90 90) u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3098 124),(R (R Z7072 u16 16) u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z3181 u30 30) u58 58) u64 64),Z7126,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z545 u91 91),Z3854,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1595,(R (R Z4744 u78 78) u112 112),Z1595,Z1595⟩,⟨Z2362,(R Z5233 u126 126),Z2362,Z2362⟩⟩,⟨⟨(R u68 Z162 68),Z3355,(R (R (R Z7450 u16 16) u30 30) u111 111),(R u68 Z162 68)⟩,⟨(R u77 Z733 77),(R Z3976 u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u4 Z1833 4),(R (R Z4816 u78 78) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2465,(R Z5389 u90 90),Z2465,Z2465⟩⟩,⟨⟨(R (R (R Z276 u69 69) u78 78) u102 102),Z3591,(R Z7634 u31 31),(R (R (R Z276 u69 69) u78 78) u102 102)⟩,⟨(R u4 Z989 4),(R Z4246 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1986,Z1986⟩,⟨(R u53 Z2723 53),(R Z5531 u102 102),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3732,(R (R Z7758 u30 30) u64 64),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R Z4520 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z4968 u103 103),Z2196,Z2196⟩,⟨(R u53 Z2820 53),(R (R Z5852 u112 112) u126 126),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3232 u64 64),(R (R Z7192 u16 16) u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z577 68),Z3873,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R Z4770 u78 78),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32)⟩,⟨Z2367,(R Z5283 u126 126),Z2367,Z2367⟩⟩,⟨⟨(R u68 Z166 68),Z3424,(R (R (R Z7460 u16 16) u31 31) u64 64),(R u68 Z166 68)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4010 u78 78) u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1853 68),(R (R (R Z4838 u78 78) u102 102) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5419 u91 91) u102 102),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z333 u69 69) u103 103),Z3613,(R Z7674 u110 110),(R (R Z333 u69 69) u103 103)⟩,⟨(R u68 Z1013 68),(R (R Z4286 u90 90) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u56 Z2038 56),(R (R Z4903 u78 78) u126 126),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z5552 u112 112),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3760,(R Z7807 u64 64),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4586 u106 106),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R (R Z2236 u105 105) u111 111) u123 123),(R Z4977 u126 126),(R (R (R Z2236 u105 105) u111 111) u123 123),(R (R (R Z2236 u105 105) u111 111) u123 123)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6862 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z3258 u111 111) u119 119) u123 123) u125 125),(R Z7428 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z590 68),Z3877,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R (R Z4782 u78 78) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,(R (R Z5333 u90 90) u112 112),Z2408,Z2408⟩⟩,⟨⟨(R u68 Z170 68),Z3430,(R (R Z7476 u16 16) u111 111),(R u68 Z170 68)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4046 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1935,(R (R (R Z4852 u78 78) u103 103) u112 112),Z1935,Z1935⟩,⟨Z2639,(R (R (R Z5466 u91 91) u106 106) u112 112),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3619,(R Z7719 u110 110),(R u4 Z341 4)⟩,⟨Z1129,(R (R Z4322 u91 91) u102 102),Z1129,Z1129⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z4945 u90 90) u112 112),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u53 Z2759 53),(R (R Z5654 u102 102) u103 103),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z464,Z3780,(R (R Z7839 u64 64) u110 110),Z464⟩,⟨Z1396,(R Z4730 u126 126),Z1396,Z1396⟩,⟨Z2243,(R Z5020 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3015 57),(R (R Z6936 u16 16) u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3331,(R (R Z7433 u16 16) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R Z675 u13 13) u16 16) u30 30),Z3881,(R (R (R Z675 u13 13) u16 16) u30 30),(R (R (R Z675 u13 13) u16 16) u30 30)⟩,⟨Z1782,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1782,Z1782⟩,⟨Z2419,(R (R (R Z5366 u90 90) u103 103) u112 112),Z2419,Z2419⟩⟩,⟨⟨(R u68 Z174 68),Z3566,(R (R (R Z7485 u16 16) u64 64) u110 110),(R u68 Z174 68)⟩,⟨Z935,Z4104,Z935,Z935⟩,⟨(R Z1945 u37 37),(R (R (R Z4866 u78 78) u106 106) u126 126),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R u56 Z2667 56),(R (R Z5493 u91 91) u112 112),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u68 Z366 68),Z3713,(R (R Z7747 u30 30) u64 64),(R u68 Z366 68)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z4362 u91 91) u126 126),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z2154,(R (R Z4959 u91 91) u112 112),Z2154,Z2154⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R (R Z5772 u106 106) u112 112) u126 126),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z515,Z3829,Z515,Z515⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R Z4736 u78 78) u91 91),(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5215 u91 91) u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7073 u16 16) u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3182 u30 30) u64 64),(R (R Z7136 u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z548 4),Z3861,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1599,(R (R Z4749 u78 78) u126 126),Z1599,Z1599⟩,⟨Z2364,(R (R Z5247 u102 102) u103 103),Z2364,Z2364⟩⟩,⟨⟨(R u68 Z163 68),Z3385,(R (R (R Z7452 u16 16) u30 30) u64 64),(R u68 Z163 68)⟩,⟨(R u77 Z734 77),(R (R Z3990 u78 78) u91 91),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u4 Z1837 4),(R (R Z4819 u78 78) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R (R Z5401 u90 90) u112 112) u126 126),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩⟩,⟨⟨Z303,Z3593,(R (R Z7651 u30 30) u64 64),Z303⟩,⟨(R u4 Z990 4),(R (R Z4254 u90 90) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R (R Z4888 u78 78) u112 112),Z2030,Z2030⟩,⟨(R u53 Z2725 53),(R (R Z5535 u103 103) u112 112),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3756,(R (R Z7762 u30 30) u64 64),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R (R Z4528 u103 103) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z4969 u106 106),Z2198,Z2198⟩,⟨(R (R u56 Z2881 56) u64 64),(R (R Z6783 u16 16) u30 30),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3233 u31 31) u64 64),(R (R Z7199 u16 16) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z583 68),Z3874,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z4772 u78 78) u102 102),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2368,(R (R Z5296 u112 112) u126 126),Z2368,Z2368⟩⟩,⟨⟨(R u68 Z167 68),Z3425,(R (R Z7471 u16 16) u111 111),(R u68 Z167 68)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4030 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1857 68),(R (R (R Z4839 u78 78) u102 102) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2576,(R (R Z5420 u91 91) u103 103),Z2576,Z2576⟩⟩,⟨⟨Z334,Z3614,(R (R Z7696 u30 30) u64 64),Z334⟩,⟨(R u53 Z1038 53),(R Z4294 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u56 Z2044 56),Z4923,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z5557 u126 126),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3762,(R (R Z7814 u64 64) u110 110),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1349,(R Z4596 u112 112),Z1349,Z1349⟩,⟨(R (R (R Z2238 u105 105) u111 111) u123 123),(R (R Z4992 u102 102) u106 106),(R (R (R Z2238 u105 105) u111 111) u123 123),(R (R (R Z2238 u105 105) u111 111) u123 123)⟩,⟨(R u57 Z3011 57),(R Z6873 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z7429 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u109 (R u77 Z641 77) 109),Z3878,(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1729,(R (R (R Z4787 u78 78) u90 90) u102 102),Z1729,Z1729⟩,⟨Z2409,(R (R (R Z5352 u90 90) u102 102) u103 103),Z2409,Z2409⟩⟩,⟨⟨(R u68 Z171 68),Z3456,(R (R Z7479 u16 16) u110 110),(R u68 Z171 68)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4048 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1937,(R (R (R Z4857 u78 78) u103 103) u126 126),Z1937,Z1937⟩,⟨(R (R (R Z2661 u113 113) u119 119) u123 123),(R (R Z5474 u91 91) u112 112),(R (R (R Z2661 u113 113) u119 119) u123 123),(R (R (R Z2661 u113 113) u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z353 4),Z3647,(R Z7728 u110 110),(R u4 Z353 4)⟩,⟨(R Z1151 u31 31),(R (R Z4328 u91 91) u103 103),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R Z4950 u90 90) u126 126),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u53 Z2761 53),(R (R (R Z5665 u102 102) u106 106) u112 112),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3786,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1418 u60 60),(R Z4733 u78 78),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2264,(R (R Z5040 u112 112) u126 126),Z2264,Z2264⟩,⟨(R u124 (R u122 Z3090 122) 124),(R (R Z6943 u16 16) u111 111),(R u124 (R u122 Z3090 122) 124),(R u124 (R u122 Z3090 122) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3337,(R (R (R Z7444 u16 16) u30 30) u31 31),(R u4 Z158 4)⟩,⟨Z705,Z3882,Z705,Z705⟩,⟨Z1787,(R (R Z4812 u78 78) u91 91),Z1787,Z1787⟩,⟨Z2455,(R (R Z5372 u90 90) u103 103),Z2455,Z2455⟩⟩,⟨⟨(R u1 Z176 1),Z3575,(R Z7511 u64 64),(R u1 Z176 1)⟩,⟨Z970,(R Z4114 u126 126),Z970,Z970⟩,⟨(R Z1948 u37 37),(R (R Z4867 u78 78) u106 106),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2715 u114 114) u120 120),(R (R Z5521 u102 102) u103 103),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3725,(R (R Z7753 u30 30) u64 64),(R u68 Z367 68)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z4366 u91 91),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R Z2159 u58 58),(R (R Z4964 u91 91) u126 126),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R (R Z5788 u106 106) u126 126),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z517,Z3830,Z517,Z517⟩,⟨(R u77 Z1476 77),(R (R Z4739 u78 78) u102 102),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2359,(R Z5224 u103 103),Z2359,Z2359⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7078 u16 16) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9543 ok9543)
