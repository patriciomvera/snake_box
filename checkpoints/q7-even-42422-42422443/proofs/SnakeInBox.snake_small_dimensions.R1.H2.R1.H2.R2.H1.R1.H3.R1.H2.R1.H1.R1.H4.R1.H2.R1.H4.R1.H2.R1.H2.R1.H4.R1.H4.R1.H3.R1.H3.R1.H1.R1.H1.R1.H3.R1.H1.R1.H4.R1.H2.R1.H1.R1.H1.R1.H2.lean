import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s40121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1153029266813255702) (lf 90117)) (node (lf 2214846493) (lf 963882476215304220) (lf 2214846493) (lf 2214846493)) (node (lf 13624713411) (lf 8412634134196832010298) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 17181728988) (lf 893003) (lf 893003))) (node (node (lf 1384593) (lf 3539315) (lf 972880884343177248) (lf 1384593)) (node (lf 11879653541) (lf 138549069316126) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1144039658134208602) (lf 1663051) (lf 1663051)) (node (lf 130857723297968) (lf 1153022669072302092) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 3288473615) (lf 918828890909671468) (lf 7010591507102250238000) (lf 3288473615)) (node (lf 105015240155279) (lf 7896134299634698403884) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972254741) (lf 103364160151574) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862825528) (lf 846777894545326094) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 972878685320454294) (lf 1144027563506122759) (lf 140751985410136) (lf 972878685320454294)) (node (lf 12416614552) (lf 8412634130898297126964) (lf 12416614552) (lf 12416614552)) (node (lf 14832836769) (lf 140752723427366) (lf 14832836769) (lf 14832836769)) (node (lf 3162383) (lf 103366441500692) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3457357) (lf 990883187821690906) (lf 1597573)) (node (lf 1351717) (lf 1026938369496236060) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1144016568389943354) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958059) (lf 103363488415756) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 3539325) (lf 1153030366995988512) (lf 10403045515)) (node (lf 11611234443) (lf 9371864810638310735902) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 1022435872064864268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 120955674951692) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 954858787440328750) (lf 990896383437815856) (lf 1543675923)) (node (lf 3288719405) (lf 7896017207143898185774) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 124807187480602) (lf 1761367) (lf 1761367)) (node (lf 208915598884972) (lf 990900779202691086) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 102265185853578) (lf 139646433181703) (lf 140752253911108) (lf 102265185853578)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859747) (lf 1022424879901212728) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 140750239547412) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3277145) (lf 140750106083354) (lf 1351813)) (node (lf 8412490009117514285188) (lf 7822194193255813709854) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 1144026463994593356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 5903651734897633214476) (lf 1941677) (lf 1941677))) (node (node (lf 81000834017446539126980612) (lf 1105948) (lf 7305739405685070168100) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 9371909846634584522782) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465223) (lf 1130507969604599822) (lf 5436465223) (lf 5436465223)) (node (lf 1024117) (lf 6789077437138304417806) (lf 1024117) (lf 1024117))) (node (node (lf 83418980732527781374738436) (lf 1144013270325116980) (lf 140750106329144) (lf 83418980732527781374738436)) (node (lf 11289668610479358230546) (lf 9371783754641110941742) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9076770979996205891734) (lf 103364831240224) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310388927) (lf 140747554865172) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214846487) (lf 963864884028997660) (lf 2214846487) (lf 2214846487)) (node (lf 138551150198956) (lf 139651667968076) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074083391570215076) (lf 15235514556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 1153006177068728342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3457381) (lf 8560036935707285307424) (lf 335889)) (node (lf 1035923583015338118) (lf 6862999530218191224862) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 9371972923417646891086) (lf 5436416071) (lf 5436416071)) (node (lf 1958063) (lf 8560009903114404757516) (lf 1958063) (lf 1958063))) (node (node (lf 81605370723245044522893318) (lf 774706006386376734) (lf 990893084231794726) (lf 81605370723245044522893318)) (node (lf 8707655931444491223180) (lf 112161729380396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513254010252492816) (lf 15235252244) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1135041811574325428) (lf 7305631307199385174030) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677910037) (lf 17046683653) (lf 990910677626060856) (lf 1677910037)) (node (lf 134702859493557) (lf 9371972905825460846638) (lf 134702859493557) (lf 134702859493557)) (node (lf 16980353237) (lf 1022421580024102948) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 120957016735764) (lf 3449251) (lf 3449251))) (node (node (lf 88521357615247) (lf 13690830876) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015844126878) (lf 126458199326806) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870067985174806694) (lf 124809335308356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 1153018271696814102) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 140752253534230) (lf 155655)) (node (lf 10805829785) (lf 963883575726948380) (lf 10805829785) (lf 10805829785)) (node (lf 14161633475) (lf 927843783860142138) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 6124958620587021942796) (lf 909355) (lf 909355))) (node (node (lf 1646761) (lf 3424633) (lf 7305766425083811184672) (lf 1646761)) (node (lf 15637815465) (lf 7822257243650597011486) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 9372081023002843512934) (lf 6107521035) (lf 6107521035)) (node (lf 974965) (lf 120958896668684) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 94566926204972) (lf 8560118009296671146032) (lf 5435957261)) (node (lf 105015105872015) (lf 9371900847131911159852) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308434414017740820) (lf 1022425977131155478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693417238545760312) (lf 990893082621181966) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 50031738724379) (lf 1035944471454072916) (lf 1153029269497610302) (lf 50031738724379)) (node (lf 1531963) (lf 927840485325258804) (lf 1531963) (lf 1531963)) (node (lf 14765719712) (lf 138001327194160) (lf 14765719712) (lf 14765719712)) (node (lf 3326223) (lf 120958627545108) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3211601) (lf 990888685379911706) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 126450683035676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 7896134317226884448332) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056363) (lf 972854491231715340) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 3441023) (lf 140748226428960) (lf 13624369291)) (node (lf 12550758563) (lf 8412643126002923978782) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 140752723214348) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 140752253452300) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1035923580733145134) (lf 1153030368069730352) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 112161863598126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1022425977399590938) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664395965) (lf 140747018469390) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944730714125) (lf 10603446300) (lf 1044953867785797712) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 12482986042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 124809335210040) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375389) (lf 140750776483860) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3440987) (lf 990899680496353306) (lf 188423)) (node (lf 1368103) (lf 9297933719155262193694) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9372081008709192351820) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484301) (lf 693631313797922828) (lf 16980484301) (lf 16980484301))) (node (node (lf 774698310208405636) (lf 112159246352412) (lf 855787294299766820) (lf 774698310208405636)) (node (lf 103915460059277) (lf 1144001175227154462) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302181903) (lf 1022435872199081998) (lf 5302181903) (lf 5302181903)) (node (lf 8389566565) (lf 8559964868217642598414) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256524826167014998022) (lf 13691297868) (lf 1153025970560024632) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 9298077843139431333934) (lf 12550824099) (lf 12550824099)) (node (lf 5973401685) (lf 1022425977802244128) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118554302) (lf 855768595756695572) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 17044242358287) (lf 11677319196) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 125358150811726) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 17181409379) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 7010483406417541988374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3424615) (lf 7969786161343779700768) (lf 598057)) (node (lf 3825541159) (lf 810734800385507358) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 8412679184486756958292) (lf 5973286981) (lf 5973286981)) (node (lf 17114718415) (lf 7010510422517748121612) (lf 17114718415) (lf 17114718415))) (node (node (lf 96217938911371) (lf 918821194462494750) (lf 972880884745830438) (lf 96217938911371)) (node (lf 1433647) (lf 11543461932) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 124807857881108) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 8560009904213916385294) (lf 974935) (lf 974935))) (node (node (lf 2214797333) (lf 954865384510095418) (lf 104466221760574) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 102266661453876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619407) (lf 124809335046180) (lf 6107619407) (lf 6107619407)) (node (lf 3178761) (lf 882795691481792532) (lf 3178761) (lf 3178761))) (node (node (lf 105014166282383) (lf 737308) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650795946142) (lf 15435874394) (lf 139650795946142) (lf 139650795946142)) (node (lf 7047274569) (lf 1022435875957178438) (lf 7047274569) (lf 7047274569)) (node (lf 3424565) (lf 7969822184643240591382) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 7231844337501482516506) (lf 286731)) (node (lf 2885984291) (lf 1135020364117164060) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 954865381624414266) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133264657432618) (lf 639588118269378572) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812045835) (lf 3187075) (lf 1153025968949411872) (lf 1812045835)) (node (lf 3154485291) (lf 9297996769550045495326) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 1022405085738827788) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 855760900383555596) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 1144008872278605868) (lf 891816092124102704) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 1026915279752085548) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704738771141) (lf 1044959918186889238) (lf 134704738771141) (lf 134704738771141)) (node (lf 1007675) (lf 972880883135217678) (lf 1007675) (lf 1007675))) (node (node (lf 85232590831888008332066826) (lf 117656670388310) (lf 140750239694910) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 954862083089530932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752254075040) (lf 124809335144496) (lf 140752254075040) (lf 140752254075040)) (node (lf 3277077) (lf 118759872987156) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3375445) (lf 828746999200677914) (lf 1597587)) (node (lf 125905424130211) (lf 1135033558256893980) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670170696942895236) (lf 8486457149184428113996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693645) (lf 5682272791614206427148) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143932939) (lf 86863432089607) (lf 6789194542823244169252) (lf 42333143932939)) (node (lf 24741897609229) (lf 954849988461625374) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 1022401787338113038) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056419) (lf 828740400520003598) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 918833288956182580) (lf 140752253747248) (lf 14161240211)) (node (lf 11879702697) (lf 11677679662) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415303) (lf 138003474497562) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345000124) (lf 720658405899026452) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1279038238836817932) (lf 963857187447488540) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227823600260169882) (lf 139650460008506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132901) (lf 124807321976894) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522845) (lf 140751984590868) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3162463) (lf 1153040262198132762) (lf 1237127)) (node (lf 10847144907794660253702) (lf 6862972508620426952734) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023109831) (lf 963883575995449422) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735143) (lf 1153006176397639692) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828891648401540) (lf 116553869918215) (lf 140752253648932) (lf 918828891648401540)) (node (lf 103915728511117) (lf 9372080983420424912926) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 140754333843470) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564533) (lf 846761401870663694) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171548823) (lf 14362386518) (lf 8560172056890246201400) (lf 118208171548823)) (node (lf 11363716797751741530148) (lf 9371900848231422787630) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384969) (lf 138003474546720) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 1044919782924828692) (lf 2105599) (lf 2105599))) (node (node (lf 2080595983) (lf 1135002771930857500) (lf 2080595983) (lf 2080595983)) (node (lf 8523341855) (lf 117661971955796) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777063) (lf 124807321092158) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 990879889018322966) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3457387) (lf 7010591498306157215776) (lf 1253511)) (node (lf 7046766629) (lf 102265185058846) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 9371972926716181774420) (lf 7047159881) (lf 7047159881)) (node (lf 16040927409) (lf 792710505600253964) (lf 16040927409) (lf 16040927409))) (node (node (lf 6420178585566483398790) (lf 86870479028254) (lf 990896382766727206) (lf 6420178585566483398790)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 16846127124) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 7305658328797149446158) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 927853678659469319) (lf 972885284268736580) (lf 5972959257)) (node (lf 1098981675520925860) (lf 12080332852) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6107553823) (lf 1022418281623388198) (lf 6107553823) (lf 6107553823)) (node (lf 3293449) (lf 103365233393684) (lf 3293449) (lf 3293449))) (node (node (lf 105014031999119) (lf 17046683676) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825606689) (lf 138553766936676) (lf 3825606689) (lf 3825606689)) (node (lf 128108608659625) (lf 124809065988176) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391803) (lf 891816090379272214) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8560009910810986151962) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1035944469373550620) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 9298122885732774887482) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941675) (lf 720652908340871180) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 3416479) (lf 990899680899006496) (lf 9597722763)) (node (lf 3959775243) (lf 918821191442595870) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 1022421578413490188) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 990899679556829196) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 11678048302) (lf 1044938479454978096) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 9371981911925203976236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269854716114) (lf 1022407285701640218) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2072701) (lf 990896381156114446) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 1144031961552699399) (lf 140752253861950) (lf 102815008776331)) (node (lf 105016045559963) (lf 1026919677798596660) (lf 105016045559963) (lf 105016045559963)) (node (lf 811043) (lf 140754334122032) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 891817184522125332) (lf 3211543) (lf 3211543)))) (node (node (node (lf 172037) (lf 3539285) (lf 855787293628678170) (lf 172037)) (node (lf 99517413531813) (lf 6641602572536254922782) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 9298122895628379537484) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315497005) (lf 7010438364923710062604) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217707533) (lf 98964972404764) (lf 8560081973902582349860) (lf 42334217707533)) (node (lf 11068532859376786292748) (lf 9371900839435329765406) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062970472097464460) (lf 1022408384407977998) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859763) (lf 140747017977870) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 1026919680013271092) (lf 891816092660973624) (lf 29139004497941)) (node (lf 797232803100295312) (lf 139649654702126) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804116066455) (lf 1022407286104293408) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523735103) (lf 855766396733407252) (lf 8523735103) (lf 8523735103))) (node (node (lf 18144022454287) (lf 1144001175226662940) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 13690945612) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229124) (lf 12617277520) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 6789095455934860443670) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598023) (lf 3514795) (lf 1153011675298037792) (lf 598023)) (node (lf 783718705347707014) (lf 783713202621235230) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489772093574) (lf 9371909873022863589454) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449731119) (lf 7010483400919983849484) (lf 7449731119) (lf 7449731119))) (node (node (lf 81604190059559036492267526) (lf 125353386082332) (lf 8560081975002093977638) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 9371729710346070769708) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252525640) (lf 124805710135316) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16980549813) (lf 6493974567954688507918) (lf 16980549813) (lf 16980549813))) (node (node (lf 963853893275631750) (lf 15436128358) (lf 990900782021263416) (lf 963853893275631750)) (node (lf 103916265447603) (lf 1026916379263713326) (lf 103916265447603) (lf 103916265447603)) (node (lf 977398781112287384) (lf 1022413883442593828) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260675) (lf 855771894291628052) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 1026919677798285340) (lf 4228112407) (lf 4228112407)) (node (lf 105015911243935) (lf 138552693194836) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805189808295) (lf 140752723623998) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 6789149499130388987926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253509) (lf 3359091) (lf 8560118000500578123808) (lf 1253509)) (node (lf 11342766245) (lf 117658348077086) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1135024762163773526) (lf 14564270277) (lf 14564270277)) (node (lf 17248919729) (lf 7010591487311040937996) (lf 17248919729) (lf 17248919729))) (node (node (lf 7600842271574514024582) (lf 783720902088310828) (lf 120957419782182) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 9371783753541599313964) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 1130488178931875862) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 7305703364793423233038) (lf 7986815065) (lf 7986815065))) (node (node (lf 14563877015) (lf 1144026464464650316) (lf 140750777450566) (lf 14563877015)) (node (lf 466985) (lf 7896044232040197341236) (lf 466985) (lf 466985)) (node (lf 8523538463) (lf 1022425978204897318) (lf 8523538463) (lf 8523538463)) (node (lf 3244301) (lf 103365904564244) (lf 3244301) (lf 3244301))) (node (node (lf 855771900802154638) (lf 102260621656092) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 175925618933792) (lf 139654889193596) (lf 175925618933792) (lf 175925618933792)) (node (lf 15638241449) (lf 124809335472216) (lf 15638241449) (lf 15638241449)) (node (lf 3522875) (lf 140750106050582) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 120956346040342) (lf 155653)) (node (lf 2214830105) (lf 112156226453532) (lf 2214830105) (lf 2214830105)) (node (lf 14161584323) (lf 9298077849736501100602) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 17181925596) (lf 892971) (lf 892971))) (node (node (lf 1646737) (lf 3252619) (lf 120958896832544) (lf 1646737)) (node (lf 12416524453) (lf 139648580960286) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 1135033558256894042) (lf 5302231115) (lf 5302231115)) (node (lf 140753462198448) (lf 855787292689154060) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 5435957263) (lf 927836090164428844) (lf 828759093828583472) (lf 5435957263)) (node (lf 131404458762415) (lf 927836087278747692) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327403610133) (lf 138001326981142) (lf 64327403610133) (lf 64327403610133)) (node (lf 1693418338862694456) (lf 7010591488410552565774) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269787) (lf 963886877416013908) (lf 17181671612) (lf 1269787)) (node (lf 101716906541208) (lf 9371864822732938641460) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248788641) (lf 1022418282294476848) (lf 17248788641) (lf 17248788641)) (node (lf 3211535) (lf 855785088431357972) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3490125) (lf 6789194537325686030362) (lf 1138823)) (node (lf 55528894275619) (lf 1135024762163740700) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 9371972912422530613306) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 855760899175251980) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 3359103) (lf 972865486348484640) (lf 11476787339)) (node (lf 11745452195) (lf 7822347315643144585246) (lf 11745452195) (lf 11745452195)) (node (lf 12249124496039062568972) (lf 124809334849548) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 140746884251660) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 963865986695086126) (lf 1153025970023153712) (lf 1812111379)) (node (lf 3288719377) (lf 810743596478529582) (lf 3288719377) (lf 3288719377)) (node (lf 5973401671) (lf 138001327013914) (lf 5973401671) (lf 5973401671)) (node (lf 1711436586065756268) (lf 8560181040999756775438) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102264984453258) (lf 1135032459349426276) (lf 120959567265862) (lf 102264984453258)) (node (lf 105015911276699) (lf 113262180548666) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 1022425979412856888) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 972885277557686292) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3342681) (lf 855768596964950042) (lf 1613957)) (node (lf 8412526037914533249156) (lf 7895981169550786134046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497987) (lf 9371972922318135263308) (lf 118210990497987) (lf 118210990497987)) (node (lf 16980484325) (lf 6789095450437302304780) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017453136398098436) (lf 112155286536197) (lf 990893084097576996) (lf 81000834017453136398098436)) (node (lf 97318390292621) (lf 1026907583170691102) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 1022424877082640398) (lf 44535523106831) (lf 44535523106831)) (node (lf 958565) (lf 846759202847375374) (lf 958565) (lf 958565))) (node (node (lf 83418980840614172431630340) (lf 1144013269854748679) (lf 855785089639366712) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 7600977388355065577518) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270018969750) (lf 124807187529760) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153061709118619886) (lf 720660604922314772) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 34636831121423) (lf 94564040146972) (lf 34636831121423) (lf 34636831121423)) (node (lf 138551150149804) (lf 116562057658446) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892455) (lf 16846127292) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 6493974572352735019030) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3506533) (lf 1153012774809681952) (lf 598033)) (node (lf 1384489) (lf 7527082316872943042590) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 9371981930616901648462) (lf 5973286983) (lf 5973286983)) (node (lf 17114718439) (lf 1153009474932572172) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938927759) (lf 783713205641134110) (lf 8560118003799113007142) (lf 96217938927759)) (node (lf 8707709976289488486540) (lf 113261241024556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513254010118275088) (lf 124807320944660) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023543) (lf 720654011073822734) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 17046741118) (lf 1153040264211398712) (lf 2214797335)) (node (lf 134702591025317) (lf 9298194936729743179822) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 1022424878559035428) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 1044923081459761172) (lf 3514795) (lf 3514795))) (node (node (lf 105014166282395) (lf 13825064988) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796044462) (lf 138552827412566) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 1044959921273897028) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 846777895082197014) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 286727) (lf 3260741) (lf 6789122479731647971354) (lf 286727)) (node (lf 10805829777) (lf 113255738097692) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 9298086856935755857978) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811083) (lf 6493893502061884063756) (lf 811083) (lf 811083))) (node (node (lf 7379454317793767374980) (lf 3449251) (lf 855771895499833376) (lf 7379454317793767374980)) (node (lf 15637881001) (lf 7896044219945569435678) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 16845865059) (lf 13893214411) (lf 13893214411)) (node (lf 958563) (lf 1044938477039058956) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 1026915281966759980) (lf 1153022671488221232) (lf 3288604689)) (node (lf 131404458746023) (lf 963864884297777196) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311307530437) (lf 124804636737558) (lf 119311307530437) (lf 119311307530437)) (node (lf 1024123) (lf 1153022669206519822) (lf 1024123) (lf 1024123))) (node (node (lf 50029859659795) (lf 1144030862041055237) (lf 990900782423916606) (lf 50029859659795)) (node (lf 11585104751532957909034) (lf 8486430114392524308532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140752254075040) (lf 1022424879364341808) (lf 140752254075040) (lf 140752254075040)) (node (lf 3178773) (lf 140749836845076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3244369) (lf 1153018271965249562) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 138546787336220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 9298086866831360507980) (lf 125908377247941) (lf 125908377247941)) (node (lf 1663147) (lf 120955674460172) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 8560262115688654241824) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 9298086841542593069086) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 140754333827084) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023651) (lf 693632409685622798) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1144009971790233646) (lf 120958090870832) (lf 12013723795)) (node (lf 97318524526761) (lf 113261375242286) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839052823) (lf 124804905173018) (lf 5839052823) (lf 5839052823)) (node (lf 139104127525053) (lf 1153040261392826382) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18143888187405) (lf 837756396002066460) (lf 17181671504) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 125356808634426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 1044959920468590648) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440925) (lf 14764605460) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3473755) (lf 120956614475802) (lf 319495)) (node (lf 10846892702916925472774) (lf 9371720695450234617886) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 7896161339924160348238) (lf 118211393151171) (lf 118211393151171)) (node (lf 16980484269) (lf 7969687071156861091852) (lf 16980484269) (lf 16980484269))) (node (node (lf 918813498284261508) (lf 113258757996572) (lf 120958896865316) (lf 918813498284261508)) (node (lf 103915728511141) (lf 9298185920734395400222) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 124809334865934) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566549) (lf 1153003977508569102) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517438318590189256710) (lf 13825515598) (lf 882806687403638840) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 7896134300734210031662) (lf 12550824083) (lf 12550824083)) (node (lf 12691760790363645214744) (lf 124805307826208) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148555360443678910) (lf 84667764260884) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 34636696870935) (lf 927837185984806940) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 126457662455886) (lf 8523341883) (lf 8523341883)) (node (lf 108203214755541699262988326) (lf 17181728956) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211559) (lf 7231844335302459260950) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 990888685782564896) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 8412526032412612132894) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 9371909876321398472788) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 990883186882166796) (lf 17114718383) (lf 17114718383))) (node (node (lf 113810124955787) (lf 954849988058529797) (lf 120958896881702) (lf 113810124955787)) (node (lf 34637904994343) (lf 125355869110316) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 15234367508) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 1153009475066789902) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 972881985733853246) (lf 3825410069)) (node (lf 1098981675520925874) (lf 113261777895476) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8523571287) (lf 1044959919126413348) (lf 8523571287) (lf 8523571287)) (node (lf 3211529) (lf 120957285203988) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 15301640220) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325425) (lf 16912449626) (lf 4228325425) (lf 4228325425)) (node (lf 7047258185) (lf 124809335324742) (lf 7047258185) (lf 7047258185)) (node (lf 3473717) (lf 990893083158052886) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 720660608143589402) (lf 548875)) (node (lf 3422855203) (lf 1144027563506122780) (lf 3422855203) (lf 3422855203)) (node (lf 55531042054213) (lf 9371900854828492554298) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 990869992742436876) (lf 1958125) (lf 1958125))) (node (node (lf 2885787659) (lf 3219847) (lf 7305793446681575456800) (lf 2885787659)) (node (lf 3959791659) (lf 9371783745845017919518) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 1022418279878557708) (lf 13893197963) (lf 13893197963)) (node (lf 974931) (lf 7969849200743446724620) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 810743599364210734) (lf 103365904826416) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 1035922479141044268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007206597) (lf 140752723296278) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072827) (lf 120958896685070) (lf 2072827) (lf 2072827))) (node (node (lf 85232590957989897477251090) (lf 1026938369496236039) (lf 990910678028714046) (lf 85232590957989897477251090)) (node (lf 94905178124557991190806554) (lf 9371900851529957670964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 138003474677808) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 14765490196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597603) (lf 3424597) (lf 7969822186842263846938) (lf 1597603)) (node (lf 99517413499043) (lf 1144040757645852700) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 9298113888429124780108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693613) (lf 5903633720499123699724) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217674763) (lf 86870478536732) (lf 846773497975144484) (lf 42334217674763)) (node (lf 26941055082509) (lf 8412670147600688250910) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464516) (lf 1130488178395004942) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056403) (lf 855761998686879758) (lf 2056403) (lf 2056403))) (node (node (lf 945853788618670227) (lf 954862085975212084) (lf 1153049059767681072) (lf 945853788618670227)) (node (lf 11879702673) (lf 125356003328046) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 1044959918455324698) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513899808129212) (lf 747680004065902612) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1279039888305586188) (lf 86867458637852) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399665325) (lf 113263388508236) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705812644037) (lf 107764756799556) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359007) (lf 127558113624084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1368199) (lf 3277151) (lf 1044956070164627482) (lf 1368199)) (node (lf 96218610196643) (lf 7600842271570151194654) (lf 96218610196643) (lf 96218610196643)) (node (lf 7896134315035445444742) (lf 8412679181188222074958) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 6493974566855176880140) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 116557292929052) (lf 6789194543922755797030) (lf 1171471)) (node (lf 130304812916909) (lf 95669054717996) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855776895118) (lf 124804904730644) (lf 130855776895118) (lf 130855776895118)) (node (lf 7852433461) (lf 7010456380421731205134) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 1089626) (lf 1153029269094957112) (lf 118208171532435)) (node (lf 11363716797751741530132) (lf 963865983809404974) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384921) (lf 1044959918857977888) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 140747823333396) (lf 2105597) (lf 2105597))) (node (node (lf 4228112411) (lf 12080021532) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705583) (lf 14227816532) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288199) (lf 124809335259198) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326247) (lf 8560009908611962896406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384583) (lf 3539307) (lf 828750297735561248) (lf 1384583)) (node (lf 3825606697) (lf 112160789856286) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 9371981933915436531796) (lf 13490512069) (lf 13490512069)) (node (lf 17248936113) (lf 990888684440387596) (lf 17248936113) (lf 17248936113))) (node (node (lf 7600770206283894702214) (lf 1035914782559158279) (lf 1153025969352065062) (lf 7600770206283894702214)) (node (lf 91277957943850287122169894) (lf 7600896322462261133356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916739) (lf 127558583386132) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 990883187016384526) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 954875280114745420) (lf 120959433932868) (lf 5973155865)) (node (lf 1515577) (lf 126455917625396) (lf 1515577) (lf 1515577)) (node (lf 8523571231) (lf 103365233893414) (lf 8523571231) (lf 8523571231)) (node (lf 3326217) (lf 855775192826560532) (lf 3326217) (lf 3326217))) (node (node (lf 720663361889681550) (lf 918836583665713180) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926021652528) (lf 139653278580836) (lf 175926021652528) (lf 175926021652528)) (node (lf 15638257865) (lf 15235514448) (lf 15638257865) (lf 15638257865)) (node (lf 3440955) (lf 103364159995926) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1153009475872096282) (lf 1138821)) (node (lf 11476983971) (lf 1135023662652096540) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 9371909862027747311674) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958115) (lf 738667307118788620) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 3441021) (lf 1153029267484344352) (lf 10403029131)) (node (lf 11745468587) (lf 8412634118803669221406) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 1022424876948422668) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 1153029266142167052) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 837765197128482862) (lf 140750106263600) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 9372080991117006307372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070630109380) (lf 1022408385213284378) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1711436586065756268) (lf 1153025967741452302) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 126450683035655) (lf 972885277557784644) (lf 837756402512576650)) (node (lf 103916399648939) (lf 1144013269855060020) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876195) (lf 103366441852984) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 104458973855764) (lf 3227927) (lf 3227927)))) (node (node (node (lf 303109) (lf 3178841) (lf 103364428431386) (lf 303109)) (node (lf 125906229469349) (lf 94568603549726) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9371909871923351961676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 675616915288408076) (lf 1941733) (lf 1941733))) (node (node (lf 42334217805837) (lf 98959536390151) (lf 1153018272636338212) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 963857187716382750) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 1022413881966198798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 5682272792713718054926) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 1026919677798285319) (lf 103366441697336) (lf 46731190542357)) (node (lf 1466419) (lf 7896044228741662457902) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 1022408385615937568) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902529086) (lf 82468740972564) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214846491) (lf 11543085084) (lf 2214846491) (lf 2214846491)) (node (lf 103916332548268) (lf 125358016593996) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074085041039229092) (lf 15235252304) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 846761402407534614) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204805) (lf 3375461) (lf 6789149504627947126816) (lf 204805)) (node (lf 8486285992611741450374) (lf 8486285987109820284958) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 1026933971449757774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 720652911562194956) (lf 1958119) (lf 1958119))) (node (node (lf 81605370651179753903570950) (lf 138547391594524) (lf 1153018272770555942) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 810742496966901804) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 124806381305876) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443547861) (lf 6789122473134578204686) (lf 16443547861) (lf 16443547861))) (node (node (lf 963857191877664902) (lf 15435874311) (lf 1153030368606601272) (lf 963857191877664902)) (node (lf 101716973740197) (lf 1035923578652672046) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107521051) (lf 1022418281489170468) (lf 6107521051) (lf 6107521051)) (node (lf 3293443) (lf 882793492458504212) (lf 3293443) (lf 3293443))) (node (node (lf 4228112399) (lf 1035926877187244060) (lf 4228112399) (lf 4228112399)) (node (lf 140200551866543) (lf 139652204838996) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 1022425980218163268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522861) (lf 990883187553255446) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384581) (lf 3424627) (lf 1153022670414479392) (lf 1384581)) (node (lf 11879653543) (lf 10603937822) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1144031961552732246) (lf 15638012101) (lf 15638012101)) (node (lf 17248886961) (lf 828739302619283468) (lf 17248886961) (lf 17248886961))) (node (node (lf 1187857) (lf 810742499852582956) (lf 140748629082150) (lf 1187857)) (node (lf 105015240155303) (lf 7600977387255553949740) (lf 105015240155303) (lf 105015240155303)) (node (lf 963886882651390098) (lf 1022405086409916438) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986683961) (lf 792711605111881742) (lf 7986683961) (lf 7986683961))) (node (node (lf 12416458905) (lf 954876376337989637) (lf 14765490256) (lf 12416458905)) (node (lf 466969) (lf 837768492777685044) (lf 466969) (lf 466969)) (node (lf 8523472927) (lf 124805710479398) (lf 8523472927) (lf 8523472927)) (node (lf 3260685) (lf 96762392346644) (lf 3260685) (lf 3260685))) (node (node (lf 855771350710796430) (lf 1135009369000722460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 7600977394952135344186) (lf 1597507) (lf 1597507)) (node (lf 1049465172316979368) (lf 1044959922616074328) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3350935) (lf 990896381692985366) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 140747555340310) (lf 548869)) (node (lf 2214830097) (lf 1144026463994478620) (lf 2214830097) (lf 2214830097)) (node (lf 13624729795) (lf 9371864826031473524794) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 140753059471464) (lf 909411) (lf 909411))) (node (node (lf 1384601) (lf 3375481) (lf 1044938478381236256) (lf 1384601)) (node (lf 15637749925) (lf 7527109338470707314718) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1144040757645852762) (lf 6107537483) (lf 6107537483)) (node (lf 140753462165680) (lf 103363488907276) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 2214731789) (lf 954857687928700972) (lf 7969822198936891752496) (lf 2214731789)) (node (lf 131403519221903) (lf 9371873825534146887724) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486623812) (lf 1130507970141470742) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872483031964266987576) (lf 7305739393590442262542) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 32437673631771) (lf 116557158760532) (lf 140753059151976) (lf 32437673631771)) (node (lf 12416516248) (lf 7822347327737772490804) (lf 12416516248) (lf 12416516248)) (node (lf 17248755873) (lf 103365904982064) (lf 17248755873) (lf 17248755873)) (node (lf 3244303) (lf 101160438923284) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3539277) (lf 846773497304055834) (lf 1204359)) (node (lf 55528894308389) (lf 1144031961552699420) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182403) (lf 9372080998813587701818) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859755) (lf 882782497342128140) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 3383707) (lf 120957017128992) (lf 13624270987)) (node (lf 12550791339) (lf 7896134291938117009438) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 138003474382860) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 990910674673270796) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 95666437832750) (lf 990899681972748336) (lf 1812127763)) (node (lf 3288703017) (lf 9371756733043346669614) (lf 3288703017) (lf 3288703017)) (node (lf 7986683991) (lf 1130507970409906202) (lf 7986683991) (lf 7986683991)) (node (lf 208915598835820) (lf 1153030365788028942) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 18143888236565) (lf 1144040757645852677) (lf 140750776565830) (lf 18143888236565)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930430971941) (lf 124806918438968) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195163) (lf 120959432949780) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3359067) (lf 990896381961420826) (lf 1105927)) (node (lf 8412526040113556504708) (lf 774706003366477854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 9298194953222417596492) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676941) (lf 846761401736445964) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835723) (lf 112159112134684) (lf 8560118002699601379364) (lf 112711552835723)) (node (lf 103915460059301) (lf 1035914782559649822) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 1022425976594284558) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 7969669057857863204878) (lf 958549) (lf 958549))) (node (node (lf 83418980840616371656237060) (lf 12483338298) (lf 7969849224932702535736) (lf 83418980840616371656237060)) (node (lf 12148170915) (lf 918829987535618094) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 1130507970812559392) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106302) (lf 828746997589819412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214846479) (lf 1135001672419213340) (lf 2214846479) (lf 2214846479)) (node (lf 1564735) (lf 117661569302606) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 127555966140515) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260709) (lf 6789122477532624715798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3359079) (lf 846773497706709024) (lf 335897)) (node (lf 2751782949) (lf 7600869293167915466782) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 9372081009808703979598) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 846766899294666764) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124972175) (lf 10604290078) (lf 1153022670817132582) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 124807723646996) (lf 1728595) (lf 1728595)) (node (lf 1040503) (lf 7969714093854136991758) (lf 1040503) (lf 1040503))) (node (node (lf 3825410071) (lf 17046683655) (lf 140752253812792) (lf 3825410071)) (node (lf 134702859460773) (lf 9371981913024715604014) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053717709) (lf 124805576261668) (lf 139103053717709) (lf 139103053717709)) (node (lf 3547567) (lf 140748226035732) (lf 3547567) (lf 3547567))) (node (node (lf 88521357582479) (lf 14227767324) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796044446) (lf 139652339056726) (lf 139650796044446) (lf 139650796044446)) (node (lf 7047274597) (lf 140752723673156) (lf 7047274597) (lf 7047274597)) (node (lf 3375413) (lf 7010591492808599076886) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 846764701210902554) (lf 548871)) (node (lf 88521290481808) (lf 1026933971449659420) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 9371873833230728282170) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 6789041407241773760524) (lf 811051) (lf 811051))) (node (node (lf 1138699) (lf 3506553) (lf 7969849211738563002400) (lf 1138699)) (node (lf 8560118009301034123428) (lf 837756398149779486) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 124803965157388) (lf 13758980291) (lf 13758980291)) (node (lf 958547) (lf 140750105968652) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 1035922481221517356) (lf 855787295105073200) (lf 5436088337)) (node (lf 131403384938639) (lf 9298122878036193493036) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 1022435872735952918) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040507) (lf 855787292823371790) (lf 1040507) (lf 1040507))) (node (node (lf 50031738740763) (lf 1144030862511161428) (lf 1153030369009254462) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 9371873829932193398836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17181671584) (lf 1022425978875985968) (lf 17181671584) (lf 17181671584)) (node (lf 3195157) (lf 104466221613076) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3260753) (lf 846777895350632474) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 139646433181724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 9371873843126332932172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224444023323630321834) (lf 1044912086343385100) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 3506559) (lf 140752253616160) (lf 1155085)) (node (lf 1417261) (lf 9371873817837565493278) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 124804099375118) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 720654007852498958) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 12080685108) (lf 140749300170800) (lf 14161207443)) (node (lf 97318524526737) (lf 116559910174766) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441748167) (lf 1022435873004388378) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345131228) (lf 140752253468686) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1279039888305635348) (lf 918821190502694940) (lf 140752254074968) (lf 1279039888305635348)) (node (lf 9224227824150619963546) (lf 126456320278586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 140752723574840) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473693) (lf 17180524564) (lf 3473693) (lf 3473693)))) (node (node (node (lf 581639) (lf 3490139) (lf 140747823775770) (lf 581639)) (node (lf 88859811084653856798556166) (lf 6641611579735509680158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 954876376740692046) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906480301) (lf 990876589812301836) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 116553869918213) (lf 140750106165284) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 9371972897029367824414) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 1044959917650018318) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 5903651735997144842254) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 13825531982) (lf 7969876246530466807864) (lf 10256777027746147745798)) (node (lf 1482805) (lf 927837186790375470) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 1022435873407041568) (lf 14564384981) (lf 14564384981)) (node (lf 17249067261) (lf 972862187813158932) (lf 17249067261) (lf 17249067261))) (node (node (lf 2080595991) (lf 963865983540641820) (lf 2080595991) (lf 2080595991)) (node (lf 4228243487) (lf 138552290541646) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563297027211302) (lf 17181925564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 720658409120333846) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1106053) (lf 3359083) (lf 1153018272367902752) (lf 1106053)) (node (lf 3288670245) (lf 9297969747952281223198) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1035944469373599828) (lf 5973352521) (lf 5973352521)) (node (lf 16040714415) (lf 6789194529629104635916) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198697611) (lf 954849988058529799) (lf 1044938478783889446) (lf 113811198697611)) (node (lf 26941189316623) (lf 126455380754476) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586627) (lf 124809065988116) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 1153011674090078222) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 1135009369605242938) (lf 120959031279678) (lf 5972893717)) (node (lf 1098979476296319140) (lf 116560312827956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6107619359) (lf 140752723410980) (lf 6107619359) (lf 6107619359)) (node (lf 3227913) (lf 792724797103849492) (lf 3227913) (lf 3227913))) (node (node (lf 105014032031895) (lf 15435874332) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325409) (lf 17046683738) (lf 4228325409) (lf 4228325409)) (node (lf 7047258153) (lf 1044959921408114758) (lf 7047258153) (lf 7047258153)) (node (lf 3522869) (lf 1153022669743390742) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 7969714100451206758426) (lf 286739)) (node (lf 11208532131) (lf 963886874261880860) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 963872580879171642) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 1152999579327774732) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 3375485) (lf 882793493264105504) (lf 1812062219)) (node (lf 3959808043) (lf 7600977379558972555294) (lf 3959808043) (lf 3959808043)) (node (lf 927853687049044106) (lf 103363489062924) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 990896381021896716) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 11678031918) (lf 972880885416919088) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 1135001672419590188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002018649834406084) (lf 1022405086678351898) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 140750105985038) (lf 2089211) (lf 2089211))) (node (node (lf 85232590957989897477251082) (lf 1026938371845161046) (lf 1153040264614051902) (lf 85232590957989897477251082)) (node (lf 105016045559987) (lf 963869282344288308) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 1044959919931719728) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 127555966140436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 990893083426488346) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1144052852273938460) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 9371900864724097204300) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8389501005) (lf 6493929530858903093260) (lf 8389501005) (lf 8389501005))) (node (node (lf 24740957921293) (lf 94560953008135) (lf 792723699739787300) (lf 24740957921293)) (node (lf 11068262641749675245580) (lf 8486457123895660675102) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990904631520952460) (lf 1022405085873045518) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 78070694445070) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465171) (lf 954862082686615559) (lf 855787295641944120) (lf 29139004465171)) (node (lf 11879686313) (lf 126455514972206) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415255) (lf 140752723329050) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 828744798566531092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 1035914782559158300) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 116561923440716) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 124807724630084) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178785) (lf 17181671444) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3318163) (lf 140752253567002) (lf 1630343)) (node (lf 127005338443943) (lf 7822203200455068467230) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 8486466157483194499150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 6789122472035066576908) (lf 8523735119) (lf 8523735119))) (node (node (lf 43432789811215) (lf 117656670355484) (lf 846773498109362214) (lf 43432789811215)) (node (lf 130304007577741) (lf 7895990184446622285868) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855776862350) (lf 124805307432980) (lf 130855776862350) (lf 130855776862350)) (node (lf 16980549861) (lf 990876589946519566) (lf 16980549861) (lf 16980549861))) (node (node (lf 711652314142883974) (lf 1106010) (lf 891813886658396216) (lf 711652314142883974)) (node (lf 11363716796102272647188) (lf 9298122879135705120814) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368585) (lf 140752723378208) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 828750296124751892) (lf 3162371) (lf 3162371))) (node (node (lf 34636696838159) (lf 954862082686615580) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 125358553464916) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288167) (lf 138003474792510) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375405) (lf 1153009475603660822) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3285391) (lf 7969822190140798730272) (lf 1646727)) (node (lf 7046832169) (lf 113260301500446) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 9372081013107238862932) (lf 14564270279) (lf 14564270279)) (node (lf 17248919785) (lf 1153018271025725452) (lf 17248919785) (lf 17248919785))) (node (node (lf 7600842263877932630150) (lf 1144001175226662917) (lf 990899681301659686) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 7896044227642150830124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 17181728788) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 1153012773601722382) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 963882479369502796) (lf 140750643232836) (lf 10805780631)) (node (lf 466997) (lf 138550545711156) (lf 466997) (lf 466997)) (node (lf 8523538511) (lf 124807187578918) (lf 8523538511) (lf 8523538511)) (node (lf 3178765) (lf 120957419438100) (lf 3178765) (lf 3178765))) (node (node (lf 855771900802187414) (lf 927843783054671900) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175926021652512) (lf 138553901154406) (lf 175926021652512) (lf 175926021652512)) (node (lf 15638257833) (lf 127558583386192) (lf 15638257833) (lf 15638257833)) (node (lf 3473723) (lf 972880883672088598) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 990882088310046746) (lf 1204357)) (node (lf 12013854883) (lf 1144030862041055260) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 1026922976333479994) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056431) (lf 792710503452540940) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 3473789) (lf 891800692518862880) (lf 11476770955)) (node (lf 11611234467) (lf 8486421095098641645598) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 990900779068473356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 792721505079378060) (lf 918829990421299246) (lf 855780691592855600) (lf 792721505079378060)) (node (lf 1450033) (lf 98967723868206) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364932) (lf 1022418280818081818) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1711436586065756268) (lf 1153029266276384782) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 86871821664394) (lf 138546787336199) (lf 1044942872669454404) (lf 86871821664394)) (node (lf 103916399648923) (lf 9371972909123995729972) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 124807187726392) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 972881979022753812) (lf 3277079) (lf 3277079)))) (node (node (node (lf 565253) (lf 3211609) (lf 972880883940524058) (lf 565253)) (node (lf 125906229502117) (lf 6862963501421172195358) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1026932871938129996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2072813) (lf 990874390789013516) (lf 2072813) (lf 2072813))) (node (node (lf 80999653353768227677749252) (lf 98965106622492) (lf 846777896021721124) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 8412679154799943008286) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472097415308) (lf 1022418280012775438) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224480056518695862450) (lf 5903633721598635327502) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 1135006071070359604) (lf 972880885953790008) (lf 46732801187861)) (node (lf 3959857203) (lf 837765194242801710) (lf 3959857203) (lf 3959857203)) (node (lf 972895731106496662) (lf 1022413883174158368) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304358953151) (lf 972859988789870612) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 18144022421519) (lf 927836086473162780) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135011022429913260) (lf 126457528238156) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8707908163813707907236) (lf 118759873077336) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326241) (lf 7010456384819777716246) (lf 3326241) (lf 3326241)))) (node (node (node (lf 335877) (lf 3391845) (lf 846768000148488224) (lf 335877)) (node (lf 1035920284480454790) (lf 9371729702649489375262) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 1135020364117262414) (lf 1646665) (lf 1646665)) (node (lf 2089199) (lf 7969714092754625363980) (lf 2089199) (lf 2089199))) (node (node (lf 81605370723237347941498886) (lf 139646903238684) (lf 846777896155938854) (lf 81605370723237347941498886)) (node (lf 6936768500368374268044) (lf 9371756731943835041836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 124806918242324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443547829) (lf 846764700405596174) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191810515078) (lf 16912523388) (lf 120958627741752) (lf 963857191810515078)) (node (lf 103915996995749) (lf 1135002771931217966) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696388194831515674) (lf 103365099675684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326211) (lf 87966299193364) (lf 3326211) (lf 3326211))) (node (node (lf 86440483642843358226989070) (lf 1144013269854748700) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 140200551866527) (lf 14362034262) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 124807723745348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408175) (lf 846773497035620374) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646725) (lf 3473779) (lf 855787294031331360) (lf 1646725)) (node (lf 12416524455) (lf 125354929586206) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 9371972927815693402198) (lf 15638143177) (lf 15638143177)) (node (lf 140753462198504) (lf 7969822179145682452492) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1140973581) (lf 11543814188) (lf 140752253665318) (lf 1140973581)) (node (lf 97318524477583) (lf 918828888023990316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 1022408384944848918) (lf 1744981) (lf 1744981)) (node (lf 7047159865) (lf 990888684574605326) (lf 7047159865) (lf 7047159865))) (node (node (lf 14563942553) (lf 954876376337989639) (lf 17181409360) (lf 14563942553)) (node (lf 101716906541208) (lf 9371783757939645825076) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576329144584224798) (lf 124809335062566) (lf 1576329144584224798) (lf 1576329144584224798)) (node (lf 3293453) (lf 120958090608660) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 1144016568389681180) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 7896125300132025040954) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 140752723837016) (lf 909421) (lf 909421)) (node (lf 3375425) (lf 1153025968278323222) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 990910675344359446) (lf 90119)) (node (lf 10625473221738958618640) (lf 954876376337989660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 7896134307331279798330) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 5903597691702104670220) (lf 909387) (lf 909387))) (node (node (lf 1646745) (lf 3408249) (lf 140750106132512) (lf 1646745)) (node (lf 12416589993) (lf 7600896314765679738910) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1144052852273938522) (lf 6107553867) (lf 6107553867)) (node (lf 140753327947952) (lf 972880883000999948) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 3288473613) (lf 963864887183458348) (lf 990893084902883376) (lf 3288473613)) (node (lf 105015105904783) (lf 954857685043019820) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308436063486623764) (lf 1022424877619511318) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693418338057388088) (lf 828740402130911246) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 50029859676187) (lf 1026937269984591879) (lf 990899682912272446) (lf 50029859676187)) (node (lf 101716906541208) (lf 7896134304032744914996) (lf 101716906541208) (lf 101716906541208)) (node (lf 17181671640) (lf 124807187660848) (lf 17181671640) (lf 17181671640)) (node (lf 3260687) (lf 972878680487821332) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3178833) (lf 7010555466210603302938) (lf 1597575)) (node (lf 55528894341157) (lf 125351037190172) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 7822347340931912024140) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056395) (lf 76971182817292) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3408255) (lf 1044923081460154400) (lf 11476885643)) (node (lf 11745452171) (lf 927828390697353246) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 1044959917515800588) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 1153040261258608652) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 1026916381478387758) (lf 1153029268558086192) (lf 3422773267)) (node (lf 3288702993) (lf 102266258800686) (lf 3288702993) (lf 3288702993)) (node (lf 5973401623) (lf 1022424877887946778) (lf 5973401623) (lf 5973401623)) (node (lf 141304224522429) (lf 120955809169422) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18143888236557) (lf 1144040757645852679) (lf 140752253927494) (lf 18143888236557)) (node (lf 102816351084699) (lf 117660227125306) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 1022435875017654328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 140750642249748) (lf 3277083) (lf 3277083)))) (node (node (node (lf 122887) (lf 3391835) (lf 1153025968546758682) (lf 122887)) (node (lf 8412526040113757855876) (lf 8486276979910565527582) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486189767) (lf 9371981929517390020684) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676909) (lf 7010456379322219577356) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 112155286536199) (lf 1153022670682914852) (lf 112711552868493)) (node (lf 95119232770189) (lf 1134993975838195742) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465167) (lf 124804099866638) (lf 5436465167) (lf 5436465167)) (node (lf 958517) (lf 990874390923231246) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 12483354682) (lf 990896383974686776) (lf 1237015)) (node (lf 12148170899) (lf 8486421103894734667822) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1022424878290599968) (lf 1777753) (lf 1777753)) (node (lf 1153061709118619838) (lf 103364427989012) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 4228128799) (lf 1144008871808172060) (lf 4228128799) (lf 4228128799)) (node (lf 4228341807) (lf 13825163342) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 127558584074344) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 846764700942467094) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3408231) (lf 792721500716531744) (lf 598041)) (node (lf 3288670247) (lf 7822230222052832739358) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 963886874530332756) (lf 5436416069) (lf 5436416069)) (node (lf 16040911023) (lf 846767998806310924) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198713999) (lf 10604306462) (lf 103365233737766) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 138001863180308) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 990879888481452046) (lf 974951) (lf 974951))) (node (node (lf 5972893719) (lf 17046757502) (lf 1153049060304551992) (lf 5972893719)) (node (lf 846777897163571364) (lf 9372080992216517935150) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 138553297895628) (lf 1022435873675477028) (lf 138553297895628) (lf 138553297895628)) (node (lf 3383707) (lf 103365099159572) (lf 3383707) (lf 3383707))) (node (node (lf 105014166282391) (lf 14362001436) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019321196232862) (lf 15301640282) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273498665) (lf 124807857963078) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391797) (lf 7305739397988488773654) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 7010483408616565243930) (lf 155659)) (node (lf 2617548835) (lf 1035941170838618140) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 7896161328929044070458) (lf 55530505150531) (lf 55530505150531)) (node (lf 614443) (lf 7010402336126691033100) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 3539321) (lf 990896382364074016) (lf 1006739467)) (node (lf 1400875) (lf 8412553054010376405022) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1022401787203895308) (lf 13758980235) (lf 13758980235)) (node (lf 958515) (lf 7305766414088694906892) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 1135001673023848492) (lf 882808892869345328) (lf 5436219409)) (node (lf 131404458745999) (lf 9371909854331165917228) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510599237829) (lf 124809334931478) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007707) (lf 103363623125006) (lf 1007707) (lf 1007707))) (node (node (lf 85231410240267290920763402) (lf 1144030862041055239) (lf 120959030394942) (lf 85231410240267290920763402)) (node (lf 11585104751532957843482) (lf 7896161325630509187124) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17181638816) (lf 124806381568048) (lf 17181638816) (lf 17181638816)) (node (lf 3227925) (lf 12617121812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3342673) (lf 7010591495007622332442) (lf 1335443)) (node (lf 95119098552483) (lf 1144039658134208540) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412634141899923931268) (lf 8412670172889455689804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389501029) (lf 140746883760140) (lf 8389501029) (lf 8389501029))) (node (node (lf 15944059559947) (lf 3539327) (lf 990883188492779556) (lf 15944059559947)) (node (lf 26941055131685) (lf 7896161313535881281566) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1022399588314824718) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 747675606019375118) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 837768495663366196) (lf 1153040263674527792) (lf 12013756563)) (node (lf 11879702701) (lf 117659421818926) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 124809334964250) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345131196) (lf 1153049057485979662) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1279039888305635340) (lf 927828389891653660) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9224218816401005428890) (lf 138550948364346) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132933) (lf 104466221916222) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490077) (lf 120960775290900) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1171591) (lf 3539291) (lf 990910675612794906) (lf 1171591)) (node (lf 10847144904496058220550) (lf 95668115193886) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 9371900865823608832078) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 8559982881516640485388) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 116557158711324) (lf 990896382632509476) (lf 918828891447050372)) (node (lf 130304007577765) (lf 9298194927933650157598) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855776895174) (lf 140752723230734) (lf 130855776895174) (lf 130855776895174)) (node (lf 7852564565) (lf 6125012664882062114830) (lf 7852564565) (lf 7852564565))) (node (node (lf 10256777031044749778950) (lf 14228168788) (lf 990899682509619256) (lf 10256777031044749778950)) (node (lf 31339638464533) (lf 9298086850338686091310) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441764553) (lf 124809335013408) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249067261) (lf 120956614033428) (lf 17249067261) (lf 17249067261))) (node (node (lf 34636696870927) (lf 1035923578652311580) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 139651802185806) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 1022424880303865918) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260711) (lf 7969714098252183502870) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3391851) (lf 846777895753285664) (lf 1187975)) (node (lf 3825541157) (lf 9371756724247253647390) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 1144030862041104468) (lf 7047094345) (lf 7047094345)) (node (lf 17248936169) (lf 846773496364531724) (lf 17248936169) (lf 17248936169))) (node (node (lf 113811198828687) (lf 954849991481524254) (lf 140750106181670) (lf 113811198828687)) (node (lf 34637904994319) (lf 138550008840236) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107586579) (lf 15235514388) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 6789149494732342476814) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 927853678659469317) (lf 140750240579646) (lf 3825475609)) (node (lf 1098981675319574692) (lf 117659824472116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8523571279) (lf 1022413883576811558) (lf 8523571279) (lf 8523571279)) (node (lf 3260681) (lf 828753594659684372) (lf 3260681) (lf 3260681))) (node (node (lf 105014032031887) (lf 16912449564) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228259873) (lf 126459138850916) (lf 4228259873) (lf 4228259873)) (node (lf 15638257893) (lf 140752723689542) (lf 15638257893) (lf 15638257893)) (node (lf 3359035) (lf 855787293360242710) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 990879889286758426) (lf 548899)) (node (lf 11476967587) (lf 1026937269984591900) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 8412679170193105797178) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 693631310173995020) (lf 1941707) (lf 1941707))) (node (node (lf 5033287691) (lf 3391869) (lf 7969876233336327274528) (lf 5033287691)) (node (lf 3959775267) (lf 7896125284738862252062) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 124807187365900) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1153025967607234572) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 11677319175) (lf 120958896963632) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 1144008871808548908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990910679573217476) (lf 1130491477735243802) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056379) (lf 855761999895183374) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776339) (lf 1035945571099918422) (lf 1044956072580546622) (lf 102815008776339)) (node (lf 105016045559979) (lf 9371909858729212428340) (lf 105016045559979) (lf 105016045559979)) (node (lf 811075) (lf 140752723509296) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 17181409300) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3490133) (lf 1153022670011826202) (lf 106501)) (node (lf 125906229436579) (lf 6420241643651337650206) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 963882476483821644) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 846759202713157644) (lf 8389500973) (lf 8389500973))) (node (node (lf 42333143965709) (lf 95666437472284) (lf 990888686051000356) (lf 42333143965709)) (node (lf 11068532859376786292772) (lf 9298113863140357341214) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062962225558880396) (lf 1022407284896333838) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 120955808677902) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122323) (lf 98964972716084) (lf 882808893406216248) (lf 46732801122323)) (node (lf 11879686289) (lf 138550143057966) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 140754333941786) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 103364159520788) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454295) (lf 1134993975837704220) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021037) (lf 117661435084876) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 108864268427334) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211553) (lf 5903651740395191353366) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204807) (lf 3342687) (lf 990882088712699936) (lf 204807)) (node (lf 127005338427555) (lf 7895990176750040891422) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 9298122896727891165262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 846764700271378444) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863667727) (lf 125353251864604) (lf 990888686185218086) (lf 43433863667727)) (node (lf 103915460010125) (lf 8486285994806401679404) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 124805575901204) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549845) (lf 1153006176531857422) (lf 16980549845) (lf 16980549845))) (node (node (lf 7895918115861830975622) (lf 15301910628) (lf 7969885253729721565240) (lf 7895918115861830975622)) (node (lf 11363716797751741415444) (lf 9371909855430677545006) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564368537) (lf 1022408385884373028) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 103364830691348) (lf 3195139) (lf 3195139))) (node (node (lf 2080563215) (lf 98962086723612) (lf 2080563215) (lf 2080563215)) (node (lf 69823216607263) (lf 126458065109076) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1044959920871243838) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 6125057705276382412822) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187973) (lf 3482023) (lf 990893083829141536) (lf 1187973)) (node (lf 7046897705) (lf 116558836432926) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1026938369496268886) (lf 15638012103) (lf 15638012103)) (node (lf 15906709681) (lf 846777894411108364) (lf 15906709681) (lf 15906709681))) (node (node (lf 7600842271574581174406) (lf 1144001175226662919) (lf 1153030367398641702) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 837764094731173932) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134467) (lf 1022401787874983958) (lf 14430134467) (lf 14430134467)) (node (lf 139654554501334) (lf 846773496498749454) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12416393367) (lf 1026932874152804428) (lf 972886383780364358) (lf 12416393367)) (node (lf 3825639465) (lf 139650057355316) (lf 3825639465) (lf 3825639465)) (node (lf 5839118367) (lf 1022424878693253158) (lf 5839118367) (lf 5839118367)) (node (lf 3195149) (lf 828759092217905172) (lf 3195149) (lf 3195149))) (node (node (lf 855771900802187406) (lf 954865381221548060) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 175926021586976) (lf 139653412798566) (lf 175926021586976) (lf 175926021586976)) (node (lf 15638241481) (lf 17181728848) (lf 15638241481) (lf 15638241481)) (node (lf 3506491) (lf 120958896750614) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 7010510430214329516058) (lf 1335429)) (node (lf 8338730055520019054755) (lf 117653784674332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 1135009369000984634) (lf 112713432342723) (lf 112713432342723)) (node (lf 1958091) (lf 828739301008375820) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 3506557) (lf 7969885240535582031904) (lf 13624254603)) (node (lf 12550774955) (lf 9298077834343338311710) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162573) (lf 124803965648908) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023669) (lf 1153030365653811212) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 927837189676056622) (lf 7969849220534656024624) (lf 1204243)) (node (lf 26941189365801) (lf 7822230230848925761582) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269854716100) (lf 103364428587034) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 208915598884980) (lf 7969885230639977381902) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 102265185853586) (lf 139646433181701) (lf 8560262135479863541828) (lf 102265185853586)) (node (lf 103916399583387) (lf 9372080995515052818484) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 1022421581366280248) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 120959030247444) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155205) (lf 3227993) (lf 120958896783386) (lf 1155205)) (node (lf 6641602578041397330052) (lf 7600833264370896437278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 1135019264605634636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941709) (lf 1153003977374351372) (lf 1941709) (lf 1941709))) (node (node (lf 81000833945388945089052676) (lf 1089564) (lf 7231952429390097743908) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 9298122870339612098590) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 103363623280654) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 6124994650483552600078) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 1144013269854748677) (lf 120958897029176) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 9297996778346138517550) (lf 3959840803) (lf 3959840803)) (node (lf 1108004270019068054) (lf 1022418281220735008) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304358887615) (lf 120956345565204) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636831121431) (lf 954857684640038940) (lf 34636831121431) (lf 34636831121431)) (node (lf 138551150198964) (lf 138552156323916) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003056068993060733092) (lf 14765490275) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178789) (lf 990876590483390486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3424613) (lf 990883188224344096) (lf 204817)) (node (lf 1035923583082487942) (lf 98966650126366) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 1144027563506221134) (lf 4899528773) (lf 4899528773)) (node (lf 1958095) (lf 990879888347234316) (lf 1958095) (lf 1958095))) (node (node (lf 81605370723245044590043142) (lf 139646432673799) (lf 7010591501604692099110) (lf 81605370723245044590043142)) (node (lf 8707709976289488486564) (lf 102266124582956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513254010252525584) (lf 12617277460) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16443416757) (lf 7010483402019495477262) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 16912539772) (lf 140749837041720) (lf 1253401)) (node (lf 103916265447589) (lf 1144009971320176686) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804045) (lf 124807187562532) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 972865486348091412) (lf 3416479) (lf 3416479))) (node (node (lf 88521357615255) (lf 12482723868) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551768223) (lf 125358687682646) (lf 140200551768223) (lf 140200551768223)) (node (lf 8781695141208057757862) (lf 1022435875822960708) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457327) (lf 990888685111476246) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3506547) (lf 103364831084576) (lf 1253521)) (node (lf 15637749927) (lf 126454441230366) (lf 15637749927) (lf 15637749927)) (node (lf 1044953874296258756) (lf 9372081014206750490710) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1153052362330144944) (lf 990893082486964236) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 2214731791) (lf 837764097616855084) (lf 846777896827027504) (lf 2214731791)) (node (lf 131403519221927) (lf 9371864818334892130348) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972369429) (lf 1022418280549646358) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693418338862825560) (lf 1153018271159943182) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14564139161) (lf 963883579015348302) (lf 120960776110168) (lf 14564139161)) (node (lf 12416614568) (lf 918833286070501428) (lf 12416614568) (lf 12416614568)) (node (lf 17248788697) (lf 1044959919260631078) (lf 17248788697) (lf 17248788697)) (node (lf 3326221) (lf 140749299908628) (lf 3326221) (lf 3326221))) (node (node (lf 18144022470673) (lf 954875276826345500) (lf 18144022470673) (lf 18144022470673)) (node (lf 13356277955) (lf 918836584605384762) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 127558584336488) (lf 893027) (lf 893027)) (node (lf 3408193) (lf 990899680227917846) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p40121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d940d48e62a6130b0431653079eca398c0d4901aa46b197c34151ed8cb619fa72bc71d114748d4451491b879e0f2c48d4e459c8a395c0d4900c9c8b06940d58e448fdf47b43f7530591421d941f9452d8a5a1af2981c33d06a14c0601f8041065e0a6c17052ff8c421a0a3ebc7d70d394bf61138d5ea5f709946bf52d7a5ae01aa97cc2f906020ec297bc06b25ae030a97ac65f0cf94bce01f80410cfe188417052f1807e010c71685a71c494bbe32d85dca5db459c86385a722a54bae8ef87fc90c321dc43052e98e2a1c5c18083e6a5cf19442e3476d91061db403552e5905e081c3fd87bca5c7138495cd2b900d54afe03592bf04514b86364862f0b260db411085ab0e3a4b7e42f888b11354b760bb808a85f70bec12d52db8a6607e296cc83b0f2f22443cb52c782f64b1a968c20725a21e6a3c6c8930f194b5e965876aa5ab04840a552038e2a480a3bbc17902a906560ca8776a58b4b1461283cf167d4b169628bf890f7222c43d869c8fcf22643f3483f910620fa969c7b50f0322443c052d191061ee2957d2d1255e31e2968c56b0aea3172967c3cb175d4b3641492cb91261dda964c17d258f046c04552c587a62cda961c77711261e62960c8310a0d4afe3e0876a8edf01ac3b78840a57b01ac27192b9a5721db295dc83f2573220c41552b7869a0df295ac04f06354ace3c287c391061f0a958d1b507e506860bf808a833f0684014819ea55f15bc62b52ad865e147e33083168a2f145c352851ea55718dc39052a986960d2492a47458e2a19ac3a247f98ff2200c42752398e2648e28f5c711031247aa953c8030ff121ae43b886aa54b0c8417a48a391461fbc39dc70d0e761a541c552a3a3be22528f4c71107920634951838d0c1e47a2951c3c923714a8638b872f0d4e0ea294fc11501e54a7618e83f6a5370a1c1c3529981761054251529786420fda94ac48b09654a4e23d808aa523178c33e47a391221e8a947c76f00d549e62a69278a51b1c5c1ed8748a517175c2fd52898c7e19f2943c1a705714a16330868290e321c430852838cba1d0a940c6610625225e37987428ebf1d7c44b527f854a18b293ec0ef09a549ee21584b2a4f313c429f52778d4e1aec28c52758e2e0a941ed866b07521abc3a54845914a2112939c65d0e9149c644b88990ffd49be094819ca4db18f4316526b89e613d401a526981ca0ce2933c2890671150e129831a8a7b150c356853ca4cb197c26752638cbe18b2930c493092200d238dc70d0e3648f492fc70d0dd6194439d45cd8b2a173292ec59d0cca114437a85e0a4b7122c92547258c6a1b2c392474587b61d1292cc27f04f216ea436c59d0b42096a3b3c76710da1842391c72324af184444a88a510d92136320921705be0cbc12d47638ec62132423c899108d4956247848d0069494e018819ca4a31af4204c0a9081204c401a486990d222a2927c59f0b4200d2926c89d104321dc41047338ac61924399524b8c9a4842924c70d0e75491e2cd86d50c8616ea922d0911f4206ac74b524381de0a941ec8316a4830a9418b523f8b36191c908523da46a228a434c88b10d148ee14a82f2a473158436b872ca46f211491ac8a511291f7e43b87dea4670964333825ca463014c12c866723e91dbe43a876ea45f0ffc22a42ff80a6174417f825a86e3010413c821504850d9e1b386a706e148b6029827b05f60962064c03f05a20322915c78d032b224c3db4193832a003c0c9405d80c2017404880bca4530d0c1d452278cc20344064863f013e0a9c31650ab8d5e1aec29d509fa44e427c23090a2a14f429c855846f2145429e238846d214d489e231846d213948962eb84772411488e10a8241047e488636e836aa43f0854120521d86d60d9c36e82850bf5486e1b586df0b6610c290cc055080a122c229521784f609e416f5093a126118422f9094a12742742339092a42b35242308d4aa42711cc25952118e2e0a7c316520f8cca122c3164001802600042808416a413014c904520d80a609f4045520b87c219ac1f2520984ba00cc22b520782f60832902c05508ee022a901c71707c9480616b91f6a3ff47dc06591fd8c9a0b7a8fdc399033547e608b820ca3ef00fc06447c191261f0200fc053003d47d613c8053042a09728f9c2fb23e1007e12e801f011547c6029827b04bd47be0098007000201ac21d87691023224440851ed8ece225439151eb872247a634d855ca3cf089c3b051e58e26190c36a872e8bff17fc39188950ece1fbc43c838b0c1a1a722ffc5ff0c061a741c587d790f6222c3f94761882a1b3c05d85930b5a217c3b087d7103e478e8e4860f0945478633684d6a3bf22943f751dd889600d28e4c639239147162c986d10c6647128edc34306dd476642284e9082a1d9c4188504a3af07d418081f28b73166c2dc51d58f36220c3c2480185260e3a3b2c7651001474e3908603071547462118034a39f08f42cd842b0b81473636686370e39470e1c6868f2385472e45387f191321fc28e4c0bb0575471e19e838aa38b089c2d651c3871e180c38e51c18f022244413486f8e1a195c148873b07031844453889910dd0dfe1c0808506fd46fe36086350e3946f61a4825ca3771b1c1ba8702a3731c3c0c6838ea36f0c8432b83cf07e61cec8dac7fd2367229445151b1817606ba8d7c40508b5) (ReplayFast.packedGroup 6 0xe329b8c56326e14e762788514a73709fc12c5399886e133a9cbc417101e01aa9cac6430daa1cb29c9c82d1109109e32284270b714e46152831aa71f0284078538d8ebe221a9c5c28307091c8e2418722a71304a49c3c17702a94e1636185e50e014e0e3b587d104954e0615283a8a6ff028407c537d8bca4b1e31892c6a6f7158c2c653798c6e1c729bbc7570f054dd60a693738f2e1d72215c55f085613c42a686db0a2949ee24586450abe49ea9b8c6490e594dbe050929ea6db0284079536b8916133a9b4c66b112d4d9e3358748a6cb16a49b1c50526c320dc431535f8c6a1c729acc6450db610ac2dc53558c8648e29a9d2370e394be6951838ea5ef19a444b52e78c92159439647238e160a5439152e18aca10c2123c281048d4b560948154a58f10542d452ab8cd21d0a913c11501ed488e148885ea4370ffc22b51ff8a1e15628fdc5490dfd47ae0269358a3a701349aa51c7806e4bda8e1c70b25c146de021921a914b0a0c1c145ff8e1617fa44cc70b23a5224e0279352912312148f5484d80a62132445c03f244d22260209222910700fc8ff48818e16470a43fc70d236d1d8631c87608b9316542e4487d8e2e4be243cc711238d21de02492d490eb165497342fb80a60bea439c287258d2006388880090e31c2c955486582ee0df22a1c2a30a850006234800090bb026c8fd45cb8b2a172a1c7c711071d16a62c985a8827f00e409f45c78b2a171a115c03b045508b601d822c845300ec1144419807a106220bc03d082d106e01e841a818300dc06040bd806e02f205fc037017d030e01b80c2829b01240a6414b8092052a0a7c049029d05260248148828700e40a140d9808e036206ec04701b9036e02380da81c3011c07040df808e037a126c04b0499093e025824e8497012c12541458072051220ec03d083909460258250828300e40a0443d809a10f221fc04d087d10ee026843a888301342204859913221723b8c8a50ee120b645288648f6722943d9475990ea1d62405c87510151f3e43a87ce8f8b21d43e2477b90ea1dea3c3c8750f0d205e43a882c902b21d440b4809910620223e6c8830f991e6e441879a8f1f220c3c74803910620523f6c8030fd91f6e40187da8f63200c3d8483790b220da411c85910451ebe42c87ae90bf21dc4384857911622223f4c88b0fd120ce445883290ab222c42f47fb8ff6215a407c7fb101d210e3fd8842905f1fec417481b8ff6206a3f0c8550fc11f4642a87d08f8f21543e3434191260d023abc8930ead201e44988068f4b224c3d2475591221d52428c89110a11f2644887c88d3b220434e47e390fe1a723b9c87d0d391dc643c869c8c2321cc30843418fc60d02035c77300d51dae3b8806a8ed31dac035475d8ed201aa00cc75d00311d663ac80188eb71d6c00c47578eae00629aec4150c621b3c25180ad05ca08842d6438b8e220e2a1c9c71107250e36388838c87231c441c847218e161c828dfc70b237d1576387855c8b57164c2d545ad8b2616b28f3c63923cd4d0602a9340a67f013c99f53378c824cda994c59f26511dde0288776a53f013c94f52ef8b3a4bba9adc63f24694c4e31f9312a55b0a6c95652738e2a49ca941c71525054a36335928c912f1c5444b42ff84f60bfa918c279246148ce02992328193046406452598b364962917c055245d490e33692428e671c4c39952298e2e48a290fc279243d489613f922484b3014c12c425b80a6096a12ec05304b90986029826088af015422b445b80aa116a22ac05508a9114e02a845288b3015422c51af80aa46ba3a3c7150e8d1d2638a87488e871c543a1474b8e2a1d2a12fc05304bd09060208240a37b014c8de43b18e2e0ec2398c7130e61033e01f80ce819700fc065421f8b42087a205c59f081503d602780f481f3013c07c45e18b3a17820abc05102ad0566028815882bb01440ae415b80a2056a07bc04f01ed03c602780f081e7013c07940cd807e0332068c03f01a1055602881548b77166c2dd45bf8b3616fa2efc59d0bbd17762ce85dc8bb716742ed423f808208fa123c041048d090e0208242848b0104122442f808610ba216c043085910ce02184328863010c2184435808610d21d4c71707510eae38b83aa875b1c5c1d643af8e2e0eba8e6c70b239916f62cd85bc8b83166c2e047358e261cd2397c7130e5d1cb6389872ca6731c2c99c53018c824c02436c05310d91d563aa8018a6b3043c9aa53578216043c839535588c24b8a9a9c0f101464d46052862ca69f01ac09f878d0ed54d3622b859f080e1af29a5c6bd02664d129a4c62505560aa435e934789ee13e401a53458c4a188c055924ea687421c8a083f12235172632885c8a683101422a533f814a03ca99ec04f00a60c5299dc633044e0ada99cc70f0e1a321a99bc33724694cd60f4858ea1e73c6c17690f2a6673e2c0d29036a663195c3288b62a65f13c428d532d9d2a3e7c0d5908ea657124c07580aaa65311d423c840aa64f06940d58e4ca64b05fc1be53238cbe4c8624584d2a63f008c012819ca63b3e9482481a91d311fbe38587eea6370a5498cc3d30cae395e3858e56a62f1b24317871d8e161c7298ac3d10e351fae3f587d990ee1f62989c03f008612f2988c1a91a294c3e1e7891489ab197c26a530da36a0fd238fc70b0e3d471e14a91c6a617)) (q (ReplayFast.packedGroup 6 0x18f4a19c3b5284d1a1e27894328d0b1a1c3098684ab0f48dc2ae5585a71a1bfaac1c5c70dfe10dc2a3853aab03419c84583eb20e555fe0bb815aaafb4e34381557b88a21bd429d520f8b3a483a9e4d2a7115e4922433d3c910cd55e63a6872eaa9718cc1ba82272a954e4e9c985c68fcf1f9c4435577a49218241c555758fd2215c43d835309fe1c0aab9c375260555c637a85daaadf17bc32d867caadb08242a9858e912f197444b556b8dfa1412ab4c7670fa91dce42f8772a8fb51f492455678416163aab2c8611095558e4118862aac311ec21a555f88f610baaaec75326e1556e1e58293296555663a6872caaaf4bac1f9555585260e2aaa9c1772aa30a2c1c251cf8c9a473aaa7c6af075d55362db851aaa9716ac380885990b2221aaa4d1b32491501e3239406aa8f0d3c114545f88ae114c90c945eaa8b04b409586bcaa87026408891f7019652ec0789541891619b4a79553f90361e22a9ec103017e1de440184c3087554ee15182572a73199c1895537805e07949f15535822607841065521aa421d72a99c5012a6304840a1552f8c26187c25b44bd897a185c25a552d896212a431652e5821a4b9426d552b86920aa41d7552988be0ff40a094f1082d549e234834f2a0a08a43e3880c861b0c34a795525821a1ee4415820709b606d425f94baaa47041401b8169028a1e443bd928f000e02fa3e9c17704fa0e0a126c5c5049a110440d87d2aa431e5c3e48149049606d417480f0aa3f00dc084875c8b9f173c2668454aa3b174c2988456aa37041401b804902421da43c69512aa3300bc01581a2aa2f05ec0899292aa2b000405f551383560502a88c123034a0502a87c5fb2a1a17022d7c47b0c7e16baa86c63b0bf5542e2bf8682aa131b742e0550790361e82a82c50107fa105aa81c07f01951f86331874a86531dac3f08328aa030f3c1e38bb0a9b7536c3df54ff8292005412554fd88ee1162a7dc669264153e634f86ad0a3153de33583df0e9153d6309861f097153ce3269420a9e3203c3ca54efa3be53b63fe83f4a9d705fc1c254e982521ddaa73c4650ed9539630b862b05bd538e32586d90e6953860b681210a520532285c50b0a221af2a6fc12f01360e740d145af8b5e10baa6ec3470705536e3e4824ca9b316dc21854d7825e1af2a6ac1210281534e2da8242a9a309e412c54cf8a660562a66c5d30bf5532e09181a90281532604d80caa98f1f1c3c954c5811e036c05f94c3a5961e0aa60c13f28c2052aa5fc44b0859037604780dca97b16cc2888430a977026408880f28e7746cc8ef873aa9731ffc3fe87f123661ceaa5bc711296a217c3fa88ab0e7552d6348869929674924a58d1cb071547769a394870a76054c8ee54af8502090aa56c283048152ae107822d049e168c2e185faa527010c94954a988da04349714ce7807200f467354a787c603bc1f254a58dbe49ac28d54a38bfa4922a50c7d710f1527e96f85a8a93b040407f9066a937025406d5499821a040c76c44df807200f401d8f6889b3136403184dea92f0c241f4549588da37d2a49c11506024ba44495491810e02241c254838102520aa47c08100fe0e1aa46c4eb09ce31baa45c1770709522636286c71725521e9a3853ea74f1b349d348698dd6497c4348874a90b1abc35d853ea90701fc1c25481852a0bd2a3fc0870709486e239921aa8fb215c454547b841e08a2a3cc2cd048151de1808115067151d6021803f096d51ce1a193cd875e4f341d5546f853e51bca205471853e0eb2a37c6a7075d51b691e8720a8d702ec0d95469a47a1c7aa33c11701a151960ba815aa8c7044c07b54618f1a1e62a2fc6650c59517604d819ca8b702840ce545982220342a2bc7e906a5515636c83b506861cbc30c83aea8a704f41a9545184e24a3aa27c6c10e3d51363659378a89718c4a0d5449867a0e32203c40709f5511e24284a2a88b04f42845443908a1ea2a20c64b076e1cbaa1fc10909c650f696680c0a87704a40ab54398c420ec2a1bc22106ad50d6325872ea8671b7c35e54318176128aa17c37306d550b633286f508a2176aa15c2270da216aaa14c6cb0e3d509e36c872ea84b1b9c43d542385360c5aa10c29b0c59507e36d86bca83b19ac1ed874aa83710542d65419847a0dbaa0bc39d0d795056930862ca8274d241d753b7891619949db54118dba16e2a07c09900695036366871ca8171524282540986860ebaa03c23d0b7550161a183aaa4471964911540385560eb28e7c6db239d5006366871ea7ff1dc444a53fd8eda1e129fdc65310bd4fe61ff851aa7ef05e40ad53f5810610ba928c73f0e7a494490853f38a9a4fc62788518a7df1b7c1b553ed82f60e129f5c18507194fa61a1836aa7cf0e640cf53e587a2497a9f1c17502a94f863c68768a7bf08f432385c0a7bb191421853db8c021c729ecc33d07214f5e336862ca7ab139c28253d387320f929e8c29f07514f3e1a186bca79b0a941f453cba57213729e4c75f0e394f1e364871ca78b028c07c53c3853e48a29e0c09d23ed4efe11982dea77b12749ddc89f27731ebc0d753b788a2133a9dac40308594ece37886630e854ec6401882aa2b7456c2948feca75f035c78d53ad8bc64eae2a386fea75348f438e4219843208fa9d3c13d0a124e9638e93a3906e227a9d0c3ff08a54e7e38e92a3a546) (q (ReplayFast.packedGroup 6 0x331ab00ccd502da35325c5c5c517154bee0b08121029135aeb008de308ce37d26abcd5725f635aab0ac17102d233b2b09d28f2c231e440a0560f82220264078560d808200fc172560b820a582604880bcac0f36741f88d86a95f166c2d094aeac0b043c0808cc6a5c34b842174ce199c20d3c6af547f8b3a166c145947f0bf5261e1fe89869aaf09c41358d56ac0700f401d8d62ac0311bc2358ddca57f083c95f4d2199c2069469049d58c961a8c4ea87530e5d57fe082810d193d57f601c803d19c9325e64b81ab19c156ee011806f0195344e35586b70a76186c31184cf19aa352c6a48d4d2b76344aafdc287070957e60258cb9808e32e2afbc09901e957d690b825cabe70dbc1bf4d6f9ade36541338d7e9adf09d41358d6eabe31e740a555e19a8e069469355d19a96069469547f590be1fd41c84d97810e365a4eac3b906fe27526cbc089070d344e260852318952756351864b1b2e27542c285810e592756af08d97076e0ee4351864b0ea64dc491c8dfd13aa067c0ef95d11a2527562cd859f08662752af7c1752bdb079c10649d58c36379467a8d350a0219f430d95c71ada1a0c1a782d113aa06a465455d18b36167c21986ab0d6e051c29f85272ba2379467a95c70a0235b41a78b8eabd70e340d687af0fed57a661885e5185d579e0b385272bcb052c96cd2d90a95261e29189869b2f365caf0d5e11b59365e3258d970c361d4c33e5527834e041404881b7017a06560ca82069b2f1d4ca93859b0b3a17ec1448d96aa4f11ec23b847d01120ee4ae3861b0b3a168432582ad0ea61a0c168832f04b637946b68ca91bfa37bc6fb8cf51b0209bc24e820f2a4d578e2308768abc31c9c6d455df8b36167414585fb010e0e1a975c59b0b424baaaeec7271bfd576e8ef87e4abb300a40654d199a3a34641a78cd2abaf058c0a555d590161e7266dc3f119b5574e6fc86fd1b5157467028dfd0dfa36b2ae7c47d0bf5573607284d2ab970fc46c755c98c1e1572ae3c59b0b420a1412155bf850a0b829b2c631082a4d92adecde50a0237f2addcd470a023532adcc3370d0556ce2cd859f0a1e10c2ad8c2ed065122f645c88bd011556be65181ab19dd501e6d583f11b294bae1418242a51734fc69c834f19a9365e6aa8dad07e2365a904c32f07c53cbe145837c9e571d349414f1da5d60fda776c6dd280d334623b928a80b3012402c8eca8edf1dbc2a5498788da130421d93b109b524ee3098619062d24d640a884080b324d40258ef50fa63c2c0268f25130e175c79780590dfa3caa02cc04b1dea333c668804d1e4a261c2ec80592a8a533a02cc04d1e4a012c77a89870bae3cbc2ec893500b2334466786a70db61f4c1b88f0b1dda1bf4795850b1e3a24ec75c498780963bd40268f2519a2333c4c3825d005e0874ad7853724120562ad7c04d1e4a012c77a898704ba00bca678f2b126a016436d87d31e161bf479784770bf5533e0bc94ce930f01347928089010a261c795853308ae264e0188158930f012c4c98ef4926b01640258ef5009a3c946688ccf0dbe24d429985371e5608744c3825d132709fc13e95b31e5d261e0268f25126a012c77a85331e56175c797898704fa56ca4c3c04d1e4a012c77a85d71e5e24d44c385332b763caa4c3cccf19a2013479280590dbe24d429b81752b5e3baa49ac04b1dea0134792893502ee05e49048f0b13263caa49ac93500b21b7c0258ef5009a3c946688ccf2b6124d60268f2508ea11cc04380590dbe146c27884f502b1101e0bc85332b690166203804d1e4a261c2998f2b2b7e016478e95c10dba16ccadc8f2e80b33ae40268f25130e14cc795852100963bd42808059126a56f42d183711dda0d3c3e98f0a80b31404290800900ae01641a695c58286570e3ca88430a954a2e13f928aab830ffc21855bf809a3c944c385331e5614840258ef5089211dc23991f51e5e3c7477685a72b7a140475c55bd801a015c02c854b083656de4058840930f012c77a804d1e4a489479795b71e56261c04380892b771bf41c28f0a930f56dc795804d1e4a012c77a92251e5e261c0ac81772b65261e20380311d7256e436e84311e3a14044c386fd0b4e3c2c1b18eecab73012c77a87d32b6556de0268f2502f256d623a855892770d3c2d3893a880f012c77a804d1e4a3344667840702f214cc23a95b182b200c4aa285d908ad264e2eb86fd1e5d101e2038eeb02ea3cac0258ef5009a3c946688ccf2b62175c2ec8f2f2a8a05540f38f1b13264fb4ad9c6fd1e1556c60258ef5009a3c946688ccf2b6200c4017812b04ba14dc0448456ab6305d40258ef5009a3c946688ccf02b2055429b81e7043a3c6c12e899384f609f477f83eb1e15101e0258ef5009a3c946688ccf2b5e14dc4c985d92a8a101c35e45378a6e14e435e55af80963bd4ad7821d2b62522c78555b187e20fb477f922d1e3556be13d827d2b5b3bfc1f88f0aab571edcad4c78d027d264e795804b1dea0134792921b1e3a47d49128eed0b7e3cbc2d389870a92264a904c087010a4822ad3c27d04b9569610a823ea5cf1b5c97355a3823247daad0c34905520ea2acfc5e12736176aacec5c1050a16e2acdc5f90d01566608c84b6ab2f044c9c7559580a2013c0fd559382f60e1aac8c751112d563e3af871eab1b167437a8686ab17146c2568518ab13) (ReplayFast.packedGroup 6 0x32a1bed54d223209c4859802f04c65b2411f82430c8e09ac86a825905360b8cb3d93590052540c1be56c984c600bcaa6911904d6435412e82712166009400e80292cf649ac27e8065023e361c6c4834d06b63de42ec814322221e5442196c914024452b64c4dd1fba01a403296d4aa9b009400e802f005259ec93582630062361c6c48f792d92444423b96cd21aa099485996d70dbe0d6c2e9951d2a9a17eab6bd3250486534caa656c9ad920d341bf56c9acf613f426e8fdd00d20194131811f02861e5442196c9221e537488a96d58a52152aa6ec47b006236240bf96bf297a4c94a6e836f2b1a5b462db85faad93047c032967b09fa050c3c8880b09ba3f7403482631b120ff4ae1841b222a168c0bf96bf08fa4c942fd94dd2b1959ee26e8fdd04c600c4b64911106fe0d341a3967b1ef25b541b794d92da15b567bc967b06fe0d34b64911109ba3f7413180310dba5b0cb68d10f2b865b42b63d0d50baa0972ae1c52900d20194a9985012b8559ee131802f223209c4859967b0482190426e8fdd2d9244441bf834d005e446413890b304c609ac86a825924663de4b3d82412d8e445414d82e327da41948ff84dd1fba019408f80311b0e3624b1f8799222e1e34a9695330866443ab67c1e12a8559ee01796c92d9e1a7cb3d96d38c7616e2b68d4eb222959ee88c827121660dfc11e8263070a00bcb648263223209ac86a825d0b860dfc26e8f79069a44447ee806900ca018408f8031010e01fc0bf817b085a445483284970a525b4473781ab027e1e2c3c888110ef659ec21f56d1805247daadbd5b70a955b3e131911904d6435412e92330bb55b362eb825cad9313747ee806500c2098c08f802f1b0e3624b6391152d923de49f6837f20ca0d341a3836f2d9a446413590d504ba176435e8131204a06dc0d295abab56081ab66c4dd1fba01a4032803129b2443c28095330f2a210c2a584dd0a4e3f72b64d6c906fd5b2e12c90d4ad931a9434f8d871b120d6c36e90b304ca09c486a8cd122315b1e13194eaad8b06a4b4f56c388f610c2b60c47708ad5afe50096b2ad7b06a473796bb822e5ae625680caad6b5ad473756b382fe11f42ac44dd89ba5acab5ac4972b53045c06544dd9ef204a48128263005e00c46c38d8904d209bc13b90d52166446412e85d70baa4444aa2963b0dbe536488784dd02f205d488a9065034a148cad444dd84ee4464131802f04d2435412e85d7222200c413790b31b0e36242ea95452c761b7ca6c910f07fa0d342e18f7900d2019408f84dd222a14040a1878b1022148c21f44dd806209bc85982772232361c6c48263005e09a486a825d0baa5514b1d86df29b2443c1b9812b11120ab42eb91111ef204a4812847d0ab21374b5a96b7834a4192b5ac5212b525aceb5990feab533de4034806504c6047c0178d871b1209a4137827721aa42cc88c825d0bae17542e191112a8a0ff4b1d843f069a56a440944dd804a0074045943d022639bc77b911309861372b59c17704c60e12b58c11723ed5abe0798ef6ad5b125c24e96ab819639bab54c12d005e55141ad94d2ad4f06f40dc8fdd02524092b52c4fd0a0210b488756a387fe11cc21656a18212127405f569f812202fab23c6f32c8d5a76230843aad37058c0db92d102955a6607e849d098e5312b4bc1df28755a4e04780fd01b55a16aa28156a3ff361c6c481b5037a550c77b4a01ad0a59fc83285550a9a155c27e9683222e15fc8ff855f1ef2444c887810d140239bcb498fdd2d2a40940d2812324555a560948158ad274194090922b034a4094a64969181020e149a1568f81325a3a500c467093a06ac50192e50ad22802b47c11101955a360f5964ead1714ac21d5689a9760f64afb5687850a4812b41c1b503760704b415685acfe41940b48f78ad073f74b279024ad0319a43a4567f8b0a446ab3ec46709b559ee00980beacf3026c44154e7809a539ab3bc01d004a022a1b1c01b0046022a1adc36306b61af2b3ac4610982136ab39c401085d59c641588290f1e4b2c09f800f017d59be256850f08594e5e02683fd272d59b614585faacd70704aeb56698cca1772a88c1692a21599e04e809f0c5959962db842eacc7131c0e280daa9b311eca6c566185e20362ad2c2792b49597e26180daacbb0724a4d56138072584ab2dc03902da11b4b09565983ca550ab2bc3fd0b8a10f2b2ac1ef271d594e047849d018156e632095b8aca31584398c6d70e61593e0bc943aac9b26bc4d9856f1371592e08891f6a87b00fc08b808a89bb119c081849d011e50f426e564988be0ff421d8417100e204ab23c6690e9521e61e38878ac8b0f2c149873aa9c70ee4a7156438c764bd2182c4cb099a18b217cc2f9060a18b2b20c45d01062014a828497019558fe294814a857b048c1a7813e856b0ad430182bcac7b11dc2eb9340ac7716d41b85639841e1f443e382290642092ab1bc7d1049d514601d8167009211c4a28563582c604940db92d1029158ceae18140ac630994107822cac5f0a2c14185baac5b01fc0418558ac57205494780050875028e05182f901e948ae103922b028158a601e8469251d589e04a80d8ac4b1b6436a8242ac4739dc1f68e829b630fb46d8562185be0b9408c80caac3f14a4688561d850e2192b0dc3d903395866050924e99c333846ce561781fe)))) (q (q (ReplayFast.packedGroup 6 0x12b488b55d588fa22222dac13b09fa00e41bb811f006241940d281ab204a39bc88b812929ba3f74024837d23fe0b9c88a966f221e444c233928f0f3a575c29096b30afe4d0a173c5012d4a12b488740b5819a42cc7bc85b50ba23f7405a9065222e575488a94dd05ce0584024803906ee047c947879102860d341a7837f21fd594e29095d6abab058408f95d52d5e05fc3cc90ff0f1a0d3c0a155d5acee15fcb4840b59ef216d42e88fdd019a42cc88b80b52cee5754b1fc5812229575688980fb02c2012401c8377023e11b4947879102864e5e1a6834f2b2643fa05acf79019a16d42e88fdd272e39bc0b08049216600e41bb811f005e05f40bd911521fe0d3c0a187910f8a02d4114947b002e4354aea96cd222157562319634816b0ddc05a928f05cf11b488942dd85ba1864173539782c242cc1bb811f00520094017943d022e47dc0bd8883055a43fc14d834f02861e443e2947b2d9517460128129204a06940d490651cde05d4a1e45b58106117423b847d08f644448899115221e05b41be8fdd02521374b5b902486fb11f488a816d08f6443c23b911107fa444c22e8083023e00a4294837d10221e5cb4e963f097e130caea44dd80720ddc0148d871b1204a481281a91cde59640658ef7092e4e5a066cf7900720ddc01480251b0e36240668fdd0252409426e85b520ca05d4b2996ab0ba206a47379117287a045cb2c80cb2d7a11dc77b84972226443c888939782064e5ab55c03109fa536488796a98a0254a6b3f91148ba33de40668fdd2ca6548c2da906502ea13741bb811f005200742e89613221e03ec9029111222654a408484972d55594e6c38d8902da05ac88a90ff2d52570e29a96beaa4700bcae154cd88ee175c22b45d1819a3f742da906502ea13747bc8377023e00946c38d89299a4a4c88880fb009a584a2dac4dd019a3f740949025025a3de41bb802f006206942da910f08f653642db96650ba213f41218497069a1b7ca91958b1cdd16d62da9112ab87013402591112d9a43522dac0cd1fba04a48128f79021a541c88a817908fa16d2a83c10d034a05a408f8501244306ec91545b59ef205a450080cd1fba361c6c484dd02563de401c8377005e101c2ac91110a4214d402695452d521d74a69921d098220442e1844089bb361c6c495c3222253341ad910e819b361c6c484dd2222533488780cd06b7119c88940cd9b12361c26e9111299a443c23b8f7902c2012401c8377004a00bc01880cd2a3a541c03f80fb0eba1db43cb877906b616d4832943d022639bc8898ef72ca60ab411f8241068e48821adc029004a00740178d871b125afc9a3835b0705541e0b0804900720ddc00e92052d5e1e74a83928ead5f05f483285b5823e07040a440cd9b12361c26e9111299a443c23b8f79005e4454b5785a3019a08fcb6b85b10b46140423b8161009200e41bb811f005200c46c38d890b6a107440288070f2e1da4b6c82c70196517cb6dc52102995b66b208e6e8b6b00a424b80cb0b695b5e2808161009200e41bb811f004a03ec3ae806b2c261e5c407841d2d9241940d58e6f2dab47fc0a456c980fe50f42dace6f093a444a066d6af0b6a168c7bc8d891b0e137488894cd221e14040b0804900720ddc014801d069a0d1c11e953306d61e44405928f083a03ec24b9205019a05ec737810520c95abe6c48d8709ba4444a66910f1ef2058408f802f04860d34a99878b0f2e59ee293814ca94b00a4012801d005e5292a66c4770052009400e802f006253642db926b04860d1c36f94cd0d795906084911281ab14a40b0804900720ddc08f8029005e0ff428096352a660d3412185a30836201440388110f2e03543b456358a5201241bb811f00521e2c3c888110f2e4a3c06ac43b2c7e03ec25f80d52bab06d4b5744dd89ba570e231845f222a174488744dd9ef2058401c84dd222a14ac23e804906ee047c012801d029a1e7494780fb0116541e0be9503a0ca53760869112a36f541c21f45d188fa00bc01894d90b6e090c1a394dd236d13760b0811f005e00c4a7087990f1a137488794d90b6e13f4121834d02851376a7087990f1a05842e895330b460d34121437d82c201241bb802908f6444c887951f2c8239ba1bbc02f04c601a426e8fdd06fa43fc1378277216644641bb847708fa11ec8889115221e3de4ae1834d0486168c2e8437786fa43fc13490d504c600bc1bb825ca7df47540a445d18a020ff4a7095d508350dde018837d21fe09bc859827722324fbca6c910f1ef209a486a84dd1fba175c88885d1222a0ddcae145d180620df487f826f216609dc88c93ef29b2443c13490d50bae44441fe802f04c617442ea85c329a63de426e8fdd00c2361c6c495030ab205f4832967b0d7a04c4b1a567b89ba3f74030812f2c6b4094aa6c1a52c69540e1be90ff04ee446413790b3005e098c12185b129a608fc13490d509ba3f740348065023e00a4012801d1b0e36242909347087e540c35e881b05c604bc3d09025029606dc832888982fa50f22e8c03106fa43fc13790b304ee44649f794d9221e3de413490d509ba3f74131834d068e487444485d70ba2444432095c3222a542c88b53ef86fa55341a393eeaa9b009400e802f005249ac1be90ff04ee446413790b304c6090ca6985b71402146aa81c02f053609629acc2c72a5a) (q (ReplayFast.packedGroup 6 0x1edc9685397a72e0352a6ec52322214e5e6c38d8922260434084810320ca39bcb2c8ef691631404887911708e60b9cb6c40d5816a44640619115019a3de408f8fdd01aa22c488785010a4e05043ca884308e2152a458cfdd016a44640619115019a3de4458906508e2149c024803906ee047c889810d26e947fe24b84da916300a44588e6f022e54f2458d1ff222211cc06a8fdd009202d488c80c3222a11c40668f7900720ddc08f80310dfa43fc0bd967701f6044c3b496131dee4b2c45851ff81aa3f7402480b52232030c88a8471019a3de41bb802923fe53843cb91172d7239bca8f9112a57b206c03551ff88e200e41bb811f0062020c07d81170226539cb098e6f1dee1de4458d6a5011e125c05f40d59fba012405a91190186445423880cd1ef200e41bb802f23fe444429492bd20ca035488788b101f6045c08994e70eba39bc77b91130f0a204426180dd08820ba42e296ca81ab030c88a80b5223211c40668f7900720ff406a963521664e5ca9948b1a22602d488c80c3222a03347bc88b129b9570e737953dad72445a458c0b52232030c4589114a9bb012423883770052445cb5c8e6f2a3e1e5c43b81b504194af688c911508e200a40d594dd1cde445c23f80832d7147fe7ee80b52232030c88a8471019a3de41bb91ff08e6444c88785010a4e4af2a91c41d069a168c2d3824321654af602480391b0e36242a5876f1076042408187972579537601c8377006206ac737911729ba0b9c3b751ff9fba47fc0619115019a047cb3d51ff809202d488c80c3222a11c40668f7900720ddc012801d0f3a4a3c07d808b2226043483288b182f60d6e37e90fe8187033405a91191ef200e41bb811f2cfe4194061911108ea444c086846f116217440d58fdd1cde01248ff835a916302d488c911308de59fc832810d0186444423a80cd1ef200e41bb80312a7a114c25f95231fba04a40bc90252cee22c477b80472d4e4ff69fe949aaa4700e41bb810d2a4554f608685332a463f72458d065021a3de401c837701ca548c7ee85332d0622c4919552380920704919d28f0f76081a061c0c322250d6e3ae87970291030e0618377016a44640668f79007259fc832810d29ce1ee40da835b1fba04a481281a5040d0d6e0da804d016a44642328f79007203341bb967f20ca04343ae87972b85030e0268377016a446423280cd1ef200e4b3f9065021a4a3c3c894e70ef2047c0189523010e01fc0bf90ff2466443ca9e9613018613f41ad553d835654f2061d67f20ca04340668f79023e00bc018813f069a0d3c859823f055a030ca9ece6f2cde445a919cf790072013405a911908ca0ddc066810d0ed2201c0149232aa473de401c804d016a44642328377019a59fc832810d0ed2201c01495232cee11e4887923387fa5ab420c804d06ee02d488c8465019a3de401c810d251e1e443ae8811023e00a40178d871b12168c2d390b3048609041a6813f035639bc88b954326b23bdc26192332cae4352a91c04d06ee02d488c8465019a3de401c967f20ca04343ae879729ce1ee404195231fba54f410095c38a5621daa9ed0650382081aa91d67f20ca03347bc81290ba24094968c1bb040d4af673788771dee06d4aa1435b892e10b2066cf7902d205b4a949064816b3de4012835b016a05a40b690652baa445205ac35b2a4602d406690b31ef200e41bb8025003a4af488a847d2baa4194a9e808b140203ec08885211dee444cb5392d110ee3f740948533204a444404a846127fa597aa9ec0252baa05e40bf8fdd21fe0d3c08f813f0f161e5cb6a9064a57b0d6c05a8f7906ee047c018837d02821e2c3c887c910164af424b9691221e11a4a82841d082e44442d1801708ee33442fd90d50b86093a95ecf79016a548c1ad803106fa57641bb811f2a790df627e8501221e445c23d84ad08590d6e7bc80b52a4639bc1be95c306b6445408f83772c824af2a9ec0fb25790d6ea918377023e009400e803108fa52f4887953d1fba05840a0878b0f2e596c04580fb06b6584ab2dc1612d5d28065008558aa7b11f4a918377023e009400e8179011603eca9e961308be4444b1fca01080d54f609490250122007423e802502f2022c033816902d6419487f96c902265afc8898ef70a4214cc88883fd2a79570e7bc8d871b1258fc0b0816d02d63f7488a90ff2b865512b1fce6f2c8239bc1be80b5023e3de4a918377257a3de405a8e6f06fa58fc24b9523023e0ddcb09845d006244541ad910f085a143c88b4705a71a1c12b1fd523023e0ddcb09845d02821e443bd80311b0e362405f8091204a04c409786bd2c7e4454a8e911108c2444ab1fc11f06ee4af6b2d911286fb548c7bc803906ee00c427e837d222a05b4280910f08f610b424b9113021211b495e45b39056138a1bec4fd016a03348598f79222e11f40188d871b120df47ee812902f240942ac8581080e14d483291112a8a444c0b494bd098206ec230910f093a4b921bec161023e0df409f834d069e43fc0bf8f2e86fb11f408f878b0f2e5abc2c090650ab21484b3540b5819a42cc7bc80b5027604f42da96ab1cde06a48129117025204c40978fdd2c7e0df402484fd00720ddc01780311b0e3624280910f0862444c2d185b3021211b435e87690f8258c4b6356ab8052009408b80cb2baa4454280910f2d23) (ReplayFast.packedGroup 6 0x5a948898497222e0b9c73781092d8a1de43bf876d105e013426d81952221093600b94dd000e093488c835b049a446400384dd000e022401880170a4208ac7ee812b051a541ca6b424d8062001c04480170a42115c2e1951d1ef20ddc08f827f050a0a2c86a90b321fe083c1a781430f161f241274017aa3a3de4003811f002e444405a825122320a14145824d216643fc88a834f2b8a001c128911904fe435402580172222093488a80b52a3a08ac7ee8f79007204a4812808906ee00c4458837d2d4a1da4737849725965b12128c00704a244541ad85b5221e1f141289115002e444405a951d04563f747bc803902524094003808906ee00c48598d8711625a9424b9117095a39bcb6287790f1e1db415e804b21fe09f486a4d878b6a443c3e28251222a02d4a8e8f79023e58ca634c63b0b751f161158fdd1ef204a48128007010200a40d495c28b6b16d41289115000e0d6e141835a8b6b094488a800709ba178c003828d2166169c00b911104563f742da85391b1204ac6c3815304a244547bc8501081a446c3e28c690d0e0dfa634c5e31566280631d85bc8f8b08ac7ee8129204a06ec8328583222d16d6128911504563f747bc8501081a178c00b9111025a001c04480310b6a535c34f851b0dfa43fc14190b30b7e169c63445b584a2445400384dd84fa0d6a128c017049a444205ac03104563f74096812b016a444a126c22b2c7e3f7200bc22b1fba001c04280890062361c6c4801708c6117c2329115221e4464a5e8a010a6a551200bd51d04563f747bc8129204a001c0408029002e069483291172d7a443c88996a909b9005e1158fdd1ef2001c12690d504fa43fc13c90b3069e09fc88c951d025240941bb82bd0f161e4440887c504a2110421d80170bca08b2128c04d000e020401484bf09923bdca8180f2849b093487f95231dee54741158fdd1ef204a48128007023e361c6c48251050a42cc1a795d5057a050c0d485b52cb239baaeac00704a20a14859820f2a463bdc0408029009a540c07882e906ee1e2c3e4824a84a3548c77b8007010200a4026950301e603c417484bf06ee44642e2844110321f44128553d855a0912126d5231dee00a40038081009a540c07882e901e612fc1bb8283051642cc88c820f0499540ea8e822b1fba3de401c8129204a0ddc0da81e520ca0694a819232aa471324026951d04563f747bc803902524094003808106ee00a4aea84410b8a4464142828b216643fca9e928f0ed61e443e382bd2a4606a473755d5809a54747bc803906ee20443ae953d8206444aa8ec22b1fba3de40949025000e0214040808906ee00a4033805f02da05ac88a90ff04fa58fc141828b21aa444485991190b8a083c500852102a6547477b81d1012a132406d953f0881547607980f1097e0ba4126422b8456001c0448521010a5474a94ca012229535e229966908ad04c609894d6aa3b149c11555078d3e57ca432c08f01fa02fa115c86520ca444c11581672a514e5e32285ba845708ac7bc5221858e18b23cfc3fd2d3908ae4329065000e02040448377023e00c411592210212040c7378ef7297657dc0da82e902961e7c3ce87d1102a547486a82510496170c00b845522224d66260969ca44308ac02493970f321e743c6803906ee474c947910f000e022408f803108de118488c9111050a0a2c22a90b321fe17c41a796c309fa050a115c0390092001c1bb811f0062541c3e2822b272e474c9478799221e11bc3c6911904fe0a1414590d5216643fc107834f045a050c2d184fd2d8508ae0818ef7021239bc03195070f8a20544329065000e020401491172d72443c115951d21a908ae0038081005247dc15684bf1b0e362411590b3050a4d6488c84cd2cae4442115c00701020ddc014820f2a4608ac87f85a72441548e1a7947b055a47daa8ec00704fa09fc87f91190dfa54a2a83c79d272f21dc0da886520ca001c968c08501020832910c28b223121960248377023e00c40b18865204a04c40978f790072444c08680b5251e1e74b354865a226047c432810d2d35474e01e8467251d21960d28f78832b12fc22940d5832a02fa066c4750115030e04a965e816b11742378461223244446c38d8908ce11b48879115297a547435e4007a22603548e98175018644547bc80070a02443c05a804d008e444477b8473022659da05ac0291ef20354094902523a6030c88a80070a02443c88b96bd272e02d488c8471019a00e41bb80310ed24b2c4328083022e5a9473784972d3d21967bc811f00520354094902523a6030c88a80070a02443c88b96bd019a02d488c847106ee4e5c01c928f0f2204fc1a68769259600bcb5c8e6f012202f4156823f21660d3c43290fe8ba3073cb2f4007a3a64e5c06a8129204a02d488c80c3222a11c40668f7900720ddc08f8029005e361c6c480070ba206a40418e6f222e56a4b2c96b9092e3bdc8878047251e1da43c888072a46050a003c0d523a605d49cb80b52232030c88a8471019a3de41bb811f0052009400e9613028201340238007001a1e448888ef70ef6202c089808b08e6443cb5096b5082d474e9cb80d5025240940619115019a3de4832911323a6541c88751d3825240940d2811f244200e41bb92d108e6444426091d2a5a3445c0949025034a00c4b5282e7092e39bc04880bf2596))) (q (ReplayFast.packedGroup 6 0x5dbebb793eeaee7131c7845771879a08041fb576f8b365bfabb6c0bb0c720ae2bb5c08500fe0ce2bb4cf931d1206ac84157679cde41940d58f78aecb18e442f5763850e0ce2bb0c7510ea62fe2772cfcf03ae3b92bafcedd03ae3f1abaec40109295d6e2b39146aeb307040e28ec2aeaf5d5c7e281d71db55d5e0e081c51d815d568378583227d5d4e14f834307660eba7c1cf83228e06ac2c19070a7870ecc9e15751a40e02049f6574f8102522aba6c6dd23a15d2e7be9029035239ca257c4a7095e18b2ab2c6cf082a5594ba4c4e92e895d1e0c382011e854d76430882126b95d16242855cae87530c06e5741acce032ab9fd62101360b92ab2d5650b595cf6245927cae770ec40fb86190c56592c25b573989fa159ab9bc4010c595cd608c80d0ae67184c30f84b2ae631004219572f8c924a5239ac735075d474632285b923a216eab96c23700695c26ace97090859494e0169252ae571004216572987b25bca2dfc5bb0b7e11cc1ff864508595c9e0419725810e0832b91c37517355c8637485490e055c7e81a9077034a3e22b8ecf89206a06a473f444f80aa113c01a5393a7261c028abc17902ad441608d820ca0d344141f583ed20d13fa67f4852b22ad5c6e8b08f890a02453a882d10507de41d2b8cc37516ed5c5e274855cae2b0b8cb479422ae27014402781f8ae2317c414085baa53f0c4c94f831aae1f1ddc2a2570d86925b441d8570b95060f3459c5709ab3a022423d823f0b755c1e25e84b9008649525bac37516e95c161c2836cae0709f41b651d1846e4742acec5c12b3a08fab80c32f24855bfe31f865f09164c8c267964b2b8212da93ec66d24f95bf615283d907615bee245863f2646592c25c4611890a184442f92a710962242b7cc09b019d5bde1a191db04820a0c1b556f58c821a0a9dfc29d277d2e965d283cb17b55bce1529228ade3039426a557faafe0daab77c38f0d2a182492456ed863a1a12b75c62f0d9216aab74c6e50d821ffc3fe94a38ebe46cca51871ca50f0c849439296adc7198419796e2adcf010403d8079070a0d9ab72c233043d5b8eb6e82210b565b862f1963eadbf07f42c456dd8c825b6614f82deadaf5b44a9547f5852a194c38887f4abb7089caaa95db2ae55ade44a86092d6d5b5614d86410c595b46015802f0339399605d8e64a543192c14f92a0acaf1f6c45053a9a75249229f5c33d27d5555619e9554a9570994a5554138e2e504a1c0c70d0701446623491189163070c458563984de58e2915c169245558ae026962aaa971b44aa554a982e252a29a4c71726914d3602a934caa3711b4b2b53d58d964f523e2c1c90f89174608185d0a96b058ca8d46058c0a52d2b4dc1672d355a0e2319682aa5305aca9442bd82d60af2061c1030185597e081965eacc7040cb31552782c6549aa89c1692a25531607e94c4aa2f0a2ca8b550588c65412a99c1672a65551e1379546ad9b11f4a8653858dce4e12b54c1792d515a9614296a4acf711dcb3d565b850a596a3bfc3b50efd534e14294d284a3123c128568982225a22b32c47b2cc95b2e13f96ccacdf11e4b37547b84ca51eab05c1a72c15173e23b85ceaadf18ecab7546f876e51ba06ec0fd01b951e61409478a93b040ca4e5499821e52622e4c6eb0b9121de0b0887690eb1bac43a42fb84f60beab48c1112d211f263a987c8ac970264b254059808e0162ae0c4732b8157de08895f6ab6711e4ad947e18de21f829efc6dd27bd4e8623993a0a4630854918522f88e648ba90fc041243d5b2633680ef06350e062ca838124bd53561a394d4ad8f06ac7c056bf8fee1d8c2ae55738d8e55cab19d4f3094e0b82aabc16d2c6521e61e3955710f15af695388a10e3d5ade8ef838a884f17dc21356b584020fd2a13c3b9284d4f261e5818927920e3ab57c7f907215ab62fe86032965068614381a0ad570a0411f56a98a6a0562b53c46d021e1d72b52c47b2da15a6e294812502995a4604c94bb0cda03c249ac5232d0624d42a556838a46130421d567f8092059c3b65411847e504412053518112020c33083388147045407a80a326a159ee2eb8454acd7131c0eb80deacd3197c340965d8c2e134ab2dc5b70485595e26384daac8305cc3b6563f8c821a02b1ac11905cd576608a938eabab03f404784c72cc6570e8e084daab6f188431584d6aa530d3c0a25523860e18b2a8ec1b92c4d541e309862105bd029e05480a70c59540e36d8c68a9bb02a424a54d7a4b20972a6ac345006953460198240a97b0854a6853ef8cbe122c31f862ca7bb0cf443c95db06a54f3e31a848509414466adb8416a2231c5c9e750d586ea4c5c9c69384a1670d141a392609fbb18fc24593231def0be46c4c1151125361e6c38ac1155a15a45644d879b0e31642b88c7a9b0f15dc2b68c5e916303fc3c283cf01bd1f2631e92388f8b597409293ee86331e043cb80db001e0522188c3190c420c423bfd2290db21cd630c8734849b093425945b5846a087a26ed3dd097112d625a84b90c8a57021bec59f0b3610c21bbc11326d90d6e08b82e7813647da128c0c5049f0a84055424d8c9a47dc25e422b8cb61a020cac46707fa1304b4540b582c2535200bc42d2d4610042674007800e022404280170a4254a400b85212a3a08ac7ee8f79007204a4812800701120ddc01880b5049a) (q (ReplayFast.packedGroup 6 0x20a49658489179e3f4c2b884c7250e0354780964b2c45122689d810d09d218fc24b848b2646592c25b8e77081a1424b6281ab0aba122405f51d18ea25c641bf97610d9613a438f889b106622843b28895108a215c3f487170c7e0a7c8e8920f1fa651d41fa942f13e2187c31181a5034e4874a968e1ea8eb0f144f883b106765fb2a17c4bf07ea27c40d28509081a12dcafb8eb1098e3e12907c29f0ea25c641bf97610d961c7c45087650e2e18fc27e89f1285e2f3c32f848b27de483c2679323247e51d42cf85a10d5636746d4805501d657042bf84b723ba0324b60963ea85f5c2cb5a8a82a3a31d44b8c837f2ec21b2c38f8895108a1c5c274863f030615747e991d10902065c0cc9475179e197c9f784cf00aa493a8e8c75107d25c2c8a191471b3e160c9f7907126fe3c0c26381c515593e0e06280c701e1109ebb086cb0ea2506c38f83430e2e109cba98f830cc20a94b7e91d113e2502e0c38a82a3a3225442284e90c7e13f42ae8fd3090247427c1d7532ec21d4427487191f064a1cbf589f115e218dcbf4832116714a1ebb086cb0e3e22843b2889d0fb21d441e289f116722bc431b9286a43b18fc1fa83f303fa0c742c486810a8e178c3844f83aea65d84365871f112a211444d883306861c5c27487510e3213f42ae8fd309023e0c1e2970b179e5fac32f96fb2dfe133c31285830dba07d4b9d8537081a502c5f24f838c7e5d84365871f112a2114274855d090251d47e99753113620cc1a1834d0e2e1d4427e921d179e160c32f96ff099e4c8c2cd86dd00aa592c18284b705520aac2068423006a1414284816d1f060394813921b0bde1a04b888338a04f01549a3853702653e0e991865f092e1d441f48fdd01e2410c8078e47204e03eca4184d907e23e0cb384427aec21b2c274871f112a211438b863f0ea213f40c1855d1fa61204a1784270cc20a948e8c62d0b365bfc5e744278ea213f4bdd84270332065c31f94750e2e1d4490e85832e26493c5e796ff26464fbc36e964b073e47448ed84b70bde5a9290ed6fb179d109e1a187170c7e2f3c32f96ff099e4c8c2cd8fdd084e0c1405080f10d020e7ca4185ef243950be365871f112a211427481830aba12043008fd311421d9444e886106861c5c27e93c307660f14bdd866107b20cbcb6a96332dc61a8c517942f15995eee1f481ef26462f3abc6c29106425db2bc4d667019d5d6e44a88452e9213a444d8833113a2084bc4541baec21d4438c84fd2836159cb8c837f2f19506e3a88bc12ec21d4427e87190ace506c5f687512eb62ec2bc4d789288d5d6ebb086cb0e3e22544229749030613a431a889d0fb220841e287510e320d0c9e197eb07560a3c30c82ab054a033c57889f12fd202ec19091c907d6511c73f8221081a10541b085c116c1506ebb087510d961c6427e941b06fe5c642b3975b227e1c7c1df8399114240d43b283f513e20694bdd5621ad4616e2a0dd7610ea22ec45e083430d961c7c4508765112a211444e87d910c213f438c85670c6a506cb108bed13e22bc4ba4818715065bf459c928785224a1ab10c1832df25d245168b1701763a241cc8e94a83713f4320829f2ea60eccb9f962103060884ba4941aaff30a7c1e157f3afe627c45f68bc12fa6121c1e38bcf2e7a2ce2bfbc9f117da5fd627481890ab95fce2428becafe306340c28a2cafdf2fb48f48a82afdb514c5bb57eb87620eb41a183c2afd35d84365871d113620cc44e87d9051e1864315976d05722f0405681a90a12103425b57e7af66441abf2c5a70831397e0d48e5eafc704f44a0541ba8363202bf0c46f09b55f7e15283d9075950bea1796b4afbb0d0cb7e57db83063f4a391c6350cb21c8abecc65910bd5f5e11082b6afab06247e957d3a3be211427481892f3d47a68ef884523d15f4602980550bc15f3e31582e08f9f092c3e7879caf9b088410f57b3af664482be5c201030e06b2be4c21504b55f1e32385bc81ab024408281a701a95f161f583f1211d5f0e091813eab57048c0b495aaaf8300e401e8508af7f20ac404841890a315f44288826af0f1654bc357bd87da06b2bddd71906fe3e22bdcc18d2e921fe4a2457b7854e0a8c01a5361a6c216b2bdac1892f615ece1f6906aaf630f1c14a838e884f1b7421357af8dce171abd6c2932eda02ec40083ef035d5eae32d963eaac7558ca2357a9878e0a54bd3c1892f2e5e963fc838eaf47154c0c057a1908a5d228fdc6c523f5211e42387f12f3f1574307838eae431b14b90579d89ce502abcdc33d28a55e6604d81a2af2f0624ba4579583c60832bc9c66d099d47ee37491faaf231a541a9578f8262068aa21c7d9057106c6ba4944303615abeb579748af1b2ddc4f8813d1f11588611e9785005a5882bc5c18915915e260d48508af0f1bbc43d4eed8bc63bb2b5fc3452d7d198e33186f10bb955d63629574ae6f11e421656e58eda54927e9c4e9090e1572774cee903ae3f4ab5fc29d2dc90b9630b862b05c958ce14d96bf0c9a0a6c2cd93df047a58cab5fc59b0c8e4f7cb9b9784aa47122ca9184d285bb010401f82dc945706140c68a2aa37313a40c684852d7e46e2bc1d5092f0616eabc2d3df1dda5e0e23d842caf03122c25c54198dba5062bbfc2572eed5df68ae849d1cfd5dee30b8680aef3071483857778dea4bbabbad48f240d) (ReplayFast.packedGroup 6 0x140489358b586960ec2c59c3ef22914f860b6812327c162c629884d4b15f18fc34058ada58e1054ab158aba18e1c9c861488f8fda223cb9058a9819e5be415583aeb14f19ccb33493588c624d2954c63f2dfa1ae4954927eb14b197c94453d7854a4f5a2dcc0bb0c761b742f785b90b76103411091e2ac175bac96f9316a5af4b5cb0558558cc20a6c197985505c5000eaf280030edd628e3a99426b14318fc341589f8242584ac4ec48510bd626ea5483f4a9b70994a6d527f8e2e49fab86c2a92e19546e081951aacd7040cb3545d1812a1742a51c63b2945512e367944a8b9b1bac2e658998de61d1ac4bc63f2edd4b1e36792c6a85718cca1552a1876e4a82a8bc04f2a2d6256902808b009e1352a90c04b2a41494638b925090b318cc2f2942b10b24e12b19c661065e58cac49cafd284e2dfa9eec69f1e5521ee09e93dc8c1b12e425e94f5091a5b0c94443919092213c43d92a70c1a0e42905c74324161d1ac48c6d926e1623e27484e718f556ae32195aab11b02ec582588b8bde16f28f0c0ef23c1530609094c0b1130a541c552a3a5461c7ac43cb17284e2e6ac42c32f2c7d620e14e8258b1030ffc217587f81ca0472bddc6552ec9528e32d97ba910f221ca518884a82b197ca0a55e582ce5792c3ec6df0a3161ee10a965ab0f31c4432b829510bd61de42b87f2a8431c4ca10587587c607dab10c65b2c415b3614596ccb0e7103428e54278c96509ac31c66d30c561c62bc8c78b0df0a6c330832f062561b621b8874b0d714fc37a922eb0d3198418a586789e2153429e853f0d3e1bd4c32d22f0a354f869f08142a9b7083ca6d822cb0b713c4c2d586381de0c52c30c32f30bf18f43a99234b0bb1d4c33f585b8a9a55eaa18c4850c7250c2c2cc1892e89615e14d8314a7734ee43fb5855ad1e0c52c29c6f50cce1772167c2bf059e18b22efc65b0bbd61462f986f50cb611242ed584f8a8e163a52dca532b3e296a211c64524aa00d421184b2a5f31c7c0c292f8b09b0a7c19c584b830e5d22ab5c63b0dba55aa8a6c54922996126b5693a8a84319b4a1055718cce55c2c23c65b0dea17bc2ed523da47a4c5ac22c717075e1ae49f7415d82560572c21c6410cfd1fbe3f7838ab083112c20556218c7617bcb105457a8ae226ab10d6210bbd57260bb8158872757241c9583f876a48a430c9432aecb120cbb2537d8d8a4df2c1ec27f04bd60ee05381a2b073026cad4583787ae4922b76c8610fb24b1cbb685e32dd94b0637492c0a9670f4c32b829529654b0636284e70a921dc496057d981de19b493e862b062d1dce38685950ca21dca3f1cd8909a11f5e24397d88c1713a409e86c5067a06243f1855d0c1e182c3eb8390b06b03bc0fc58338c820b82c18d5f703ed55de8d991df2aed17262f285c8a75b50b49d6957ab05f190417145cd8ca2173298cc2930c6e4c629edd3db2e2d60b697c871e8fc70cf43628849109e1d8c41987e9254e141c1a983910df618343f153ff867a4ffca0647f58b2a1fd2c15d7350d0560a6b2287d52ed9609e8ea80daaab318f4aac58218c720f2cc10582586ea1b9443f5821852660828a2d069228955aead5956ab04706947c858218caa120ca5b559f88a21bd4332959eb03f0f3cc08581d81de0c42bdcc3c92f71606eab0867caeb71054bad5819850e4fb2c0bcfb5235a14048d05715853619041979714b02b45243939146b027197c340469d8e1a1a72c08c6572491603e3938f7caaeb0f2c372870d06ea0cf430295750fe71fccc07469d8c0a1a7443d92a7301f22a4abb46058c1a1812c06c1f903ea028407a580b9e2a071484358098dca601e32b83cf28d2492293fc66124fd60168c091750a023e5ac01c6372751600604780fd01815b5633096d4afff09ec19c57fd9fba4d6abc8c53f0a7a1acc35b84f909ee0154bc857fb8a923e1abfcc13d1f695fde8568fb503563aa2bf9c37527b95fbe78a81d71ff15fb6bfc83b0911b139c2a4888cafd30e7c31657bb8bde1a02bdbc3c9071d5e46bdb862caf1f18fcbc057839e323fec0de908eaedf122c25b573b831a5d22446c6c506ea04f42838839106e1fb4446973aaec31a6c2835373a6e6052abaac0a72f1d5ceebc88702ae5b212c42787d90f624a9cbd6570b87b64e02a10c64b13aa5082b71c479086959c63799474ac471b5432185c0a3730a4c1e491b8ab57010c02085c0aad75cb4bc154758cd60f7c3a554438dfa4212a17d7ad15e150960d295aa9f3b0f1c52e4e939d2642340d58f9ca837085417052878c6e4de4190829128862272186d7610d960c3438f88950ea22114bf797f32fed487696384152ad5483e2ca9424a3a320cc365870b0b264b1c20a887b0df21412186c751061a2fb2213c66107d10c363a88bb12836109c1864f8387e240b2244c48b0cbe18fc26793232b823e0c25b430daec21b2c3a8871f112a211438b84970e3213f41bf971909121984152830d07865dbc89f97551b3a15fca968bcf227a39dc7e9857102e20352186c2a50cc25d8436587510e3e22544228717065e4c0499e91d11fa615c40c18a8307b25bf495683130d724aa418651d18ea25c641bf871713e22f3caa097011b522a0c2c182011a7d12263a8971906fe5d84365871f112a211444d8833092e1c648e883c3227e5d5489d857f021a44f4236817109c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5c44e8895108a46cc8ef83931136215c37286bf169e0d842c9862f10ce13a498b889d112a21148d991df072615bc1e597d313952d3e5618b3507961c6a4e6c9cd161a2d3c2b78bc48727195c1c94b6387964ea25a7c9cd16932f74586c56b0aea2f1a4e6c82d10ce0d844e680ef26462c342a4856b17722cfe20a872527464f52586c9cd097e20b41b0862f10ce1afcc638bdd0e4a5d6c4f349cd939a20b41b0862f06ca1afc98d856b16612736416836510ce0d841e589cd11462d4a4e6d90b262e181c32b8895108a5c5c0c489cc905b1b645b1856b17c62d8c2b786d906ca2f344168bbf2e7a1b9435186a127de4edc1479331279227ba416c56f0db22f3443384e906c260dc4168bf49563159c2c6436595620d945b14ab186ca2ac436c856f0ad62c3459f8c03169e2d22601c56b0ade1b64601973d1799300e6158c39188a2d56077845109a92cfe1b2856f0db22f3459f8867161a0d9427483610db260dc5fa4b3f86ca15ac36c8be2961b2ac41b28b3f10ce15ac1b086d90bca300c5aa92af2e525cf41d98c39161a288c3188c0b817662b2601c56f10ce13a436c8bcd105a1b645df973d166d20b61b085e510ce1afc352869f10592cfe433856b0ade13a41b086d90d7e1a9434f8b3f18163064b9e8c03306e2eb42f2882da6fa4d9442d8547105a61b429d58378d7e1a94a16957b0bc6151c9b24e9996a615d45a643659562219c1b086a70d460d942b79317112a211474c98372dfa060cb8b98e709022c4493e8bb2b18f2f14b9e8bb6b06f0d8498b889b10ae15ac2b786e5306e2cbc5618b2ab06f0d84c1b85e5166960de1b08867262e2254422889d10c215bc36e86df0d464b1c5948b2b2dfe197cc754e99964e0d8498b889d10c215bcc1b85e51d322eb2c1bc86706c24b1c5d0991117453a662b5856f0bc6631a1b2c3651751255696f872486cb0d8455888670dba1b6436f86a70d3e0d945dc84150e4a2274430937d258e178c5988be90cc25ca4b7e85db07665704b7c8ae913d2159c74c4365b06e22744358ab106ca5ca4598436596620d941b086a70d461a84b7e82a5032e254c4aa86610c7e18b492a821f0492095c2e48be8b06f4c5c1b04ab18dca0d84c1b8ab116c615ac2b786e5303e22a442b88ab10ce0d8436e86d90dbe1a8c5f18bcd1586197c5fa98ed320160de36c8baf06c20f3c32b990aa757195cc1b4c6d98da21a2433c86706c2640c37286df262e22548d9981f16592ad61e78b2c956348f4c0f48679562640c433990d06c218bc37286df0d7e2ad4c848aa2956b2ac436f857b17852ac6433990d0dca0d8436f86bf0d4a1a7c558939f156a1794434925f18db10dc454853b10ae4eaa55acc6d0ae62ad29cfc66d0d4a1a7cabd8451285a15442a985e1273e09fcb3b80e709a92ac6c898ab10ad62abac89c5730af2319ac83c2012361219ec8183610dbe1afcc8380ef0c5e135421b991317ae17944338874b22711445e8856b17a5641e36f9906b2231b7436f86a30d425504b7f590f891649fac86c6df07a229dac85c6e5247a4922c84c6552751641e5e9856f178564162f6826f2dd5640e36c86df17b161e631f86dd0dbe1a8c350848b246a4fbc32f96ff099e0b0cc3c590190c24df45df4b638db22faa5a7cb4f16aa4edc5b158ff87a226a2c7ec3d114f563ee22584ceb1f3445c78982ed21d563de0cf94c9053e0b8ac7ac5670b0d638e30798e2b1e70464a6458f1a4be2eb274cc0bb1d3163be376981eb1db496cb7f58eb8c825d4c90898e983061204b8b448989125bfa941c751250561e6ae09896afb717ec342450989d2105428454ab8fa21f1ca55570f8d4a1a7c2a25563882a558ca25539f8d4a1a7cb87853a8ab706149d48695273d0e4e1e9987924921a542ad8392ab1f5f6cba953ada58e4b7c38e4bd58e16164c3eb889d262d0d8636f86dd06c22f525ddc46f25c52b0e35f86a527590d86ac786dd06c22b0c5e44361ab1e1b741b08bdf0ad62f9a1b0d58f0dca63a41b086dd0d7e1a949db957b285a2eec2a385e32b0a1c92c73d749246e1c9233bc6770c590d861b0958f0dca63a435f98069147195c14a83d3114650a2ac7c6dd31ce2fca1b0c6dd06c22cca588c63f24fd0d861b086dd17e619ac34f8bf3061a1d0a1b0c361078a2c4261ed46924bd0d861b08b1097df229c3af9428962363a436e86bf2b1e229c92f8bee86c31b741b08ac38ade2f9a1b0c3610dba2f221b0c3d131d663b436e83612e7a2b0a1b0d8eb0dba63b41b083cb18390d86c7486dd0db21b7c35f86a7054a4f0c9c083b106c25be40c1871f113e1ebc5888c3d144e159c8d880bb07da39fac76d8e90dba1afc35398ed054a0ec40c1871f112a2114ba48bbb0d461a849f758ed8dba0f2c5d558eb8dba2cca8e5d81f23965ec2c74c6d90dba2fc2c73c69f0e6e0c3494158e587ba1d1ac71c2b10945638633484ceb1bf11d422b58dd86ea0fcac6dc19f20a963661ba86c70e01635e31e872c8b771b6c2dd58d5914e634e3af944eb1a30c7417a58cfa366607ac66c53d03ca1352c65c44509a963263a79370b18f2e8ca168ba6b18b135426984912d8153fe1e889fca57f099495f47cd8f361f34a7f58c3811e0362c60c2d12c6962fe025928eb17b04546c4865f01ed62ee24b96a2b17311e4021804f022a0682c5bd12f1efe) (q (ReplayFast.packedGroup 6 0x563e23d8016ab07633c4425457a8ae1c72aa4c69f0d4a50628d2cf2909924692a62c65f00aa013c24584d0a9633a8c82681a91f5949a693e9268a93f11d4267546d80825a1a229c475299e14cc0188452a54b0a4495254538c6e0f3ca369810a833014402a8544a81b0dd4b5a5377a6ee036a9f5c4332b825e04b2584d4a7b3032c06886412ccd4f5626394c4a78f0fbc8b740cd80aa03329dcc0bb277220029ddc1ed29d14eb68b98f930a0245fa9d5c3cb2aa94e8e09e97caa73f195c63c43818ca20a4c31c8380a69f211c45353298da6514a977d6ef071949c63af9400a4af06ac741523d912a2114ba247f38fd21fca911c68f0e39139e27386ed0d3947f624980eb09ad47460c493d89caf164c3179257262d17fe34b868b0d221a642ff4c858b3a166c2fd47258e4a4b7ca254c83879631e672b8c790d1e52c263cd2490d12395a636c3c927d5318e31893c6988f0a141204c4586920aa41d84c3dacce032261cc657252e0d043fe86892a9130ae9dd91cc983312345884b3f83160dbc1b5828327d92c667fc81bd1e292b0e1598c90934f1b4c09e8354934b18d4a06495b827a3d5a433c3b30686506242fc09b00691f2e34d86930d1a1b7e1e596ad30925adc38e46dd83ea02840fc46d9831601041b645cb831601ec02080792e09112613c970286cb0a7c1d991fc86c3012c95f4341a6f249c494b418b83160ac634f92828317062c224421388ee11520c5cac30e161b644ad82b106ca0d841a686bf0d4a1a7c98b889d11362254430886b10ae211496396eb23f62a844338c411876311c27486e7270a483c37f99050426151c29d84370b8e172c3038653049615743e5818d03160d0236cc2b106ca0d8436c86bf0dba321c31786df06ca2c6431586210c7e10341868b3f0d051b7658c862b0c7e0ac41b283610d7e217c36e89a50fc6103425b830d134d26961b286d9185631923f1c62f0dbf527c98b46dd90be2c64315862112b60d9460c830d0c7e1b7436f86a30d42269434195c10fc5306636c86a30d420a94aa083c090bf217c60c8b190c42256c1b286a30d420c34bfe485f8db24ce458c895b06ca217c1b04c2b8db20d944ad857115a1217e243828f0b2615c4568862f262e227442f84c5061a45f260cc365179d2f56373958296330d945f6836512b61a8c35093ef179e15c454149a78c4218fc04e80c90d05269635186a127de625c9ad809d0191266616195a292b70d9436c8bf906ca0c344d2836506c218bc4ad899930f21c2c2c986bf0d4e1c7c44a8845113a2f3cbea84871fa62ec40c197532dfa2bc49118b38934b0d945f6499986ca27c24aac955258d256e1b0862f05620d9435f93ad1781176e3aa80b70eb911261b286df17b50ac61b08ac30bb6112435f86df06ca2694433834d17b618bc38585ed0bd6178c2c984e9082a1c944e698e7113a226cbad8861104220cca2591d1279e511c28485052f82049c084809102da256c09f89990f2250b43bd8981017a13141589764934b17b42f285eb069a311c4d389a518e6256e20a84e90c5e1c94c73889d11365d6c4308821106647449e794470a121414093810902da4d3a2edc3610bca0d9464285db0892256c43345db86ca1b7c637444986c217942f183650dbe11246378c850cb63062224c63f06c217942f183650dba1b7c34f8b1918e6196c2ed95c10d021124627848b167d112631f85e306c217941b286df163231cc32d868115864c5c44e856918d611242b88ab896cb18ac2594b1986c22b0c2f283651856197c32d866118c62d94317931717aa22541488295108a2c64ac78bac9857178c1b28c19861a4a2259fd599167d300e89385a721752cfe35186a10c5a12dcb3382c323ed11261b286df131a1a7c2f192ef04f6196cbe885db06c22b0c317870b0b2650b42248c4f090e2d3c0458333066e2cfa5a7c6a50d3e154c0a8853e967f2c249118b5095fb045417e97fe95870d9436c8bf886ef07841bb495b86c210541b286d9061a125c36e86df0d4a159c8d09731086610d4994858690cf0d945e086df176a4ecc1b2830c83ff07fc05b81ae905b05d429f44898bca21d21c9c10909c10d964ad857b0ae62f1c1c986e515fa2cfcc0f88a70ebe22a442b895b0af215cc1b288670dba1b6436f8ac318f21c942448c3687272bf459f895b0ae60d84416839295fb256c2b986d915fa2faa59fc95b0ae62cc257ec95b0ae615ec5e3836512b615cc2bc88670d7e1b9459f8b4f07a22bf43288be9273e2f7257ed249114e1d7c392980315f92d3e4ad857b0ae664445e34b3f90ce256c2bd857306c21afc35186a1178e19b4aa0832f0c821a042f1862f275a2ee24adc36512b629ea4e6c549167d256e1b283610db2256c32b8a81079e642a4adc8670ad615bc1b283610db22a0453a8a79149e4c5c9cf889d14fe2184c88937d14e520b6372923d27550e4e1b286e506c21b6435f86a50d3e2b1c641857907ae4eac2f28c6d18f10d961c989cd105a0d8431783650dca1afc1e5871b262e4ea45f4889b0caa215c5618bc687272734416836106ca219c2b79317112a0e4c1e597d313c50e4e372886706c24c5c44d885707261afc2b78ac32e7a0f2c2749317113620ccbe088a10eca227441088610c5e30f44ad8bbd082a4eb49e7921d0a0a17b4c4d439386c2164c317886709d2) (ReplayFast.packedGroup 6 0x35dc97e8d6b1ac6083c13292b706725d3c01c81e103ca03a46938d0702460584a90574f82f6441295bcd771ac60994107817b050e0ab495b8228a5fb3774087810302124bf46c557319c0a36d26b5c45d1ad5578ead395e31a0e1e64c6f95ed824205840a64d6b8b3616746b555e3abc664fc6c555e39aee012c01c861b0c4a16742cf831d04ce57b418a974f2e62020c073811308aa351c6ee8ddb02d2578ab98c1773282373c312861b063a57b418a81f102aa00a4079815b2e9e35dc133804b00725cc46ef816d0ed211b46ee57318c36188cb98574f821e3772af6d9411b9e57b407d81070216040464d8d47198602640f380f0abdb35dc133974f3282373c6bb804b0072166c2ce95ed0ed21174c95966d1bc557b60bb81692bda351a6b5d66d1ad565061e2861b0c2a64fcc9e8680b27f05dcafd593d9b9e1aac30d8de51aee188c35b86250b361674b36867b1bba11dc23e8d8b0626376c267853b1bbe0bac29184c11695637e290859d0b3e149c2958ddf31be376ac9dc1b503ae330c08a83012caa349c0db92071a8d64e6025826b0ed1580ebad8de31bca1bf42c28ddea707012c6b19603041e4e0ac97c5e51bc564ae22e992f08ca61e6c818ddaa95f1ae435197e306d652babadc67b1bc94e3616b964aa5fb36d46618c9b1c0b02640644dd982d204fa6d8d7e31b6936561f88d4699c736c46ce4cdb837a32c2561d93912cf06dc0dc8cae92c32584561896716724e341978af1323a336c2cd8bf3271a1ae435192fc99b7647435c86a33275302e43e83c092c32b0c605867b0d462b0c4ea8af112c20f1430d86252be6259c59c831b13e2592c65480bb26e22f02605cc0b32563812605c59d17ee166c2f28bf2958716745fb859b17e625849c68ac30bca36ac1f58d94958725841e2861b0c4a57741898b3912cf258c4b38961078a189435c9501079a0ec4c948a8292c32b0c4b089658c36185434149619586372c4b08bf90c2a2b0c351872d12ca178c2cd8bf313aa2bc431993710ac22fb45e08bdb181627c24b2cac30b3a2fdc2cd975b17e52586561859d17ee166c5f9975b1586178c2cd8bf30d9218bcbf195f3063a25844b2938d1bb236b46b68d81262e37dc137820f113a228443087650b520fdc233816f021a1dac3e8824b05d20f8c1cc89f11a6a069c9438ca905a22bc2561d8790cf627c42cd8bf315862fe4c3c85e3327a4c5c44e88612dd608844508765271a1ae435191c316ee0efc67183991a32336cb8c83f499b7069466d8cdc958761e44ea867b0b3616846238af1327a1c9c5f9938d1b5235a46c8822706422ddc59c83b5158564f6c3c859b17e64e3435c85a10d4664f45fc89d515e2311c97ec36925f964f62f1859b17e6582c110867b327961e62ce8bf70b362fcc2f2987932562fe2c3cc59b17e64c5c44e88612dd627c46ff938d1b5609bc4b08965061a61e42c18dfb1aa637d4a4a8173040a2fb4a5485690edd64f62cd8bf3271a189435c86150d460b7c1b48af125fb4bf45bb593b86da0f0aaf9c59d0b4209ec12e52b5abe6014c30d862507b24ad4af9c6b92be564e667d81c919695fc61cc83beaf175fc4bc589b88fdf0a4c3f74ac3863a186c312859b0b42311caee8313062a0f94b2581e91585645e0f88132abbb16742d0827f04b94e369c695dd29220df2aeec37f28fe4e3435b859b0b3e5774c8b8385010e10bc2af987cb26f166c30a859f0d4648e49b88432b26364c46a45935897e48baa4ad49508e211bc6f85495a92a37eac99cdf50b8a35eac98cd3b0b8a354ac96d92d1c0964be23584711bbd569e2ce85a12b4d4e36c97938d0d6e1a8cc99830d0a3664c2c99d92f271a1adc351851b2b7a64c62cd859d319e31c2c97d47f2bbb05fc30d86152bb964b66c085c51bdd4e36a3f861b0c2a4e340bf95ddabf61a029c6d5dd271957cec9496fcabbb186c30a947f050e1a029c6d47f2bba37ec7028de306e61adc3518cf30a3614049c68c74abbb51fc70286b90b36168435189d504825774af9592babba371ac94c1970332493ac93c4b70acd64969ad9688b24711f4c8f5311a62264860d581a719a5647e1448c84b23b166c2d0933ab2370dd443c59198ebe4c5ac8bc61b0b36167c0448287315e10bac8ac59b0b3a0a2cc8a558bab1610ba9c6c59b0b3a0c349c6591588f617ea9c6cc7118e64e3498b55bdab7a33d29c6d38d2709644e6488d3d056634e286ac6e721a964463ef92a495870fc45618d38b21b33dc65881bd1a294c469888cd4b21709ec436590980f601dc19c4d9f8cf6372a6acc26f04e635626b0c40d0a35338e6b08d9f069e338ac82c61b0c2a1a02c81c59d0b3e14cc22b590182ea0832c76c6b70b36167c351929b1b2e05fc28d851931d7157c21758cf8bca31cac63d305262d626e1a78d66b0f315fc6ff586d9bce376c24e8c9cb09305b43b758378d561adc35c86b10d46079c0f1934a842716742cf8212afff11e41be57edac0e350abf1c59b0b420b2c99dc28104811fae19e86d10526089c99d87eb06a15d9631186b70b3618542cf86a308f212e428c8432a5af351c64d8d27020a05a496b561982525862badc5e51c095cc629984cea1970d3c8655705afc62372b81ca2f0bca28cab77c18b169e0e1ab5bc11b2ec55ab63609806a30f14048c35687afda0eaab2ec6132cb9))) (q (ReplayFast.packedGroup 6 0x26bc0f3874a9b4310dc35586b71b4237e26edc6ab0c361adcad985830a761d0c5058a090ad625826d0c53b0a462822693cdf90a52343a629c6b70b36167c3518433085e11e428c45e78012179c6298d271b42353a6e9c62f0d921c6a6e7c0d31b69368630d859b0b3e56cc2568ce5085e020c6a180d105a258fa693d3111921314e2f38c530012034c6a48db51b42374c311861b09a2373c00495b31bb606a46508d27193d376e00495b319d633b4693c4c31a4d374e6da95b30d561adc29d4dcf993a06a46744db58c36188c2ce8d949b4300246a48d2b01a634a42618d290c46002430d84d12b6634b435586b70a76349e2918d269a935d9430a86230b36167c6a44d63810e05f46b1837c98a7034c004861b0c4616746298d9589a648ba629c5e718a5358e35b86a30a31314e00486230c36034c2688d470b36167c6298d6308f210bc24b8d2f03a237ac6f98d8b8206030c3c4882f2ce9358e35186b70b36167c28c8433092e37e469781d11bd637cca8d91c10185314e35586b70012045cad984ad0a7603444ea85831bde37f42918c529a8f167425f922f1985179e06980090c36188c2ce85e709a648bc66186ab1a8e217c35b859d0012186c31180d309a648bc2a28d070086358c6bbcdeb0a56343a6b1c61b0c46034c26986ab12fe33bc6f98d0f03ae21dc552879d03c664a43c3874b1ba6301cb3583d312c1351e00486230b3618542cf8d472eca352625c842e9a8f034c004861b0c461674269922f19860024ad9859d245e1adc355853b18aa315c69347e38d921f8a693c0090b0664dc6294c5798ae148c2938d0898af37a42958d0c98ab05d4b4b4c538c36166c30a8c5318ae18bc364871d113a218494885a88bcf011c06980090d56186c31186b70b36167466a803909a6352c9178103098e352490a8d4f2b66353429d816d0a46314c62a858f1a861c9c62b862f0d924c5c44e88610b52179c9714d078b36167c04d84ad27ea5ae242fc0510252217a672c6b70b36167c351847b2b165b0a661c4c70992379a64dd4c30179276e23a99028013002467248bb892e138a2a0c6ab0d6e014402a8540856704940a540e9809e503a00ac2e1078500260748da10012362c6f08d948013005400480e91b420acc64d81ab1a8d0ace0748da12c06005400495e1318236d200ac0e91b4209cc1378d8b295e358a004c0e91b4205ac0048d0702420acc64d88bb027e4bf400a48bb81d236842cd85a1069a0d3c6b18db505ae0912159c0091a0e04846ee80e91b4205ac30d86150212005409f834d069e358ca5795c70d01005609080491bba03a46d0816b007216742cf878b0f221e5c947845d08c2376cb6d8456801337740748da102d600e435c859d0d4601446ef88bb0f224b5c0048cc3008e1da43e08d771ac60db41a782bd027e349c08f8015045208b442f8c9b0566362c4ed975b325d217e2d0859f007e217a6bbcddd25ae00e46ef80e91b4205ac0048cc3008e1da496588bb0f22014430d859b0c2a16842cf8041295e35dc1a6813f023e003c09180351a4e026c64d80bd055a311c3404d7781d252bc6c580471b4205ac01c859b0b420dc41228d77055a56c2004cddd25ae22ec3c88ddf00a203a46d0816b0072166c2d08dcf1b1600246b180412c32349c091813f069a0dc4ae382451b6a35dc6f182ad05ae64e464d92cb1bc9002645d87911b9e362c6ee92d71bbe01440748da102d600e41a782bd027e349c00480152c321da401f87c119360acc1144dcf80a203a46d0816b295e358c1a782bd027e349c08f8dcf2c314b5e0748da1021e04346c58d47ac06351a45dd2fd117521b613d82fd10d922ee01c8ddd1bbe03a46d0816b251e012c6bb80e91b42166c96b83711ac60d3c45d52d78d72167435191f506d9377e22e846d08c261e46ef4de58122041c05e4dcf80f207ac0aa4db1860259526b5c17b253503a601c86b70d7216842cf95a71aee012c97e80e91b16099c6f08d4702d20fbc6e78de505d20bb4661804f2a3a35ac01f8111013200d4c8b80f09ad754746f095a71aee03a46c58267009635ac01c8c9b1b624b5aa8ec0e91b16569c6bb803900964bf41338de11a8e05a46ee8d6b07de373c6f282ed19860ba43b6882b03de4dfc25f84e09bcb35ac3b687850c46185419482ad1b6237946da8c9b2c96330ca8e8d272df20e642598727078137866f085831bc952b608b938382f65e5295bc113240d36c62cd85a1055a0acca568d6281d3578cad38d7725fa35ac965803901d2330c95b8c9b011e36c46a3811b27065cc405e82ad1bc26474b5b8d6305d20994ba781b503ce1604c618d071bbe59fc3c2573182f606a4bca8d26a70736c46a395a70c3618546f08583327a19f26d8c0e919864adc64d95a71aee4bf40258d6b007205a46d881ab1ac609943b687b9040e070c6e781b5327606e468393891a4d4ade0748cc3050e569c6bb92fd009635ac01c861b0c4a166c2d086a328f204646b182651b6a0b44c6083391a4e0ba418d8095256e351c0b481b90eda1e1406c52b782f60834a3383d92aba0f026ecc1231bb103a6b9895a71aee578c97e92b71ad603a46a381690f1a4b2c3118615193612dc0d59383055a275405e800f1bc25ce40a053839ac6099408a828706720ba49c152b7a5d60d7c6da40e9822a0a1caf187c12b4e) (q (ReplayFast.packedGroup 6 0x25bc0048ddd1be20434a4a8ca71a5a1ee46838ca08f730df40e594952c2a33b46f8810d0b66179c4b780390ed21e346fd8de929ce1ee40d594b52a26081c686811f036a4e1a1bec5b3001252542f3896f039605c42cd859f06fa125c21984fd0fc622ec4b8876f193a148c6744c9d92de05c427e89710ed21e343b78171193e06ac2918c9c993f13f430d8615028a1a041a698ec9177377400494950b66179c2cf859b06fa125c21984fd0fc622ec2178087010625bc0e581711a0e5a3c0658029011a327c01c8ca70eda1dbc6948cb10f0a1484294965f19ee06d40ab4c9f99d2334c65684c31a7e324e3c4897d905e138245dc96f039605c46798ceb00721dba3f1c1cb1a225a3caff437d801237740e588bb1bba52542d985e70fc625bc0e5817106fa25f44b8806b105e138c675497d801212b46758ce909865a3c656437d9bba0024a4a85b30bce25bc0e581710b36167c01c876900d64b2c3c6882f027e0df4256843309fa1dbc2718cf286fb138c64f413f8b66072c00481ab017e003ca89813f09fa0d346cb837c8fc725bc0e581710012010c2cd859f0fc613f41be843300ea12b4aff89710ed201ac965882f09b6379c64f897b19d634ac0d580bf10ca47bc66385292c32342a4bdc1a72d3d25c601c8037191925bead38d388fc7072c3f18c9319e6136c41781710c36188c267896f0abe25ec4be94a892df25bc4b8806a99e7148c6f34ca7834a37ba649c009039622ee07d8d112bfe0264b5c47e382e2152c41d88110fc604340858d111bce363c220886d32651f8e2a588411ac658ac6f345e78012376c6ee45b380123774a4a81cb0b36167c68a87e30b6622ec6fd8df5194e04342568cf3086610bc01c84fd08e637b4026876f0ed2179c3c6885f2a2234ca45dc0091bba1f8c2d981cb1a2a52542cd859f117613f46b38da71b4a324c66e810d095a00e421784731b4601343b787690a521e3467f951110be34726b3c8bb1bca1f8c2d981cb1a2a52546eb8d669bdf048cb094d679bba13f40e58d67021a34442af968f193d379630d86150f2652bc3404dd7801237743f185b3008e1bf46508de51991359e6ee81cb00121da43c686fd19da3284a888d071a5922ee0048ddd0fc616cc2cd859f086612b465086fd19251f8e312859b0c2a16742d082630fc609d413b827104d6360c6ad8d7104825f8cafa47e384c616742d08dab04d209746bf45b38396041401b8d15292a16742d088bb1bf637d46d58d670b6613f467983ed280e0dd46eb814505f61e44c5f8d7e8b6736ac0e58105006e00242cd859f0866570424b8ded009a1f8c2d94d67839606ac67948bb801237746b38da51b4e072c08280371a2a52546ed8da3009a539c41588bb09fa148c3b748bb8b36167c45d84329acf359c37e8cec9acf072c68a80091bba52546ed86fd1ace37a26edc59b0b3e376a6b3c277039606ac08280370012166c2d0804d29ce1da43bc878d1bde13f4a8981452a52003c1a68d672a7a02f26f7c0370ed21e342cd85a10b3e0df42198089092e02fc8e3800f055a04fc120989a9bc70a2c9494dddadbe072a6c6c10d1be510e650a8a190872281a66ac1b919a935e669781a519dd358e23684db2576152a6a9cda307e236326a6d5cb1b4934fe0dc80c29a7701cc6424d39809a012c6bc4d279a4e37aa68ac17102de369a688c10d2c2d33ee2ce85a10ed2355c67182fb2c0d335626192e48f2700e401d8cd68bcf37ecb0f8dec839700246ee879319aa179c67d8dc11ac6044c35586230d6e166c30a859d0b3e08340f481e503c2161429f94952436315cc828e05097210ccafd84fd2ba637ec6eb8d330396344267dc7930b0637722f3c5e71bba1e4c2c18cca839704940e595e499cb0494af24cd59bba1e4c2c280091bba1e4c2cd859f2d861adc35185830a31283eb5282e08f2737742f38009196a283c33d99150012179c65a8a0f08f6321469f8d3d1a9633540b5859f0b365b0c27e847b085e013c02186230c2a168413f82851a7634e49458ce51a9a56cc25c8099006a047c0a196390f2533960258d3d021e335401c854708da33946f192be941f354c6a5846f19aa283c6488109320a33ec0b5816d1a7e62e46a64cfb9bde34e44368d3b041e012c6a982710076010c2cd859f0ed24b2c3c68cfb1a2a5b146fe94ca99f721b469d8115009e16842cf80a12c3200d467d811f2a4137f627e84970865283e507968e9bdf6414bf18d429bcb12b4b474de38b3616841568c47322537760048ddd1a8d37862cd859f08f663acb614ddf8b42167c0278099006a1adc35c81e503c204ca6eec47b1b41376e23998eb2b81368630d86151b41351e30d86150cf9179e2f38d47001136d630a861b0cfa3686c8f86829b2b37d42618dec93970584a60474bb25a265a2f3c5e70e96272a507c4ad1a9d272e06980090c36188c2ce8d950c46186c06984d10b360024507847b0b3a17ec069861b0c4a0a2413f8d8d1af20c5417689ca941f034c30d86231b6a13446f6859b0b3a283c2f28a0c9aef0584c4f47e388c659023a5c4370bce034c30d862309a21d2c0048d4f086e166c2cf8a0d1aee178c23d92e10fc628426bbc59d141e186c30a99312be61a023a5c623086e186c06984d10bce00246ed84371b425ffc3a5854d14111d2e50586ab0c3635dc2b5856d12c2) (ReplayFast.packedGroup 6 0x1ec03c8385125a01040218227197642fa481c94f077b336465e818b19ae240c15687c900f201ec1c383bd197600fc02191371cee127489d4cd9997a062c3538903055a1f241e182a5003a006c9c0961b075d32f63358cbd12a615ac4a84cbd808613c42a6851a92071f2466b866b19b24c044728043121e242c360856f26be240c2b5890709e21534c2d851b121a062c2f28cbc99b34c044844cd7971e252266ac04926e9334e1a185ca997b227443088fd285624b265ac2272c1532a69808902971f157c989466b971e19ac4b148e58082010c36d85c08cd719ac472804329ee51d434f86ad195232d22e0c63b0b8132e634f851a8e8b3d7c72e81a9202919ae3358cb9036a1d1465e4cc7839a3af265ed6e726020f02335c5610cd532e633581b50e8a251449683c9067a1b1c2b0895d2546061445f466b80f601e41c28cb9036a00740aa8cb50cd61d0c02185170e8a1d3c2c283bf197641bc0e08fe299770dd44964cb98086062c36c86bb0a3932debac975e8e8b1d14a0e8cb5808632c634f86ad0a3932a62bf851a8e8b0f6c0218ca90d4e1d1435d851a8e8b1abc2bf874499530a9400e801b033a0ec2650cf611cbe405a5c7cb8f12c5327e1ba9140993b38847ab81a71e8d314e0b78f86971f2e3c629801d0036068a629c751129e01e403e93690ab200fc4a8854920a23ec475381a9117d2fbe4b5897112d92e464ab897112b92e3e4b183db26ce1d34980941d24ea1abc2e583c292df0edc4b747ef8c6e1fba5c5c6cf26c92af620a91c4952f0f2c4b349718daa56aa4b7c29b0c9658324b3cbef249122ee23998808fc7065c1a596fc839f073cb1347cf87a20f245a04793a5564ecc22c45b38e261c5c1df437d85864f02132cd910202332a0e5c265039603ec3c985b302f60df401f8ddf240d0df6afd837c8f27002420686230c2a12ccb478df30206332a2d9c2650012103435b86a30b66160428d45b384ca072c2d9946713aa159a2d9c2650396002420686ab0c361adc35c859b0b421a8c2d9947906da158c2c085830a7e1d0c4b087b919c256f43c947b985a20f0a3c9cb910ad62e3a3c4c009081a56f22d9c265039600fc07d837d0132377ca5d80f10d56186c31186150b3a167c2c09791099e5c9422b437dac0a32ec0818d8e84cb072c09f8d4b0206043c65a8d3d1c0a350a074c03f0b42167c07441cb84ca072c084813f1a9616146fb41cb8d561adc29f837d04ca03f4084813f0012103430d86230c2a12dc6a58d0b1bce331c6f885290b66133c0e545b38c4a1ae40f481e1076234ac5d389e703122f720e5c06301f6072c9b68d2a86fb0994084813f0d561ae4358859d0b3e1a8cb60934d1a9602246fa861b0c2a19f42c193ed2ba5099609f8c911952160c65141cb8a4e00242cd8125039a579455e8415152d05168db8876827f57fc0a2810d1a2238146dd4061841e0184b1b406787fa10ea022c7cf0291002630d8615008a1a04004991504ca072c2d981690072002409f95b308f2166c2ce85fb04c609fc033922f1a720df43b6878908c237ca3c4c009027e56cc6f5437d84ca072c0228009027e56cc629849710560df427184611aa50df60e580451a99099602281cb028b04340858d8e80cf188c30d84cf001204fcbff859d0a9a486a022c009027e56cc6a48009027e56cc0e58d8d008a6304004837d027e56cc6298497039605146758cd304ca32b40dc87930f121e0441787b5040e019c26d8dcf098633a23c9c1cb037200242ce8d3f293664d467442658b42166ca3c8009027e051466b8ceb008a63043c9837d2b66314c24b84790396010c35b86b9009e026443698b9249e336466e8133009609940b7990319d21184b724145808a630408c800906fa04fcbff84fd08f2072c021861b0c461adc35c8145009e0264927811f026648acc8181b5099e03ca0a2c045318204642d0859b28f200241be813f2ffe13f423c81cb008605140d087b90fc622ec67b85a10b3651e4004813f0232010c23c81a1008a630468c8d2b0d721a8c1b6861b0c4616740bc990301161344144827b1a3634a469984c3171522ee09181b924551f8e0e58169001204fcbff84fd08f232f46588cc7196e32bc1379903198a01342308ca68f73002409f97ff09fa072c0a387e2828b072c0b48009027e5ffc27e805100aa1ee40a287e3824248ac4b38cda828b002409f95b318a6125c0e58d09195e33dc2308cd4808b04642d0859b28f200241be813f08f2010c2d98145317201140d047b980121ee409f404580aa014c022805103963444004813f2b6637ac6dd8009027e5ffc27e95b308c235a46878d7d04ca35da3dcd5b31be50bee232928e828b072c0a2810d1b750516004813f2ffe13f42d9837d039605a42d0859b28f233840a2878d0f1e167467182fb1b76367c0e58dc7001204fc3c995b318a6125c237993919f6549465c45b3801204fcad98cee86fb002409f95b3039656bc1be98c1001204fcad98dc086fb002409f95b31af2072a09fc0091bba378409f837d04d616ccad38d6f2b4e355cbf18d7486fb04fc2d9837d25d60d7c6e345e7822a36c21bed5a71aad04fe1be85e71bd216cc4b781cb001237746f8810d1bf652542cd859f2c2a33b401c94e70ed21de43c687b909fa10cc24b84ad027e32823dcc37d19da072cb0a85b30bce)))) (q (q (ReplayFast.packedGroup 6 0x762f9867c80370ef448a801b0086251200dc01b003a0f1c36085cb06765af4c4440798fb22274390404399a60072020c62b096d00fe78182ed21bd0076496867f00f601e41c3807b00fa00742d182dd003a0dd402080430ea24bb200ec04100860074500801d06ea197401f80430ea24a248a98e8112ee12748af401d86ea01ec03e87512b22007416ec5fb00431bc4941401d9f16010c8a98079003a008403e88e51296156422b91630a0205648ad89828037006c4ae42bb8e5a192c1dd401b92060aec1de801b1256249436182dd0f92564448e892112463cac27485490de24d942f2892885771d4c00d83bd00f201ec03e82f332120b743e49427070e0b944bc897312620aecac883750ab25fec4ba42e580f601e43a983bd05e66424a1383870f92006c021807d05ca237446788b92b2210541ba8559229a2352172c753077a0bccc8489d50f9218f400d803f0082126c364898d12d219741db82e524211b2603d8079284e0e1c4b8804300fa105433f8f2b0d3e1bc4a2085fb175a32ec2f291508cff006c4b1449b8c621d4c1de82f33212509c3e486c30b2601e4021807d078e126c4c284150cfe564449b8559132204f42a48fa28cff006c4a097052fe5126e14a801b2f4e18444c6865327662622179c75312e201ec03e82f3064218f424d85fb0cb61a0a308c70f0c2112ee1ba887a8937006c33f92f30cba2442191c75327650bce3a9897100f601f417985610ac60c8c31e849b0cba19fc9d985fa8937006c4bc841513190c8e3a98043224d0bce3a98079008601ec31e82dd0f921cb40c58387224a441c1ba8931082a24ca16ec56326250aee4848972817f06a481540978316476a03bc33d2965006e00d895d05760f3c32b82dd0dca607c45587df254a22bc3b288a70fe20c8c15683bd32120c8400d803f12e201dc49c96e7076a235c5f783f72ee21b2440080ff284a387203bc2bb079e195c16e86e5303e22ac3ef92a50b2618cc43780970c7a0a4419082f3115e1d943ec8323055a0ef4c84807900ee01ec03e83f705720adc07f80bf1ef25b9c0d588bc817f0104021807b00fa1b2425d91271806126c89980bf29561df225dc481007e010c39384bb118a126c45f46c98356603c7bf432385ba609415d42dd8576006c19186d90c7a5b9c43c86c905ba583418e829f120d1b26191801b05761b64b73863d077a240447d86c30dca6424364487986460aecb73887911fa23ea43cc32305ba5b9c47f831d05760c8cb738cbb10f11b6648782dd0c820c74b0696e7053e24f4c8d896c8647006c45b890f0c820aec00d803f00821b94191896d053e0ecc170893d079e607c18e837525610c8e37282bb0cae006c01f804100860f4c14a94b30e7652e4c08868f06760cf444288a7127a1fc49ef86d9071e268c46d8373030a0fcc1fa87010646069ca128950916f335c45b8753076e0aec47c831d120a241e49786e506ea0f3c9589810920b0aec47e88ff85760a5432b890491f318f415d8657007e010417092f3051e178c47c88ff120b22e437293c9126d23fe15d88fd867a1b94a5948f98576006c5f7892f0dca1b0c1ba95830e0122de15d83bd3212006c4808cd711f61b4431e86e50d930dd4c0f88a910ae1c049c285e3121a196cc2e42bb877a2452036c3d312dd006e4a9801b11ca253a00dc01b123625241de806d122623e44938227077a23e438c803f008222dc1e18e6480db246c47e801b12ae0a4432b89490e1a01e403b807b00fa4c5c72b889d10c201b405d849b238a22f2036d317113a1f644a482910c6a0aec113892c80370ef448a891b1292125c00d89050c6a195c036890b12d60a444ac406d9236252424b801b120a18d4364806d263623fa036c6c92632251200dc06d003a006c01088e52ad524161de891506861b641b98949120a242c46b887f01761a249434905879e195c1a186d906e61c5c4a4863512a61b246e998c727520c843768905121a5634483491b8082247c0c5891b0766476a48dc945129218d41de891b12de245248fc95312aa247c32b89cd129218d437293a892ab1b243668954923f27344a4863512a60ef448989210d9a239449393170e36225449491b30dca492432a891f124a15acc2d8922939b0ef4987494992a625245c7894e92df0a549cf495987a631e24aac93311ca24e24a5c63b1295254e36583bd301224524a8c5e325e2386a4a5c0410086622a484c8c5027a24c2480c90f12e2242a45fc043224a1c9c887466ba39a4b7c8e245bd8c724a621dec3bd129e16f445f89010cd6254c4a28293289a22744a589091291252e43085930e1a27344aa937d2f7625442f18959285a252a484c03f008624224a9c5bd120219ac45f803f0086334c49682270e4a2524484d89712a615bc4a545bd8cd622fc48086c126f2226c42b86e50082010c4ab863b0b7a54242f18cbb0e01240698088fc917f22fc5c88cbd19b225bc4808b910cd600fc0218909312e15bc6544cd9877a2e4466c8cdb19ba4c0447f4cdd8cd655d44a74cdba60223ea66cccbd17225b9c66bc3b911f932f65c89301121d2e464ae88bf172201ec03c8cbd069a0e1c113804119ae0dd485e4cd780820dd4c554cbd929224b40c5955c920725c44ab48bf92ba25c44ab930111fa240c3358cbd19a6251445f83cb05265e9c4a94cbd882a) (q (ReplayFast.packedGroup 6 0x3e176800ea223069c0d28e2ea21f06ec663491189922442663d10f03a2331a887cecd03ae3eda878c1e928c5437e23084c11221408e7368f770352408a864c26704e63f6285fd1ab1d5212748d04f25898e130479250bb84de09cc85d40bf817e39d2813d8a3204e0d141a386af0d4e1f243a99371118226ec4f089e50c7a27a48dc89a9250627c42b789e330be197c97a89832b9a133c93e976b051225ca85ec3ff215542ce1e589f0a04f0d0c4ef440b92f6102c01a4fdd852618dc911838a9f631b4ca224fa392f6492a7b4c3b70e6531e61498c788a9f13c42a7851a9eb31d34a134f4988c25a2a77ec2c71de7085c11f4ebd82da05c40b98f549ccb0b0416983049cbf130c2e8953f087939762db94d12cc9395e25694c885ff119cbdf84da859f085417f805308f616dc90f82cf12f659ca723c70b27fd1b7e19e86cd0dbd31f663e91e7187538767a4900f0356391a70dd08f1f3e06948224dd19ba22b7a10ec21d04b937f68c38f9e9bf75e2c5494be18dd61bb45f04df5ade232f26f7c1a9034e3d626f6c115011537a66f48e27021a38626f4c109020a3d726f2c05304fe022a6f0c6cf23b25d226efc6cf0da62e726eed64d0ae615ec5054ddb8ad615bc5044db19b6241f26ecc1d91f81375e58e83d714bd37466e88af09ba747c410f436386c659dc0d14611852618e43084dd187a62b4a39ac18b06860ed439a4dcf8dca63626ddd0c9226a0d3c7c64db1a4ae3e326d3c5e331b1369636593da9b470f2c92f4d9f8d7a14546cbc40d0011363e3a995889b1b0d2c0cb83aa9af31b0c42a88570b561c04110837306d135de20a936328952e2e2a48b8a89cf1b4c19e84e699070a4c6414d75850a0a2c1b64d6f8ca222622dac29d0b69359e14d98829aaf18f432e874d0cf9354e216842f0db614623e6c1092d8903661d7952b0d720d2c65d40458c2e187c25496672b510046994813d2f79003e13387cd0f0a036400780110089353626380de9a930a041b44d3f831220021c6c69b071934cebd28fd29a5b4c8cb07978e9a530624c164d1d890a561c9af4d1b8312338a13cc2792f913466389865b24d9338ebd892a705e622846714d15a3aa5a4a2eac5d523e901e631a80792391344631c87d9104202ec8f14d0d8e1e6272684c48d0815341e01b803b007a00e47b58e1b095a3da267bc63519ed22661e59249114e1fc43af871f0d1e2262674c03b007233a267fc3dd24e533ee104820b011533de01b803d288d33ce01d803d0da216b2676c3d9003d33a641987e92f821a6c1aa4ce38d1a1c7a66ec25f04c20224019845499b7059c0b68f3e8037006c95a4cd9803664a266bc01b306d033600d80cc99a7006c9544cbd8036625265dc01b2829108e00d84229953006c8134c9980365e42227c01b089d306600d974c9807006c8594bef803653520d0c01b03412e4600d91dc971f006ca094a018036521a4e6c01b268d268e00d92509323006c9a4498d80364d2a4c4c01b2689102600d8408930b006c9644873803621ca4c1c01b24c125ee00d925492f3006c93549778036493a4bac01b241925ce00d9204806b006c01a408b8036022a4b8c717033d25be24e8e3c884f1974213496d8d6e61cc004496b80361ad41a58349053e50524b4c2a50e2e4a7c18d83130142029433c887d0d72241200fc65f0bc249f4077862b062e0c6c26a83310666111400f820902a207e24b1d6250e5d257636592f886c300ec1b049598c06638a4abc64130a911260c5844892ab1c5c9eb49538d9a4c0a4a8c6c52f39253e24595cc8a131b3c284494b8c6262b24a4c6312ac52516369979a928318c4ab2406788be019a49ec1a51bb102ae24980aa80f711d403d49398b3e306227bc4f7308124de2b1972e9267062c9f44931831644421b4c18b06d10dbe0c5836e86d7062c1b546e183161b82497c1e12b2d24b60c594d292571b3cb7649298d864872493c66d2a4524960c596f68c1b18fc30647738dd61dca491c18b2afd248632f8fdc923f062c8e1460b8e1e182a3ebc70f0fad2476be297b29237006c23e82892591235eb3192d311ad24560c5963a92270b34b1a48b7893a22da488c1d702c20484295843b2be1243e487909103b63baa487c1c7038a3c6a36fc6ed0dbd243680481c91e59242e0b8816f0e0524269b584d52d2253d2483c32f2c95241617c98bc920762949ad82890cbe122c26797fd08ee3212480c3c107860e741b6c18b06d923fe0d282bc91fb002464c849d1ba123ee2fa91ec91f30264ad448e5822a4e3c079848b05f123760db814a88771e1c40a80db002610ea3b5c03702121daa46dc467007a04340b7876891af071410348d5806e03f43ae48cf892e0fec21648c5820a0434751485d825207b442e48bf8e2e0d0cac648bd81de19b41ec93908bc3006c33686f508a217848f091fd04ae49849a381530a8922e62ba857b157522de082897a90f700e401b8e1890f30bbc17690f090df3bf477982eb1e3113d627a819c8efb3e5c0d58e8c8db300b401881a28d931b2484883eb20f51b261f898b28cff11a420b45cb82ce05948b0449b83da4e22076c167029502ae15380ed01550ef689897351d510bce3fb92a70ec622842ae86010e410b9620296c085bb006c02892dc80fb040c26180de80f714cca67803108ad010e36593532e2d) (ReplayFast.packedGroup 6 0x14b49a6c6230c36134a9a5c47508a94d2629a81f8a68f1c5ca0b53458e2e0e7466c86bc9cd30bb473453278d561aa497ed2fd23ed0936245824ca63718ac10f8982a63346648b283eb2261480616b9201010209026edd3191bb6282c2ba8a1ea6332894516856914250c3ea5d960f2d1e592c2459420860f1034004830f060e12ba987c1a51a610cb608e930e86570cb4195808a9d6f3e4c84181a5207d093e249824e994b06ac6524e139d6e384c0d48ed4a62700ac10d8882a6234c440dd81c11f7d4c4680b81cd1fa1476672081cd1c653ad675a901b039a3f5275ac1bb1d69468e8d59009234e468426091d89e4f3c9c8d151a5838a07047654fab9f5641b2792cf2523494c1e1e083bf05ae0db2774c103021e3bfa764cec91dd13bae7ea81d71dd54bb69769367244d450e083810922591d1e8a187469ce3041c738477d8efa421a8eed1dd02fe0daa8eec36b27160dba8dbc1e924451b5e9839111236e3d4a15dc2bb0dae0efa15dc2bb077d45461ee98e522871d2435794389ebb38fc0d58f409e9313047a44ed9a2a23b627a5c389031d3c9e2648f269d6b07047e04e2d9c5a069c0d28e1e9c9341547da81a91d51389e7138f4b1c92404a713ceb51c92069c7134eb5a2863d72708ceb523ba06ac708530fab7e022a984c28726492c6658c90869c772fbc1b74e119c7606f47084e0b8212043c0818e0aa11706ac73a4e919d22422a854d0a91d4606ac7d65215818a485497e5301834a410297ec64d059218b297cd06d07da442a561cac3321945460859150a5e7013caa1809924294bc60d48e88a38f06a474642e38c9a0b8a8dbc1ab1ca143ee8e391b69acf359ca5e82e09e5344b487d915f200a3ca47a8c1011ea143b613490ec921b243482a52ed8602489a079c02901e54bae3578132a5a7032c16d96669b2b0b44b9a4ca19b2a3282856d5d119d521e67da90ad034a4152437c87910de4b4c89052e1afd60f027d5cf7f034a40aa1aecfab1d4206a4825421986ba086290ec19d130648727cdcfd103aa3b9a748ce9103563e6a88ed64b0cd2134ca7d8493019d42161f890829d9307140e08ec89ea3059400740418c32010226ec4bd005a123c26e4709ab021c2488e421da3ea08741b646dd8dba068c0fa4e73851653aa727ce7320d532466489084991f323c7a881ab1c9d39260d281ab1c913df615580f49ce739cc0d58f7ca24b185431184b2a0cb0fac8324d8dab42363489252df855600d296ec39907814b5e89f83eb222d4b4e17890d6a0771c54098903b2ea9485635c86b7242934866908d42a5932fbc1b552bfa9ca134a95ad5a10069115e334949f08ad4aa604492a8a5630d141b652a9810a1562952cf85035639ea7cac3ef228d39e61f783f11cf13a2e16993089b2b4c9c7a781a71c5533366ca8ccc9c5b390c0d58f4499233a2c0d58f94991f06940d38e2c991b4c446489921191a06946474f799ef20fc47c052a3851237b294fc48b2d1d4a6671e81ab1e7d4a2e1f88e76a50f0a046f6487990f221ba93ac0c5018e09328edc131073260ea16ac2c305aa18b281dc3dd0339406612680ca9ec73e3c0d2903a9e77476c79d4e619ec639840d49018a4db11d422c526b88f210ba8a1c1a91cb51c261f883ef22851c1e38386890e11498675b81ab1c25495eb4a81f8a44329c41e58a8285b30b64910524f8c2e5f3a78bd04303a23c5a881d58124ae44ea85ac1792d29427677184c921393dee7bd9103069e42d2653c169194d3bc6026804b008e3bc2712c039007a00dc7124105820a493a92bc3ed22d13cee79d8f3102ca3d5292ac26304be434a22bc45731c149460258fd8820b042c082524f820a043c0838e5aa3c301248f0522389aa11d4902521d8142134a4b6c6a312d947768ee8ee296cb18645b25215826625da906c37514d10b1e16c82c7045e260c3164ebf80923afa75dc1c51d75481633491fd89a647be26a849108ad45562649154a38f042c8e351b7a36e471a8edc16923b546de08791b6a17309bc13b90b891ab23543c080dc9d7f012c0238ebea3db014c13d808aa3c73c0c0df8ec0a3c3011c763506782d605b48b14c539d7a314a830c109021a398a82dc08f2cc53cee0b5816902c23f1277dd05b20c137b60278dec916f40ac73a88b7224d39c607e81091df5394e140828706cd030e77f80c3225104167298105021a39c2729ce530212419a76ccf3b1db203f47294e07a3c2478c08481031c0d478e72d80fd1dc54786082810d01fe384288ed10307da44728eec1d71f99476e0b781631e6947662959648a393013c088808aa38f5274a4c8efaa3870a04143836c9e77041407f8e0a9d6b3d7479d81bd1d6907267f6903703923c2a8e0d15f07e242a27e7c1691f9d46de0808ee2a30f0154239808aa2b704940e695e6a2a304040838e069937326cb494fcf82da05847e74f3d82c605c479e42fb809a0bea872c101020e3832757c2eb05de3aba46dc78d11b5438e31f9294a1b321dca3080b4a187185431184b680cf130c061953f00cd42de85b910704da430a85bc26f04e642da869d0d921a609d413390e2a1a74364869826b22114366134827704e6436283cd0e504ce442a82dc26b04ee416a830d06104d241e28a6c179019944ce13d8258a24b500c01a43d794e60f5c5944e458176511a64ece451939))) (q (ReplayFast.packedGroup 6 0x4f246334d2999c622045a94ce3852a0f4c32b873b112a513a606c5470aaa155c60494952dc1302636086fe980f2fb45e0818909d648f43904699879e2c9a1c7c1891a390bce275818905e60e3a34bc6970d3245dc5f146998ea249cc1e294f70d322e9c391cb2f0d820a546948bdc8d331d4493983c525061aac9d994f70cba1c5434c87230ad22e8a391c5690312338c595469997522f1c3608b310e462ee431f98a12512028ca7e8f248d2f1a5c9578bf88d2f302434c86970ad6301a604cc09181a48de5f28569179d30365f68c09981222060c487cb07960bcc4409237071930265e395f117b91a666108c1b0ad2303234bcc150aea3022348c6970d221a641c8855c980f15bc6034951882a24ac41a8950a9431c4419e86d3294157ce20696d2abe31bb4af155e78dca6042960c33d258145de5f5856917993fc68bb85271fe1578e32a8898a58304f4960524f865e4ab4c3796d52d1e47d492755e1b12e486c4d1438d871a5e7aae9c31d28ad570e08195c3293557468c085271ff10e463888390ab9b13acc2c55cb8bc662926cfc6ab1b3d395632b82952791391e3668e469c5b38b472a4d9781a247dca9684af0c7e027c25945658c7a1c4c6ca80c905a21594973809f2a22365c25955bfab2e1b5a391c5ff0e4556ce3609585289d56c6152984caad75d9cab58db0a61713ac68e5111a2224c2aad5c257130556a61df8eb6ab4f198419796f4ab2f32843938c9cab1b3de40d28f82ab070edca38553981de560a12ac2552a71004619e80112891562e19a8362ab0719b41959422a8730cd4a4a8ded28715606a6295ba9c3b58d408c94c9298a52526f7ce1d1bde39640d28e22aaff0efc1e0834504660db27aad689260d39567aa8e550352402aab5c3ef20c94c0684393011f2d495e92b81f6aacb0aa41a4821e91ab011c46a55638c2e187c33e553d8c3a442631384d29d0740e47c681a91d0524ee49d9284a18b39dc7c081a9205942e69e3851ea16342e485890c504da4422969d53d25a60342a9ec4b125f954c680681cd1f8d3ede945900f03b23edaa97c63d292554a679e8fcf1ebd4ffe134827321b5358635186b71ac20022858c2752161430e004840d2185388601c80371c41367e35186b90d6e367a9dac5f90bee022a8a2d52b07420aac0998034a23f10c49ff93b4a11b185c30f86809e6b059c0b681731e693ce60b3816d1e7141a68a29069211a0fc488f53c78c321884340528b839a074c7e44ee1809a011c7705065a0fa41948375025a78e446a737d28b1cdd3e0e7c190249937023c64d54c3824257927cdd4c31f365e0aa92d5190481548e16a964aaa4315ac4f34ef3ab4a3bccb64551d9176528c90d55138dda279aa88d8a72b4554261ea8baea9ff1b0c38054f5aabe1a02a73d57517293f765448a8f082a2a12641c63719051d7e3f8875f1fb94d4ec8888aaa61b0a04a085299a7de5e3c31082c32de9498e0cb973f046632ea930c64124c5407e30b861f0d05134632f84d126b53dceb2580cf013e134a767d2991fa13ace4c193e09d5f49847734e958536198418a82e10d020854b658371308e47d2734cf9f208a06a474a4e0f879e4c34c0f4e099d5e0bae70782eb05de3822707ce691c1d3abe75781a91d660bac1778ece9d673b4c176901e9d5f3abc7b982ed1d653e56c589352923b24747ca9076a5bf04cc62292df07615356a6097daa9a71b941e5833d30ee46eaa68c65d2de9532e45d94a3245d3e5648e8f952fcd530ea6181bf037a3c62a61cffb03863b1aa60c47d0d09094e129831496d70dd45b5544d8c7e5132459c0250046013c028819d191a2b0c45944d19dee1342a5ac04f00aa1352a59d495078552be1a5839b197534ce0c48d32a95712141c0549d86620ccc04554998782525619a83370115521e1ee989894a30f2c1e78a50a8eb197cbbd84cea8c707e41cc81f281c719840719422a8af18fcc09544daa5e1a0aa22c44b134550e602881f28ee70a4c3b9541d86da0f0a7aecf5d1fa9443e8878f8aa82f112c01a5415891e03d2879c4c709823b8276fc1d11dbd3bd687982eb05de3bd2a09c1d903b63b2aa07c349068a0eea0a2c4610289397e2308e5ea80f3e8474b81a9208d02fe05f8f7e91af025446b540387fa117c21f510f83563a02845d08b1efd3e160d28f849d77260cbc94cc7a21e331c0e08ebaa67f122c99f539fac960b9c0fd50b184e209dc869837121614b6e74d81ab1f4d3ea67d481ab1d3d237609288dca34b4b6c26a4d45a73e345c0e98d449dd7469477553ff8c8a5e029fad19920120754796496b8d7225aa46bc10d11ad335e0f48cd698a705a4629510f8306443a9f4c0a903454f8632f95cc9a9b040c6a64ce98da633a246ec16311b922e62b788b898730f3c61c53df82c254c285cc27321713cf60b48f3c9cbb0a1472e40458c4e011268cc59d1a31268e32f936a89ef124427b45b98c7216e21d1c3a31345000e0b38002995300bc654455b87aa156a9edc03927c14f5e3669456a753020412e539f8376071c692530f99e24c3c6a85391a68e067a3e7c3cd0f9d4bf6b3392fca7170f24a7f537583f25c4c0948034a257042c086912a87730ee4b25536786ba131c709536587324c1a97cc6d908a934567548fb51e5a402468a88768d931b2497c9122a6c7175c66e535389aa) (q (ReplayFast.packedGroup 6 0x52d4b8c8bed17fa0f0c89f85830afe41bc89e85270a463f8c89c844d1f0206948168197033207b495a4bfd89d65c64332859d0e2e0a7c92d864112d649845e086c10dd2513c68e889b1142060c42b87652d0e1c041e285e307e60c748464bd196f201e2376c0790dda2de61ee8b578ea249ca25cc63f09712d2e2af858c96932d5c61d978d161d2cee5788b392f1a2f02586c32f0cc262824a2c3cf252d1bb63768945246d2bd62b48be4928b1bb42b7856b17891bb65a48bec8c2749c445345d3972a2d4c366980889cf0c34627407980f2004434b82e589ce004403c8b0d1676175c2e980790022139c5868b3b0bae0b9457a8bfd017618f43e4985f25ea303c2f182890cb2305419c894b01de49f43098c168ba730842e98c13161a2be460280bb0c7a617c97a85e3051219644a58339184603bc93e8613aade17dc8f745d3961a2be42b092e72472301430980bb1ee63aa2172cb3b00f200442738b0d0e261f2437680ef0cda18f4c2f92f509aa52d493e934d06660cc4172847719f6174c2c7914d23ae5d540c5856b12891bb631e86ec96771d4c03c4b2182124f2a586c64b161a306c3728753284e2de4c308b3b303e22a497a88571b4d2c363258753284e48e44a2856b16fa2234609494596f6223460844e7802201e427386978d2e1d3ca7b863d0f921bb6c2f92f50cb2499a34bc74f0cd21d0c34f86ab0d5a1abc3a493b30e26192ca1a985f25ea52d48f982cb1d160b9498d84d503de645a273c01100f2139c34b87530f92617c18e86ed18d625142eb8b0f0e2230ea4a2c6c5284e0cbc5cb84bb16ad1bb63a9985f063a139c37685d717821c4457846ed8ea6617c4b08713065e1bb42b192988ddb509c27386ed0dd2182c39dcb832f522c92388c2932eda1f5437dc84523be2242376c64b2472509c5c984e7031230d4ae6884f254e2e94a24469780f2004427381890dda13f4274863d0ea6617c97a82890cb215ac34b85d7067249f4240855d1096213c5db87d90f624a9cbd68ae68d2f617c3a986e50c163954a13832f0d2d1bb603c801109ce1f24308c56b17a1175ec4883bb0e650936242824d0c21139e5f686fb09fa1c4c31e865f0ea6617c97a94b50512139c32c833901de5cf493e84d5269a3dcc31582e5088e174c2eb8cfb2d9216343be86d70e52476a273c7530c7a4bd42f1985f284e0cbca7386ed0796139c59186c50a921bfc14a86570e76221237dc7c917a51a468f38c808d1753243be4659ac5a559a008c01117522e8c2b48ba6890f1b54a1b85c08723121c2428bfa802301e4008874f29ee1f2434586fb0cb2062427497d5109e4a9c79592730dc60f141c88d3f1a660a5458e8f5915a519663a793b31e561a7cc64871116622fa43488bb9052a19642ca8f5909062ba431c888faad25e3237dcbd30ad22f42345c74f29ee2f0c5e3868b1e561a7caae46918e222dc45f48d1b17b91a2e59597a91765004603c8b2100221a2c3a9942731221a445ed8bed03125f54425884f0fb21ec4953942f17811a4662c8c5f160a30b40c4972d2b991a2e0088b0d178a1d4ca1398910ade2c2cc108c368a1718f43a9872c8023142ca44801118b231ac63d8b97311e182cbea813d109220cc3f485070df62512008cb4b0d221a2c0c497d51092213c3f487b1254e00445bb468b97360cf4447450b9a521a2c285856f29cd1b4e42792a70f6221243f4801087230cf436983909a5335e45b8856f1a5135e6aba85750ad63132694c56b1711223e1ba888f2651346e2ca92c0969731bc2b48c4e8d17312c5c3868b18a12c863e48078871f3a642b7838e8d2f15ac590469198b2317c5c686e90c151a2e372860a8a1715bc633438f969615ac5a6424d8d161a4203cc0790d2e19a438a824d00421d44941850b0d560e3c2b3424d8d2e01e433480210ea25a0412681e909a613541729562849b1d44b4094b5049a19a42c785550aae488cb4781ef193a0f04a4c96f480f301e43f04c0d8cbe4f64b47910880f7135403d81f2929f51b417047e197f217fe5f5856b17c50bce8fa985680f31a5c03c87150cd21d4494194f724e64ecc37186ab071e142c2b382f30d821c7c44e889b10ae17fa391c54703fa163a2ffc7d9175a1654a5a8b2717522e84329978d0c6a343456f828f0c82303493092f5266a0b9426a450b8ea20f1e9d992730b0e46dc2c6438f9346122c99193ef26b6486ca91804085e71d4493992830dc64ecca7b8669049a0f1439183c5296a1c2c1798635237e17fc44e889b112a1f6442b88452b9a2cc45f482952f1a194c5748767181a120499a84d2849b19a438a94fb0abe253c9b594b501d6093420684212436002437887e103d207bc2c4850b17de56a2179cb29052a0f1c1798bb880f301e41c78bb0980f4fec44e438f80f20e3c34b48a3861a572c8fd438f871e5cf45f28bc10c6a301a1c7cbed1a362ce203cc079174e15ac5d440798d2e52d403c838f114645dc59748a38ad62cc44518bd2871f52d4694807981de5cf493e84d500f22edc3e586c1071e2f7203cc6ed0dbe15ac240865f11322ee45b886090bfa19448df8c0317d2227444d88210fb249ec1e08ae9017601e42dc84a317ce169c6bc527b865e58fcc2b94a319a134a669493c90ad649ec5f3862f00da2cc29e4c56b166201b431a8bb8a2ef0a5432b88a30dca) (ReplayFast.packedGroup 6 0x420271bd5191402054c0d14e0b832e5c4cad09375139a113c6844c77829e3b0a592c049008e3b0a4adc2af07c607d40fb815101ca03acb258b91053a31dc5828da70d3254044ad8b249b4f41f481c81a51f19362e1868bda9af357dcc3a4c89ab1a3b7480684c72b8531ee63d8f5702da420263ec46d08ce45c263dc17102d23e4263bd29b114a220a62dcf6320fd3166c11903c989b3cdc7dd81a91c6d305e89d8ff32226305c7874c379e6e06ac71b4c29a27a3fd47888f5121d1309e0d38e86974b0a1411f469987961a624adc3ed12b62e9260dcf9103563a1a60bcf5121cd2bd657a8f829823564415744879e26121c7fb4b99809a011c7824b9789be2e125c3d0751f0e06ac73e4b85a4aa41a43848ebd16d311b43b74b1f8096011c7774b0b8a9a49da582d02d1f0206948374691a75a63e458f42af8d222c141574b0786fe406c83d8b7103122da2582ccff00f10df608c837d2a59228e0d48f928fdb1a7cc724761a2a201e2348c2af0e9e228a345cf8b206e06a474045498a92410232cd74b2e3a0fac7344611895e145a2a4d1c71f2d11363c39692877b1984b8a42af889a305c15787332ca20b9432c868b23ca0ef42a48690877b305c157873305ca196434583bd0c7a1cbc35398a90c2215ac2b78b868c23184474643bd982e0abcb28873323ca0b9432c868b0c7a1cbc35398a90ec21fb41de8e8d017615bc61443bd986e0ef45e947ed8ad615d462647618ec21fb257ac1a71cdd25460d48fae8907120c148494586ea1b94707488d8dca0dd419e83cb2aee53b2398c3cf128a46d4c0842bb85761cc241cc2212a051f9ea62865f053e496c66c90c305a26112395c6c12b0918465bf80bb15b517362e68b16890f445c7a890ea855f228c3e488a3182e121c03c86590d161cac15786110ade15acbfc8b868ec315bc63e42afa72a1fb43f382af26e21a9c3068c892dfa15d460d42af8fda2f4c1578c37172a0ef68f38c76855f5fe45bf8b9901761d844a882af07791f9e5e98c5b1712314411386c306ea04f4b9087e706ad1fb6581857516151cae03c88a30cb2305c24393950d1606d45f68549092e1924306964b182232241bf971922b240d48ae8d8b1e1115262a4872b17b615a45cb472b8ad22c3a2a4cc61171a30b458291e7189d121e4518079182e196434585630ac21cac3948c59170a121c2b785490fda15d461b8c2717291fb62ba8c668a932b6c583888d1615121e5c28af529122c5c5cd8c7b188231bc3488549027a0dd4a468483017618e42838835107220843f684a3081a121a5c2cbcf189a31f45c2856b18522e1c613c0bb027a38ba5c2cb85184e02ec1ba8d1b86fe3a0263ec56b160131365c48c4d111a31425cbcc7d172d3226173962d0b0d316606780d11b2a60ac016802b01060204342865b2e1217ea60bc753114530469d084b3091e486404191f697fb39c47058e7a8d9b3e2483b81ab1cfd1a4658b8b9b18821a44637407b9ee6199403d465980f2228c3a9868b0d9a19641058be58c7a197cc2f92670cf9196603c88a30ea61b3403c88a30d161d4c31e865f0f92617c33e858f0cb25dac144847d19791a2e3a983b7254251bc7b4965103c619643454b679cee5b1c8374b1b99420e6499649a5861a31ba03dd4672c965be403d858e91472f4400d488f80f21f861ee86ef8ea25a02376d3391636321c6448c4916ce194e24282918c7216541488653111d006e00d87e08bff197cb2593231ee5173605d8c408037113437680790036173437294b50bfe1b3437788a3166215ac59748a3b03e514c453991915d51bbe32f859b2c8618ecab785f90bee48d44d2976b254647ba2e6c01b0dda01e42e686cd81de22f493e84d5244a558a2e6c0790dda1134a5a85ff0d9a2f94a14889b10ae22743ec88a31675006e03c844d06861bb45fe94b50bfe304400d87e301de22f4b7e927d09aa09240c18481130610dc12b86f7126213943778ae910e2227443585cd17d1304603c86ed089a2ff43728c11296a17fc59886e528a62ba22ffd75319b217fa5fec079089a0d0c3768961061a52d436687e3117a5bf493e81830902260c12b86f7126213945f686efab0e513a366c07912c252d42ff8af110e222743ec8b3b0d9a2f6a2ffc65f0e2e0a7c1d997530c82496c931444d889a17fc3774be190ae1d94c6c98dd0bc60c74b1f46ef889a2fe2366c65f0c7e4c8c2af925b2c965e02226c44d0dda01e43668be10dde15ac60b46efa96a1f8c45e8c590ddd2f861bf8b7122820f0cb808be1182d2dc61ba8b7097c35c045fe46cd889a1bb403c87170cbe513c45087650d992696269921124d11b364b0837f2e3245041e186412dea0c7461e910f07f1184e91e89a4889b113437680790dde1b343098be1182315ac608461396e21bbc3098bf7879e2cc2309cbe90c26497a377c3d92e02490c45e83c3066246f49c046cd80f21bb422689611a362fb432f8be516ee13acb8c870b0d9a500444d86ef078a2fdcbc3833b2d0e2f04694c1831a391bbea0088a10eca226c42b889d0fb20fcc18e8bf70dde2cecb7098d89a37197c99195e124b6592a226c6ed00f252d422687e3117a3166ad5927c889b01e4376844d182e2f92608c6c11821306e5a98b95304a2c2a60bc6c10dca3046c038b2e889b11342b58bfdb1aa63bc598444d86fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a64a808b388017304415781b5092e18fc00a866f051a002c86182ff00a2054c0a881eb03da077c7978ed926461d4c11583c3077e0e7c7d1832d05c2085422e8f231c1a1c2427184c7104e1e046a6969305d639b217fc0150016430c146866f0c7e125c60882af0a4206d417f872707865fc41df921124b612942c1857f06fe04140b3853d1c4a58f43848f23170e11b4271882b0f3638d43b6967f24a10bfe00a800b0abe160c2bf82af0a7a015431f8c1106fe0604115987f2ede4ed4ae0422b86fe3c8c5b3400b851a0054337863f092e304415784a9095a026c2c1800b00a2054c0f581ed10be0dfcbcc90fb26423f1c90895a11c160b9c01a808301020fec2fd85a31e4644ec7809137098e0bfa005c57f055e1d4c254828d002a19bc31f86a50a7a015416c822b00160efc66c92fc80170a3415780150cde15fc352853d00aa0b6411582e70b0612b42548c1100150b6638b86a91c6d002e1bf818108ee015404d863f092e0ab406382d919ce51b40458de52f321b6444182630bea001c14d8455097e3c441bf81670fa644ec63e800a8fa70f8cb8c869907e241f2115c4ad0c7e020c040806f190a54b411586f513225d52146c0150b060a341bf90c30ea619bc6088c9d07860efc92d8c88851b15fc2c1855f0ea60054254866f0c7e3044157828d00a2054c3e985b307863e4406289768fa70abc608863f0cde0a34028837f1a422c14791973d134617fc92d853912b50a360f981f5009e0264b258111051a0b649089689264e16845c8428d8a7a0f8ca53829b1932084c7eb422b9dfa543a00ac583051a515c31f82af0fa61d4c2bf98af278e198432d8c171e7a08ac29e81ed1fb248c400a4c17892e12b4afb846b06fe48c466e90fb18a64954683853d1e3e07b4035882f09c61c224c8c3a713211f4e146863f0fa61d4cc5793c72462005464e422ba8ae18fc115922e8fa7515c31f86810cc257dc87d865b095a0a3424b8c110afe07cc23587d3297a3374683925518a63c7c3b6882b09c63c8c75e46e1aa560f8a146c583182e0abcbbb9457092e304462d81eb03da15fc1bf8c5321a60a3479e922f20d21c24791846d1ce23834aea8e791cd90a363a998af0c3618741578c1706fe15fc2af8c5b03da07ac0a8805128ae125c2568e7d07860b5ca6f80c72f8e0a34370808b0a6e11fa73ec57f08d60dfc8698c5321f6304473e91031e46138c58f92b898b718fc75f945718220dfc62d8c899e4638b262dcc110ea662bc30d861d0afe305c157837f278e157c0a9805128ae125c0da84ad2bee35e423581f718b60f0c16b8395018a5f1c10f8035139a1b8474c4c5b9912316a60bc63f182e3afe33086809d0f3c8c8624c178b060abcbbb9457092e30440da8e870ea615fc29e8167245e3cf423595f721f63afc0fc837f2fe2434c60b84e31e4620ac7c080390ed93a1e31f9457055e07ccafb8e870afe14f27ecc37f2ad53f5e354862c9ee33dc49e3963f1106485c32d97c885b31c5c16c96d886230c44c37964a9f9f358428d86a12ccd3c3e080810f1e1d3dc69cd94bd26250b66ae382d899cf57f46838ce705b1399e7338f71035641727e3c7172fd13cf631f908d096d059e79e81669ce33b8476c887b213e39c49e54fc398361bf45b34f93898e4b8a7c8c2c905b618b25a0c37f0d325404b8c8bed1682062481a4f8d88da456a7c2c4f9069604ca348cf93227e432c3484f83ab2a36341d6844b2b6d3de6a5a941709a93dde89f911704e64eb47c991171e2645fc8bd803902da043c0238b68940314f402a8a009edf112c0758305053a3caa1d5c3ab217a3632352c69f0d4a14fa7b6c1031ecf131ca4d48a39d12228c81f4f6386fe3c8cb8d4f5f805a1152129c4bd12f649d2127c53d0896111402a81fb049e0f8c795866d05360cac1294f5b988a3caa7accfbf1daa40a47a890208b973fac8ae90351f12458402485cb10ee049401c846d2bca1e5cb8d922f2b82461cb8882632d4e441a7abcc111e453d361dd940f07364cac5c84f31a2ba40d47c491611e1200e40b6846d008e040c9fe4b6d86ea2db25fecf232e3917c643783751639000eb8d8feb17fa4584024800284630154b51847307fe461c9178431084617c41184f27ae3e3c8e7918b70846308c49cb452d8a6214b2790cf211e4d3c8e5b5856f2e313c8626084c71e4139c6879909c82cf3f3ca9481671e6139560a9979888d739c472a91a908d6466a78fc04d008e2e6478f86fd1e45392e2788cb924f138a67258e29034e3d32725c1ab034a392a799cf33214611a484a4f3388da119c84b4e7188da39c275ed0311f0a41ca758d42324620c4273dcc53170e3834023876f16d211a48a54e0d9c1a3ac40d58eda98a7314c75e8e7a9d0f48bc74384b701064d02005c4db279620ac025804900161f0c7eb8f332a8e3f6279bd507257d3cae4e68b9125d600d2788c10f021641fa62ccc5921013bbe01c803b1ecd309e8408c2720793aa6a21906e986f30dc7e344f789ee00d274cc5371a113a1ebb79415096d0c0e08c83032e8139f601c803d1ef23d6a71bc09b1c6d39ee0b790749ba7374c170416f82d605bc7af4e7188ce11bc8cf4e6fa97a48c49204e359cde38d47bb82691ed938d643b8e3503563f0a737c2732192099c43b8f6e9cab11a4238919c985330a488a4c1b9836) (q (ReplayFast.packedGroup 6 0x14f402a9495088a0bfa2f8c6791b8254422eec5cb1942172c0018c111d6e5c7c6ca82d12df63c8a2e5c5830b951256aa784948b97000c33c867318220abc2e58c9d2b2e323471685b307860efc745832f0afe1774028815302a252ccc2885f103ee5a1c4b580a28be30b2c1ca91f326363c8a2eec1f30a7a399405145cb8006304415784a700a205442e581f70462592cb479495088a268a2e5c0030cf219cc3a985cb0e2e08bc3dc8d208b97000c60883e3077e0cbc58285ff1e4508be08c822e894f475c0fa81f30462592cb4787e707c5097e34c97188463241cafb422f86fa5d0210dc21b2835000e3a98002801f0dfc9568d670be23e247848feb220e43948708161001d001e278851c800b129cbae4003800a0abc29081b504be001c11781e303c2077c2e583c3077e0e7c32082e1032e066473785850412082c1bf85150a7a1a94a36966921a63d5c118846b0005172e12f822f03be001c00282af0b0a0dfc28a853d227e3d5c5b6978f088a52fc9d645bba5ae45b211ac29f305d08be003825f000a304415797690b660f0cbf883bf073e19041709713032e33641bf86cd1e46197c65d858930fe1a0411785530aa232f2003c25f000a0abc04d823503c2077c1ad9839022e4c8c2c2820930ce14f43528055000e0efc1ce839f05ae065c2e582310066087cb99967b315d001e12f823503be0abc0f098392646161429e80550d4a619c104811706b6078c0028007032e56842e5400784be08d41ad864103be0784c1c9323022e026c0f192ad1ee20dfc2c281b52f32001c7ab8c2921ba3c3c7808fe31e6a003a11ac25f000a08d4bf8837f123908d6157800504be30442dd8235058f0dfc17f4235832e1c5c32f95810bfe490c66c8641053e5b642c4963f197652f41638551046a49742fd45bb84be00141df9799000e0dfc1df9085227d145635293f087574e6cbd5826084bf001460882af036a097c1d583c30c820dfc28a85850412082c2dd805102a607940f39687188a1a9c585896b21562ff41e182d70b96532c1bf90b71ec62db48ae97731e61172e062823104a516ee28a820b041216141bf825f07560f0c14f8641000a3044157853d0b760b84b8e946d1e46197cb1f45bb855e097c1d583c30a2a1614104820b1f0a14f402a864105ae16ec32f896b088a58fcb438de503d24c6c26945bb87560f0c15780050a2a1614352820904164fc429e837f0c8214840da8f570b9514561bf83ab0786190412f800518220abc28a805102a65c7c791896b0b125a1ca6787268a2b00140f981f5078a2c6c02787172d1e5a24245865f24290eae12f8005055e14841bf8eb70b0a145402881e503ce0eac7bb4515aa565f7c157853d0d4a015424a86af0d5a1bd4b4383af04c207a4310862b053e4f1c2698ba5245e145434844958a7e1a9435d8b8e865b3d6481a425f877e0014ad48005055e14846089117207e097c8b6837f16825f6417fcf23227d097e0da81e703d20f8c7fb8f1305d2049408096270f0a1e6c076858522fd002e1f8910c800b1d4c002800b18220abc2b385830afe0dfc12f82ff0cbe52d4c2d987f065a054c0a881eb03da59a426984d52fb251b4c1e93e913060d2498d432d8a7a392c0c09187117618ecacd42ff855e3044005800504be0dfc2bf85830ace619c028815103d607b411583c3077e0e7c3208e9505c23c8c73782ff0dea614432d832d0bb90bfe1758b1f023a041427e852105fe48bca3692551cf50bfe08284f109fa148429d869f0a365a945c242eb807200dc70f428d88da152c95d84e084bf159c278857f0b065be4add968f29920b64041808100fe358412f865f2cd2616c6fa84d30bf61b6c28d96a529ca0efc1ce853728c5097ea648d61010256ec16c86412d1e026c278852130ce0a340a981ed2f324ab49e8829f05ae097c337862d29ba1014bae8cb90a75097e1bf90fb09fa1a042dd90b10cb63c8c12f8b1f043e4dd41fd82eb245e2e5a175cb1f18a643ec83486e10e1100162c182eb05fe52d433a8005055e61fc24a81512b2e32741e183bf053e25ac170968728da1c9e0f884d4892b0bac17f800b0ea607cc60881f5294e1c5ca5a8675055e159c2bf927909e214f4355844b060a0e5c8a242ff800a160c17f42eb8b0600143a984950afe197c1bf963f07860baa24ac00505ff30441bf8c8885d7309c57a8ea8800b0bac39383bf055e304400585b32d1e160c0fb83d9072a518c0a9857f07860b5c16d95bb0ace3584002866f2cce3e4417f985b307a4c6a17fcd6109e20bfc24a84050a75001600582eb0e4e159c27e82af077e30441bf85830afe5a3c62981f707b243ec1e182d705b61484b34963f0b76196c85880052996337423584df1e462c7c3b787d2800b0abc17587271822002c1bf83c305ae0b6c2b385bb21625a3cb3484fd0b0615fc2908005009a011c7708b9907e23be2002c37f18a643ec7918ebd0fa62da400286e08fa741d481981a51f0d1b865b4893500764302175c583055e002cb4781f31a42054c0fb857f0ea656ec608856705d619bc33a86e130b613547b98c0d1e6e11dc0408eb3046a17ea370c4f105fe14ec23b94cb1f9e146c06580cf0db6020466885fb12ae1b8422742ff8d3e1aa428d97892cce5d7490896d507c50bae1bf96691e462c12146c4f10d4e42aca65851a802b) (ReplayFast.packedGroup 6 0x3e0489b81210a02579217fc2af0456160424381e130ce14f402a86a5001e082400188970a4206d467d949504c60a24140835b0b7e3bbcae0846b1e4644f473b913b1e023cd407e82fe890f0abcc338567055e619c11585810a7a003c0018521036a121c22e847323023e5c7fc91752082140467244878c7e160429e80550d4a046c104889719f65254a4e828905024a242df95630c42570424384b707c64e7a118c54d0b0d08ae157800f0006177411884a7033208ac1e19463065e0cdc07a87e7156108ae001858d04620abc001800f0bba225c2b38b0b04561f9c4a74b0b894e0abc001800f0b1e1544ab688971c3a137e791821e894f0abc1188003001e177444b84a7193a328471685671e461f9c1e14231800608c42c642ff964a4a3c971879d098e31da118c00f04620abc00185dd0ace55b42c7855109be0bfc4a7d6ff09164c8cc5285f924d10bfe1df82af0006003c118956d0b1e154417f88970455137e19b958a85ff0464ac5963484630efc15780030bba07ccad48c9d046202642b3956d2b46268c2229438843f2bd427b98c12281003e10f800309be253c00781df1c91003e4a782ff077e0abc26f83c3053e000ca43821f041608240da8641246a0b8458585510d0a0a14045804f1e46003c1cc971c9617190491a9867058214f4b518f6316da45924a7c2af0006137c17f83c305b60efca4392350b673c8c8b244df85fe0efc1e182af0006087c26f894f03be0824105829f0b0216ca4a7c4df043e0bfc1df83c3053e0abc0019487129e054c0f281e7188a28063458f2326563de24a7c4df043e160417f83bf07860a7c1578003041608242d9c53d0c82253c34244df843e1604157800305fe0f0c10581fd0a4202b416b84df03060784c1c8e57035e157c68387a90f62211445080590b662c2c49dd10b04da431a2d9cb7116da36945ba44df843e160415782ff077e28040f39687215601440a985b30d720f0c62286e10416079410482db05ae000ca4385210d0a48d449d82610cb625cc917826309be3c8c58f8b0b9f16458c8af915320ce14047748b68941f14045b44a01855e087c2c0853d05fe0f0c16d83bf0006521c29081b52dea1a145a092350cc24d8c4c8cf291dd23c8c81b8fed16163c2a17fc0032306087c17f81df0006152410f82ff03ce077c105899109920eb24c8c2af043e0bfc00181e73132372c8a08883a2de0114791927d04bd16ee001918289930a7c9e04495a3023e5c8ba850116d90ea624381e3033256841d486af1401121e29e805509290bfe10f82af0006121c0f181e10b76082c10481b50b0214f4342893b05fe25cc2fa84c8890f121c0018548890f087c1058209055e000c5a08883055e087c1058209000606d489f85870d0a15446f2848691072d042c0853d0d0a11fc17f946d12e611dc44185f51ebd13de887907a843f264410f97f100061b22205c15300a2521c2c7854d299e3c8c26a856703e202642568c4509ed087e50782af000626441df83c3290e190491a8f2719122d040fb839505ae2d040fb83d90c82054c028829f0b1e0b1c2a6852f299e087c2b384ad04a2102a507c991077e0f0ca3181f5055e000ca438641141e48d46444b41ac965a3c586935b2bed2c2e263949b0f0a1e6c43b8f8a89933fe478a914122363d445b590ef099233748bc4af5a66641ea507d9252d1d26460019342889b15f4226885292b73e3c74281ab20fd255e00186d710f2158c6ca9300920f13c435293f90a7923ee35384f130ca42aa3e9c4f10d4a14f429f851b07fe1abc96f474582ca3352393ce290e891c266478e608dc30b6cb338f91080a00d2348c65705e917c677a912321b60bc477f45dd8a9a163a160d8a10cb611fc160426184c2096223fc61925fd0bfe32f965d0d050b1e34186850cb660f2160c6850c82283ca26426191f60982117d00921fa45948988f511e59000e1bf82af000608bc2c282ff03be14f402a86790ce60b1c160847f032e06641ce8cd9073e3f1c20280350ea619e41e18209065e0b2ca5998511ba511fe3a983be85830abc001822f0b0a0bfc0ef82c1058e145429e8673227e3d5c5b6978f088a005c9d642c7800608bc17f82c103c2046cb1a94c905a24c8c7ab913e8583160c117c22f05fe000c15782c12ed21d4c2c497f10aa2154cb8994b2858308bc17f800318220abcb1a82d10b1215442a98e1d058d08be15785f102a2054c028857f0ea608bc17f80030cf219ec33985dd0b660efca5983c305960b040cc839d19b2614419792111ba632ec01a897b2eba101423f45f18afe0abc29e875305fe000c33c86730302177402a85b3077e52cc1e1946319b2111419780a28bbb15fc11780030cf63f0c64845cb84ee43b216ccefb0ede4b8c851422f85fe000c33c8673055e15fc2e5805110be0b6411745cb85fe000c08c82af182219ccb1a83350cf215fc168853d00aa060416c808b045e11147918d9c85ff000c2ee82af0b96304417f85f100a205440f281e72e3a1d4c79184d5088a112c00f94b31b1a097c74145f185fe000c2ee8585055e172c3398c110a7a01543a982092e3a14547918b6d2f1e111400b94b327590bfe00185dd0b9630442f881e70ea61ee434885ff05fd1a461979471227e097c8b645f1855e000c2e585dd0b0a30443a982090f721a446e185f08d23))) (q (ReplayFast.packedGroup 6 0x22cc28825c92f3470ca45836c92ef0a246ab496da92236d24abc0751a752546a5e92b104b1253e32e84c892770f0497083432dfa3df249bd53329e25412493d0472122069c74b490d8316635a33bd46127bd19c6338867691074a9483945af8b5e1a123f3ce5d0e111ee64bc85188e5b3a944a8904e8da71ad4097983a8c234ffc83c45e18dca5ab22eec37514bd175e7e48e39034e3ef22dfc6e5150516ee64b8d428b67423449682e08a9356bc6a745438cde19d47e3443d88c210f4150d3b109c100ae015802300520a8465d44f78c821974adc974089bf58bc99244d1a1223e840d2904689931a14a868682894f1a1424ac65b0bf5091614296d30489124ec4b848b24361342243c90d045d0c0e9098454855f25b4308425f8dca51f4381425584d60bea127d48f01a1000e1bf80028463154429e40ebb0be18f497a956d296a0a24075820b123625ccc6640ebb0be18f497a8289296a55b497b858f0aa237b46fa949d234a14cc22883e30bf6518c8f240e18da63f4a03dc661293a542a007d2db2135000e0078003055e14840da80e100f6082c07581df03c607841ad989904aa3c8c25f8d150b0252d426a965d0d4a11143978cfb0776065c0cc8f7917ca19b42a140eb80f60abc001800f0462038412792f706061a2c7248581296a121ca03849303ca03ac077853d04be112c7ad4493800601ec00780e1055e08c412783030d162db47248581090e1e24a5a84d52cba07ec24987290a91124e29c87130a6e3d3439744878006003c070807b055e08c412783031c92160410581e703d21a94b2e872f07760f645f24303ad62519c01693710ac6192449b86d527d5093e1578003049e225c24a424f80f60abc001800f01c2519c2eb9487090d08c62b0823080f70abc001800f01c201ec127877d0776521c253830301ca03bc5f2430380f6038400182af001e093c3be83bb03320c0cb89819712ee521c25397f70e520e743899463081714dc26a424fa6f65be203dc003001e038412786d715ea21e4791856300f50c0e1cc83ba84ab3e2c7f68f0b1d02457c43b84c7011e040cc13424f80060abca43840a81c3003c00182af0c96093cc4c92a104aa0824070830303be124c39695490d4a1544a9c84df22c9124e0f084bf0412192c91c92a1313214840da85630b0260e4a5a84d5088a5a8ca9c84c922923c2c740869908990c0e0078003049e4a84070825504160abcc4c89d50e260c0c8b284df2842550472484930195137e12f919886075654104864b24724a84c4c89d50e2614842b185810606079402c84d5088a5a8c67d953904c613247c58f0b22a6457c8b1803902da040c50744c996da097c7d091950a024622181d59503f63dbc29e40e18006003c12792a101c209540f082af31324ab426440e180060abc12798990b6609541058003001e0abc1279899092a121c065808d0606079402c92a1036a160426482e91e463e2c785915f22c600e40b684c701c2040c23691410f0a0b5c168893b0ed9132679191491e16457c34c84c7179d121e2b185b28607000c00782af049e626424a81fb2d1e1ccc2b18e05263109561578003001e192c12792a131322754389848704aa13240a997993076491433683028993003c001825526f6093c15792a1313207e4c1a968f0606491212ac003001e093c95084870db20abcc4c84a71caa07e4088968f2bee1ccc9b8829b05a22d3cb8786a508ea033412a8454894f3c8c27b448783ee1b5c43c85632d1d0c0e12f821f0d91093e001800f090e078ca3781e903ce27543258713055e0824105830325ee0f8c493866d2e8239242c0853d049e52d4222808a8607000c157889706050c2e01c803d1f4d0c0e0078003090e082c15781e903c6079c29081b5092a16cca3783e313aa192c389856306065d041858990890f003c00184871ed20edca37877d31e64d0a243c00f0c96000c1e289d50e260abc24392f726f60f8c336829b094e2bd410f84f72a32618c99e97410bc24ea2253c00f0c96000c91c9421090219b415792f713aa1c4c5b8971916da129c274818330761574012884f0ec6178495388ad24be2eb4a248b72890f000c1578897090d129e007800312ae3eac1f88375160d121e00182af0a4206d41f182e91e4641ec57a821f1f1607b40f7910b1fda56b443b879d23821e1cb35440b87764c0217fc3d9054a147a115c6850d0611dc32d8454801f0abc00182ff290e08ac0a9800f0816077c0f281e72d0e311424387b90736280224acf230d15121e17f822b0816079c0f281df001e046c1578003290e3e0c1d684c91d0d102e007840b07860b44157800305fe521c115821f0dae5fc40f58f23234a000c2c7440b84560bfc1578003290e003c20581ed03d6163c8d284de8817003c001822b0efa0bfc8c1821f08160aba17fc003055e08ac17f81e73132077c1df8dcb22821524441918285ff0abc001822b02a60efc98097990ef90b4e8bd84c71e2508ae0078003055e08ac104811b05fe0f0c19a82d3090e4bd4a5a8973123614f2243c00f05fe0f0c1698335055e08ac3dc811b0006225cc3385b30412160429e918712e6558cc9342ff8b76003c11582af0006160429e805505fe111467d8289314a590c45d8e4b0acd0bfe157822b0b0214f4c3382ff08ba11cc15780030a4206d424a913d1fc6) (q (ReplayFast.packedGroup 6 0x3eea132c2651f6e07047de45a19f6e07040e385d68b3f071c0ed8edc8b3b3274b4785488b37071c7db45498a92074c0e381db1d9915262a48edf201d15260dd81c51da5150634c8d8a89c74e2c1e589aa89af0fa49704489861a2872122c30d1571014e2338052847f091411f445b86ea2dba130d13304c10eae89983aa887315347254383a96a3aea0aec15d124509960dd928a81fb03f464d40e3865e038a0e5c64112d5001604f800482df05cc0b7413f8cc225a206cc71701b103a631b8c7881bf1b3c6bb4053893a0424b5092cd09c500260298009081a072c6ff80df224a04fa06fc0df0b0a03a209fc053027e328c0298df90d62367c0048cef0a020e0c24e8df28397014c004840d04ca44940e5426581be161423e8db48397014c0048df908d204fc6518df3093a0424271882b1052202496581cb2a2a33ba0e5c13f00a637e40048cef15ea14040b686b100a6367c351859d0b36142c2cf8c31185e30cc361862f0e3a227443581cb086e5b04244959112c1072e0298df901be00246f583fd2232148462a8d26827f014cb478ccb008e37e406f8cef02da002428098391a5e519c156846903fa00f43558dc11b2a0b5c6c882651ad24a0c136896127b60ca4372834f1c1d037e0298009081a44940e5859d0b3e353c6f9813f0872163406f847513b6115468784bf269a058c0e0845b040e5a3c2a4445b8012119c09f843d8f76205c27040df80a637fc0048df308ce186c30a8deb07fa13043a8868109c210f44b0882b104e171440187811afa4d64c85886d0af20ba406f8cca8873014c2cd859d324611f46c8966d160d0e0e2cd859d2bd1072e029858881d33804029c1cb0b02072c07485830a82255c02a805300a216741c141cb81d201c4037802300e601d40e5856113aa158c8fb88c90b7622cc6468003076a0d8a1c1cc570e95072e30d80e9009e188c02a84d70d6e1aaca0c895700a2166c2ce81cb0afe315c4ca899712fe179466641cb8c3603a4027862300aa135c35b86ab283201c403a87430b1e15642af8ccf2b76330c459801b119503a6074857f0c3618540e599230cf9072e30d86152a1503a607485610ac60e0c2c186150d461cbc4ea94670c361aac3a1896517fa4414004840d0d6e16742cf81cb03be4d140f087890a7e0b949a689ff08b610e4c3641cb8c361aac3a1896113aa519c31286b9039605d42d08965220a335c3c483b113fe27dc1e588fc8b4305d4a3386250d7225948828cd703ca0ec44c4815300f1072e30d86ab0c2a1a8c39789d528ce1adc35c86b1131a044c4b297e3039619f41dd828910fa0ce21c1c0e9057b1d4c2c741cb8d7225b41b640e9974a03a40e585831b9503a60e581170b061894074885f057a05d410681e725c10af6168896481d303a4c60896481d31adc355853f0c361d0c4b08b8500121ae42ce859f026603a49a6845b18ae0af466188b9199232bc656801b02421404aab42bd9ac2002420695bd1895084eafd836883972e9410986b90b3616840e5885f1a420af41c1867b28f20dbcb0e8ce1173227621c1d7ed0c36185460b42bd8d72217c690859b0b422594a3c836f1a8e368423b88d92bbe0af20e5cb7504262e14004803d0c4a166c30a859d0b42072c4698383109a19eca3c98f32c6a125c15688f319c257d458f8b8f00d620bc2718d7b06c23592479c6b90b361684a3c836f06fd2136109990528fe5fb21c1c61b0b3618542d0896528f258d433e82ad0d720dbc0e58b75170a18942ce85a1070621346708b9091a7084c35586b70d7216742cf8d21026603a4561853f269a07cc22d8b9687073684043828907051ef624e84e284272e942c786b904265f8cc6082d1078625e45b942139ac2163c3de89370ace125c35c885f16ea2e1430d86250c2a167498383b1078a1a043a885e31616258415682d71682084c7aa81f12c1e12fc9b582e9086e21a4469899b0ae623ca469cb4111a6002401e8c1125c60ca47bd42138d6e1aac4698b75170a002401e934d2bba084cafc853b00d620bc6ed84e3215924de3de858f0d56186c31186b70d7218542ce859f0d4614fc49b86810ea24c1c9b296c112c24d1426794bb0d6e1aac29f859d0b3e4d340fc845b18ae2d3a49bcb730b1d1ef64698b751ac2163c5c28009081a1aac30d86b70b3618542ce859f184e217c29f8c29092e1a043a8966d2bbe5b04041834d1a2624dc17384e3076620bc0cf87bd036a006c1034c29a9065322613c61b0c2a2dcc60bd5530d013046004803d0ed24f2c3c68d4b19d624f46954b738d721adc3558d610b3a167c099853f01d207cc663934d08b6315c5578b7306192e968618ba497fb021c6da4ba59ac2159a5ccc0091abe169c6e34b8f971e09dc1358d70971f36ac1348d7e919300242cd88c891b7047c0ac42bd801235546fb8d6d19ea34d46d6826f11b60af246ccb8f10da34e2469c13f1a96043c69e48c991b2234c20a88c8972f315c4d84b919ada0d846c04b41968235641368d5a971f01340238cc4970b002423384691be12dd6b0a960096e74d345a7c8b9154a15cc6284b419ab2360a592c3d124412c7e025804919f92c2e35c859b0b42311ca0e49378012342c6f38df1126e33aa583c3f11b512bd66978ca3035233ba1bec11906fa4f62558c63d2af1283e25b96a50d012806a5194f49323) (ReplayFast.packedGroup 6 0x2da20c0c1b524a61c5c1c7416780120a7c0da92532da21c5c32f88f3026204a41f481812786059c1bf968f126d06061d583e90dee4f0c1bf8181051a177c2f7955e851b11cca4a951c820b00240da92530e2e13f4b7c839d020a1984152816730ce537496a927f010e096631d842e82cf002429081b5097e23cc094853d02ce22ec31d83051c0e0a32082c00909fa0e7429096f9036a494cb68858f07d20414c3394dd26fe04a496a8e070b3e4e1c042815f2ed64e442a1825929961b8c77882d90ae615ec5818b4d28a6317216ccbed040215c4853887b05b1041600485212df21c5c0da84bf0cbe23cc094853d02ce25ac45d81050c7619d41cf8305051b175c1468e108ceb36c40ec8c36873b00240da92530b1e234ca6e93a1073a49fc31d8675085e020c043936d25aa175c764949112d10e760da925329ba5be49bf8009036a5b441f4859f073a0f0c9c885430dee177ca5e825904fa0db22cfc59f1b61234e00481b50e2e163c32f88f3026204a446982a512da1bdc30b865f036a494c500867b12f225fc26582fd0bbd25fe32f84d50bb20c6a4bcc1b527ce179c65b496d8012197c267862d0cf25472469c1b50cbe23cc09492530b1e234c30b896c92e31f645a4496d8dee28044b5c1b50cf65dacaec8ec92bf6175c4b4c6fd2ead234e32f84cf09a65764a8e46158c2a234a4abc5492d1e37ba015c02b107f1d442c74439830e28ac60f41c383863f921ded6f9077900ae01589ef0ace20fc278802b12ae10e44f086350dca1b044b489e30caa15bc5b189f892d312fc426c9df1ade213221cc43912c3278436086e512c227a44b2c56f13c525869af88952366607c67689c88873159c6ee84390b43280c2b989ac887318d436084f10cbe55ec21c85a10ae64c5451445a18d824d7c44a91b30c6a1b944da981f0b421c6a4abc02b13e120fe01587b38d6227c2351c7b30d4626c42b589b28f671aac4dc402b8056000c2b3818b265e006a3b7c6550f111a6e5d4856f17451a362b7868d0f966162346cbad1746497c1e2801e8a73607c59b446b8dca488434d402b88d62a04015846b0a721a343a5ca750d7f15bc53d469ba492195453a468da89e22548d986e50d82601c2b384f10cbe55ec21c86230b430f1491085a1054a293a311d25f14fd16863a583b08a732a0c235c46b0056159c29c857317d514e6a2783d109e222548d985730af6136692f878888d72fb42b3802b08d613642b88c6489b3080479984d90ae230b226cc201030e13f429091bf113a226c44a889f10421fa442b88450f5e33dcba285712f9606bc34686930d36260405b932f03161b6c5c68c6106ea46ec09c8351044a1dba235c009030e00ac2b384f10cbe55ec21c846b1892080468b900d2026404424e81af1c821ea4b478c0d1b2a47a426a8549198e59a40418081184a0e5429c941f0bf511ae25f818709fa14841008f33202a404c808846b09b2513c415889f107e1ebc2a5816d2f9511ae9de91be887310e4479402b8056159a186c30d18d50ef6b4780cf01a2331c014807f02ad00ae01588fc864b190414f80d88057163c192846b00560ef42d0816f116607742b58a8d0dbe29a22d0c009077a197c320829f03964844b4380d909220f142d088b30d7e0cbc1bf85dd2c7e188c71646bf8dca18962d9856b2d5a29622d9c6e52d5a295a2d0cac115a229bc374944f11362f8445043bdaea605bc45988c903bb2a2c4408aba82df2b045688ac9154213ac36086b91a3900ae25f81dd00560efc0b783c5077a1f3a015c0090c82062ca52851b0d661aec279802b006a5afc119836d2b92331cb4794970b41077625f975303965a1c1e2816f82de18542b98579172a5ba4a06416f91a61b042d9871f0072225444f88a10f661ebc3b282012d6a0fdc139831d03ba3ccc0b78625015a5a3c0d790fb03a24b8c77146259c4e041497141dd8092011c4d0818703b916ce360871f113e22843d787652f965c8cb5a446ba4a625c4235838f8012361ca6e92af0dca1b04b6a9807071d11ae004819f053e25c492996d10306190427e865f0056498465d84f5294a04a428d86bf0db611ac31286e51166255c197963f0b6624b431196dc92af601c52b856b14b118965608ad1159213ac312446b8012067c14f897124c2197c25f96d108d65a3ca64948f126f5d5c5b886b78ae65c62235c00902ce19042d98e25065e19ec6c4846b0bae381c7648e1109c220ac41f854b0af215b42938c811882268435b85ed29510c9647e84bf0bfe0c94491c32711b329e4464c56b14f50c9e2b9857917b90c9646c8a83289e22843b2889f0f5e08044648f3303a6061cb5a83f7162e26842e6899f06f60c9c19292e31cb523f66c388b911fa31442bc8aa691fb15ac2b98aa491e75b4490e48cb9196236656888d398fe15b464348cba89e227c3d788c9159a2b245508ac10d864c2a464c201035e17342b68b0f236230ea459cac710db15ac55f485f95462aa451f91e714c921364f1957b13d91e265e3957b17d110e609484388e971a9c99746b9830e37ea35bce331f9a12747e546b1aa4227a2355c6a3144a15b451646a38ae615e450f462595922a843098a6e8c4719b4b478d9509aa533418a461b87962a3230ac57330e1175e77281c503823b122cec3e50b3917168b484c71e1916eea9881bb0382)))) (q (q (ReplayFast.packedGroup 6 0x220453840418012268ca22865f0c7e122c9db87170c5a0aa4155803506960104141800280830024a22863f0916197c38b862d05560aa401a834b24b617fc020840d16221b942b99323097e24844498a77030204fc507948309d218dc9d3836d1bad0a0e0c58197195109661ea895d0d96180c304855a849b4f945f4421b800a157c6c5858e83bb47a4609416f800a157c00d858f02de077430a88b283bb18fc0ee8a7b00121b04372857918ce0f44c03896716a622e43048c5112ba122c4aa8c1483bb00242b986e50d8215ac0ee856f300e2a94c878a5682df006c122830d0ada26920b3c18714dd001641f80050acd00ae1e789c8800b0014015850d02ce05bc4f889ef13d21b942b7884c82df00143d941678056143400287b313de27c436089611bba1684c7f957b0c6a1c6c079415790a21382079c9b50ae628a2054c6190c4219f2002c83f0009025e0ec8fc4800b159c002802b0a1a025c0548003003603cc5df8beb090a2fe49678baf031215bc37291cb179a2cdcabd80ef17ea13541c0843711762bbc7768868823b062412640f3803603cc08e86e5289e22548d98ba90796226492f876e823b006c44086c10dca1c7c44a8845236615bc5d09807164e2e8cabd868c81e71034a27889d10422f0431a80f317da190431a944f112a477c422889d10421034a2380ad17620624bda8891071a2ce414783c5065e198418982e12c7e086cb6585d50a7503ce5788e4517d902a654080a9033e1034a27889d112a20848d980f31506488408e846b24be55ec562411d87ca48845398def0c6a02b4a2340f3a89e22548d9816f0dca07742ba856b154e607c52c829b065e54740b340a9881a02a45638a9f14922a4405d86390526511c37d881c8153067c20680f30782327462c85ff019e0344b9a94cb005201fc054815530cd02a60ab81dd0a463fc204bc02b09fa001404b80a90006006c1a1975327860ecc1b78197033207b41198907006902a654080a9081a513c44e889b1042215c08e85210b7e0dfc2ee8c5315061b04380870308e2152c420881714e629ec2b78635279e0e4ca23411da89e22548d9889b10ae16fc2ee8a830d821c042f1811d03971984c42411d8b6615acc0f8a5881530d0cba9886707660dac9299491085d025e00280970786000c1bf85dd160a5be45b34097801200ac289850d000a24c437180a9003622fc20680972fba072c12c828d2662492457788ab177e1f6441086392f1a39145ae40978b1e006c45f852109fa1034b7c809725ba04740e5825905060a361e78b3685074cc47498e91249222ac5778bbf0fb2208405d86391a22388c72c8e45007625640b6810d16ba2674bb6831f16d10966a27889d112a20848d9825905062fdc31b8e45303e2ca2141d81f15a5096644a91b3113a2084c08925f24922d6c56b8b470bfa39120e5c6ed289e22743ec8b3a823b00241cf8199117e0d0c330801f30ce5d740f58fc70cf204720bbc425048102a6004893109fa05dc45f86e3081a02a454080f3289e227444a88212366188c1e297eb054a060453d943107ad02a6206858f01e61484b7c809725ba2a04004839f24a65b443718717081a513c44e8895104246cc05484731176115431d84bf0cbe535c1828fc70636120409f83d70c6a128c05d8181b03e28da09fd81124be296a054c00924a61b8c1a1840d0a7a04a496a819d270e021c04280a101520db4217821d09aa088431d813f1f8e193c9248a7b07ae15bc6888a3e812f31ec04b893312b6388460d8e5d050647d4a48948308da152c6488e6705ba20ec025826b186e1e5c5b488771bd105de206892301e72a845688ac9289e292c31a80f2820b5e1421940f381764934a2340058ace06d40158005033e03cc082832f0cc258fc0bb968f07ca15220bbc00908f60414197829b0c8206d464e82e1077e08f4b3983e51a8a5b520b3c65f2c7e190426a84cf2d1e12440c04105836a0f9c3e7895681e706d41e0859c800b002401585130a1a1c5c08280f30c820a7c0b381770cc20cbcb6a963f080200140c0d66505c105de14f81b502ee0fa42a483b1244e532c8554177aea606d46c386150ae615e42e9416780125d4c14f86410e2e06d432f81cb24c21af4b43849107d20cbcb1f94f52946599437b82e105b25a3c20540f380121c5c2c781b502ce1984146818130ce03cc06780d12f1200b4041825881e70a94bf58c9d07860e5445f82eb01e60db40bb87e681e7520c079938682ef05dc39342eb8e4e198408e867b06621c24a4581778dfa38b208ec11d062a47d41b6949102ee25d2146c009054a5fac33087170bfe32741e1839512620a3416c853709aa133c073887d0c2e1244a7a9475085239742fc82dd06d90b660048cc70a7a22ec31d8304851b06d437b86151246513c5f6889d030e15b441087d911962c3c2dc8c3a82cf06d40b383e90a924f14bf54181836a23f20b3c0090e2e06d432f85ff193a0f0c1a1816707d2135c3e9862b0a6e133a0b3c1b50c2a248ca278bed113a15b44b841058056144c28681b524a60414320829f02ce1984197963f2cca0b8416f968f27ce0c5a0b3c0090056143428981050c8206d492996d109fa163c0b394dd26fe484433786730cb6532c87d81810a4214f41d583e902524b5477893c3033a4e1c0af8f23013649545c3888305d6) (q (ReplayFast.packedGroup 6 0x1e43b094550035232e3b082e48eef19b4333922e85eb0bd43bb458b857a162a45ccf690dc10dee485837b07e9224e1db87530e661b8233bc67710ed224631b93792cae0ada43ad39910e9222e1da800282bb05747fb42e585ca006a441c8170f4d21f677995a50502607243dcd8f00f1219e15e858886830f341a04851890216723b7c1e32ea503e69e2876f01f11cd63e4955d0ac6628436a860d2e661a1432d96c308f600b42fd808123ed1cae3e4863d0e265574399856331421b54212860c8d47005474146a1872a0f8a343c37504bd19d6a8989f085cb000c39a82e48ce3223c00d45198d421acc28c4575891603c432f863f0e2a1d442ba92348c5b01e44e44625800627222abc189207d07160e28ed503763b9a0e2c1c503a2405a269c4d31d5a07447a144d3838a06ec755443b8206130c21d43df83e607d41ef80f4877b5e2c4fe86b918410b6623e9563293d03c632f84d2814b0af405280f10e2a0b6438c856712061a1c53d42d98cba4aa49d9884d24e64fdc38c85670c7e0b6477540f18e3203c40528567077a1c5c22bc90311f90ef60cf886681e30af4052962d27ee1c642b38eb51dd619d40cf933f0851029622b82bd0aaa03c41de93b3251a0294911926d1e4a29d21dec0f1057a16fc1de8a830b7e18921dec5550aae151ca4e8685289e178c39540f188ae0af42aa93f701e249cc94680a5198e4f9c65b40a5a76602940408115129d03c615e855f27ee03c41f486a31dd65a3c31640f181e20af42af93f72b4e0ef433886a281e303c415e4457857a1c640cf85550aae214443393b324e60f84ad3949d08ae01ea433c3e5135248842684851833e4fdc1328cc707ca109c1f0830127665344a8584578d0a0f04b66934281e34fdc75a40a581ee03c401680a508ad19d633a8eb4909b53044a74841a12207047fe459b8cbe47f2132c59b04c9086e320821a84275dac99d82128fcf18ec9da867c8fa71f4c5518569155d1a1e3f3868689f3260cc7d8034870713e412b8382907f0f2c5d447e78ada15c45e247d38ada15c46254773867a1dca3b7c0a502dd1d3e1c2893289ef197427b982a8e4f1d3c946471ba372271a376c2010dd90af615e80048e13494cb6897088d97061c1009749109e1ec48d886ca8df70cf409e95ea8ddb0f249dc46e1876e1b82369c3b52dae1b4a370d6d70c960a7ca37973f12c6020414098f68da7479449246cba7462b7235ec2212c451a6e0c3818915111a3692994dc8d0f29d42b48a788ceb4e3c77546718c5a4f4c3be462d9eba076492246238ae609321bec18703122a42004c00906f917f600486708bbf002436944938012124a27bc00909ed175e00486e08a5b002429645d3801230322e4c00925a5171e0048d968b73002492745b3801254ba2cfc0092a210b5600482d48b3b002493045758012548a2adc009295d152600492fc8a8700249a3454180125a1229cc0092e8114de00497888a27002481d450d80125d5226cc0091f450b3e00482ce808b002402244d780122392257c0091209128e00484ae88d70024b67443380122552214c009162110960048c3c8817002477b4401801262f21ebc00919750eae004925a8747002493f40a78012029a1cec0092a810e5600496d481470024051439380124fba1c7c00912410e060048930863f0024b3342f980120be218bc0092cb104c60048130860b00241824313801214da186c0090d0d0bd6004954485d70024aa142e18012517a16ec00929e50b660049492851b00241d142838012224a124c0091115086e004921082df002431640d380121af2020c1832fb9001602089e9107e0104002855f02de28d450d821b13f6092451a8573136e0f2cb9e89d1052a195c372865f2646268cc0f80d3086e22ac45487df10d6215c17a831d315e178c8fd85c714464edc518421b946a1b9410d82498ade284210dc0090c7e122c32f932312aa496c06989c9138a195c1e79353303d05be0208005043605bc12489650ae64c8c4d180d3086e54849db828d2e7a1b9436582d9175a0a0c4e742d98ca227241e7981f0e3621a445586030bc61f7cc689456851b03cc4d586e50ca22a5a141c657152d09260028041043605bc4b280090c7e1b2c245865f12aa492c4e48657079e1b94c0189ba82df157c4f24041907e01045f58041043605bc002855f0ae60a3412493b705065cf43728539114e1fc459b97b5175d0a0e55b8a91050613a40c483cb269d0a3612480090e2e51149f782a9055600d4540819702a63caa141ca911b462b3a126c56f155509262b78bcc830306ac7474041843601040c082490dca2f1c32a88990d350926004800504360604360816f00820934372944f300e2274430886b14f6000c1a1858f16620f643f182a5162225ec252828317ce09241468be8849317242f282492f9a5baa146d77f0cf654ea141c18b046e1702126c57b178d0606002821b0082157c0c088810d3506062b986c1027e51a400486e50ade513cc0f8895108a2cac5e18cd331d22c4209fc56f14e9010610d816f000a4edc02086c10dca04fca27889523660934c0381812e7a2b146d18a8c83032cf46b78b5a827f002432f863f091612fc38b8b110c5a0aa4155944f139a22548d98bf709b101060b7821b000a157cc6a93b70b1e010409f973d0a822204c78413f8ae6) (ReplayFast.packedGroup 6 0xa5409982be852b1c2c2af89e913c2277c4f68635090a0a54a278595180d0b6616c94fe878f17949c282d986e6247a161d2f7078d0afe97b9273276619a415f93350b0e4c8c2b342bfac5a4aa4a6a82d90bf60ce432092f4826752d431d9643246a17e42fb983d0b3607bc0f894770b6a04cc1eb898305860afc93295e12d461702281c33d163913fe0c58bef01a50a76326829d02dd132e320832f30ae085416f44b1893a2c82254c53d0d4a13c4c35939c89330f441e48c04889b1d4c3954441a0f606ec81b443b87a22ec2055c31f0155105e1da947285eb0bd429a93f6880b1c3c329415582ea079c0aa8365868e0daa0a7d2d9029d0c66236951e85c309a466a417f9bba593451685711425056e18482152735041610a96ca81b70d3400140bf97ee2fb2009d13100263f846cc80bf225e1604836912d1efe2554086803902d2056c0828fab211605fc094809b2236016477f885d098e036c89185350a5e14cc89484610876214c2be86c911621db4a6f819d04c65bbc069417f83d6255a082c15b017e44bc2c0906d00263f847bf8169225a04344aa82070f6a1eec4088817020a15342a88533225213043cf93592cea233c893410582b602fc897858120da255408289b082b702fc89780131fc205e4290815b020b02fc8978581225a004c7f08f7f01b63bfcb468fab20da04344aa8169040e1eec40b817f0132044408284bf1bb653dcafb417f80263f8405f912f0b0244b47bf80db1dfe5a347d5906d021a25548158123245613f40b482070f6e4b2c0bc8e75116e035423c8497132610b2082d68f2d72125cb3e912681b741b40098fe102f2036cb4a902a81fb01e400d983f0005036e0b481a511ad02fe0098fe100a2151c15e80bf0a42148c89480131fc23154815912d08da05d42a38d991efe00e40b6812301b639d408b831700b23bfc77484c703a2526cae18785092e1e3c3b680d104c604148c398b70281036e01c80131fc23154815912d02ea450c0d480db036a082c0f280591dfe131ca4d96990f0a449c3b68263230d036e00994651fc102fe0098fe100a2151c15e8175017e077c96a40bf817e004c7f080510a8e0af406d902b1cea44b423680131fc205d42a38f7f02da048caab84fd0a0662dc27f80fd1dfe044c0f2820c81fb048c04884c703a24f5407e9693089a125c24c849f0f0a1e0cb5188030f1e1e9489497c3031e1dcc22040dba056004c7f080510a8e0af4896846d1b320c5c77f8ee9098e02540e88c9301b502fe0098fe100a2151c15e912d08da366405f8117062e016477f8ee9098e05fc815809503a2570c06d84970f0a0344082cf7f020a00e40b6910b22360b5c85d876c82ff04a404d81df033902fe0098fe100a2151c15e80bf002f04a40ef93e2802744b4009906d021a058c4aa8f7f002e422c061c2070f6a1e5c97d40179efe004c836810d018644bcaa68013226241b46cc902b002e1484295912905c20bacb4781ef0abe448c1f6910b02fe56d2170c013205641b4086816312aa3bfc26382e1040e0c643da42e1802644c400b852b225211d4290906d028e366488d836528c60e7c1cc912307da0b84a6496f90766523c88542e18962494c170436580f2067a00bc013226241b4086816312aa051c6cc88770f3a1e843cb88170f0e1fec3da82072236005c894847506ca3bfc2638d4d0afa0f3c89194df27ce0e640018079031614b21b2d64b05d65a3c088938d0c9a0b240f78003095217241b28305301a199c97c4017a1be005cb3a40c3b09e004e8968013205604948988581225e0734293846d2bca03b427e87990f3a4b2c3d287871efe62dc2028e752d7612b404c96a3018510160929143012206a4b04818f13960ab41c4834d0776446a0a6c02d080a406200bceff092e5a3a009d13100263bfc00b912d0b0244bc7bf81d70a4e11b4a614013a26244b4009912908c207847bf8121002e16040cf912f0a5657940ec911b0732448a009c1e1125e0ddc009912707fe132c0cf85af0865005e27e91311efe004c893912d0b0244bc293846d002e3bfc77481d7122221dc894879d2d46205c24b951a802f3dfc8968d9902260784235892f06ee39d433684bf2286053424b9725002d053623685270242058426d882b0f360532009c40d002662dc2c0913080273dfc0b0912d12ba36644b0801308d639d48a191310b0224dc8974013a25a25844ae84671dfe3ba426d882b104e20243c084170026075c06d4961897e0ddc2638efe92bb125c24e98391ce9256eb4782dd2c9525564aa81c11fc1255e6cc82eb211525560fe895500a20af4898495582f206d40dd92d5205504160bd81171efe2554815812322621604106912d225e06d4001816d08da0d34082814322b61e2c7f0878103ca3bfc7748f66820b13f4c5b96b9095a00b408280d092ab44c46cc846b1dfe045c89684c71dd2026cb5d9839092e3dfc903858103be44bcc5b8fe102da24de2938d6285170a2c4b9493192623c142608f069263131c8aa49258a4e3fa23a1c74311f924869ee8ab0874718f41d1490b8cc25274341490798de077455c490587d2109c18a48f3935e2a8c54397a914a5164631f848b0cbe4d6c18f82d52b45109631f97331d6e1094c504005800a1642472c431005a568a1e9c3d313e1234ebc58c208ec3000c2c185810a7a))) (q (ReplayFast.packedGroup 6 0xc55c81870c261a4cc6c41dd84e22ed40b38667143a000c55c8c1303120cf4318898b131e1b440ee82010792216c3d495eb0b5216ac0d78139026a10442078223044a02c42ed427182ce09c4502800315421a54624875327461eb43d491e910c23014a1586e115fd1a5609e86d10c5e1c741ba889b27ae215c34a98d884e3059c9638863106e10542748fb113e108464229749090a1c3c138416797062e4c10892c710b621140b342718ae213140c782930ecd08465c18b930422212c0b3d74913ba000c0b342118bc6168c5c98ddf0c621054242893f12862184410944b0942511c138810908de1ab4049895904221f043e187690ef21a3c05e883100062114c258a6e8d5b2e4c20a86311042511c24284a10212168c6ef893f1286164c686864f098a4b8c1148b9f274a1a3e27484150a1205b428242298ea618f433e421184222564114468986ea274a333cd8f0ccb19945e987130ae615bc2b587530cce26a45338aa311260dd42ff890314822ed405d8d1a8ccf1d4c0018a1501d6281a332c665143a2f4c0018ab9030e08045c9863d0e2615c462787531172617c32f92f512062c2418e85e32b1e2ed48d880bb0f5a21843ec942b056a1af4638466592421d341bf8b6d13ca33fc31e87130cba1cac27b83b7251a49cc1cc8e2d0d06198ebb591048ca7000c50e4433891610ca15fc751057d16ce31e85b30d050afe5d482bf0ca615b45384653a6d22e9a31ac6c12afa4de2316cb1b03b63aba305c0030b7e29ec53b8a5f0c1629c2070caad15922ae453780e1152517ae1c487cf1f3917a636793610a090ca66009575170105c610081852f6e0f2478e401d8cb6007203bc6c30dca0f2c19e8375111a534caed80772aee17a40b887fd110a08941f998d9021617ac194461786ea0f2410094ef18d90b7632e82dc8bd30cf41e587f32605175e34786892ab50f561c481b507aa06140cf904681cf114407345c99352217c54a44ff8b0615fc2da42dda7865d4c0c587150c82029c289405180a20b72011c02309fd162e011858a800b008c00245b58046219a2c8c023121513e601184f88afb008c3f3407b804601ea052c02301490af601182bc864b008c1924575804626422adc0230f71140e01185d684a7008c12944d9804633ea249c02327691096011855a8847008ca4e441780464b7a204c02329290cae011832a87af008cb8343a580464b221c3c0231c750da601184d881b3008c06c43638046378a00fc023003d0cde0118888861b008c48d42e180460f5a16ac02308450a3e0118c18851b008c5f741a180460682109c0232879066e01192928117008c4e6407580460a32039c023081101c6011898480df008c43940558046260a028c02312f500d60118034809f008c04540278ea2009c1d9865d0c7e1a0c33e8289009e046c9468338809f225c0278027076649cc32e863f0cfa11f434183db2ed62d2c2ac404f804656240024027804e1974c50402786865c2c32e863f004e54acba983af04c25dac109862b2bf60a3c1b4828106725664b52867c804f49cc01187150cba18fc1d2816f091a029c1a1970b004e0cd419b92c929d64e0c2c54027aed657ec1b540258b22124a011c02700e201bc1068027004a008c38c88c100aa013c028801b0a7a13542c28f251299009e013931f004e2304038806f009e0144039807500060d8ca31874e804f105c01340259182015402780512b221d4426a92730022009477588e6804f013c0288cc711cd0096460959100aa013c26a875124e60b54008c3dd0021008e4af802500460c341c3819b004e1f242b18947118201bc038820d084a23c447788e9031213a4ba297a91096213c47187d90f624a9c17097ad11c110960278051198d009e012830d00460e1c0cd806f00e2083438988c1004e01d43a987c9272a10c465084252b750e1e460800303160e1c285441780a2013c0f94387809e01bc0388073061a01d41b1805103e6230402a80510ec10c36460830d1b1e000a186c30d076a062c55880250046067420b430da63e0c3403888c100de0834011958323ee56fa1a9c46d25c50c36213806f00461d4c39580cb263e01cc0388387118201bc106804f00a238b466385dc85c30a6c1978661267905960b282e085ab01c4037820c85871954641406d8c6e01b44e44295a9f24fc428b853b0db622ea13fc57b0ae2321a073c6f50cca4974a1697d104fe11f42a9808b2506135426796f101ce044c08a86172a1653ac1f4891c851f17bc3314133ab2215d43a893b32bc1008615f802102661d44991848b0cd21c54c52874926b64bdc144947705aa5782099c0210cd21c54941869f0d5e1ab4379828f2ab21d3431e874907ba158497a813300f227a42f189eb13ce27944f084e917150a3e14787e125061bcc03c89ee851f1c6414a82bf0fc20a3c31642bf8ea253da147c719052a59c459896710e320a543f08b27051e2cb4a1488952c8e0f14be989c8851f59c43609647078a2464379871509fa13c4598944f113a226c44a88a110d61fa442b884523be1d941c682bf061a0cec601838b0fde0a3c2ce8ad2857f591c1e289170de6140c58e838b06ea55cc30483f307ea0afc1a9810b04da2cd465385e917a90afea16957b0bc6151c383429585d21f8438a875127664aac93992f70d3e1abc356888f0586) (q (ReplayFast.packedGroup 6 0x36f423485010a95066e0c680171a3e048c01d8db3007a16642cb8593100e09ec6de85331b6e013422f8757083202540488497197e23e464a418d80be01f66df857f1b9100ee01d805b9b7e160c6e4403b80fa347c66f803b1b0a350402d8791127a0fc41a6837f1b35016e02d8db90b2e205402f93f70a4214cc9ac8db680fb016c00b94e900bd016e6dc805b1b7a11b40da803b1b0a043c03e81e703ca36bc65f82ef098e324c6a6407d8b6a016e03e8d1f00b6337a03ec1b51b7200ec6c2859702524eec85a81eb299e36bc2908cbf1b6e0bbc9ac953f00f9016e0c68d41007636140cd809500b5066e091818d1a82069401c81b5007636146dc810f00ae16642cb81cf24561ed427e8755009a101c6db418d836a36e401d8d850b32165c2ca801703ce079468f8daf197e397c1778047012a36dc6a694cf0f06047c3ab80658072337a02dccbf03e20fbc6d7403b80b600ec02fc2bd1b7d00ee02d8d41327e366c6dc80570b32165c0bc84790076371414492a3033632fc08c8047192a00dc047805f216a056408f8cdf193a063427e855880bf165c29085331b6e416ca9f9358807705e408680570b32165c13b846f00763574140804f1bda046465f8c95008e00dca8f808f00be236c3aa403b84ee00ec02f90b51a3e337c17194c711fd016ec9f8d9b0b2a164c1a88dbd08f20c3403880651b8a172c1408d731aba016c9fb81e703ca337c6d78cbf069e0bc4a6d405b8076165402d805f00c220621a8c11b02ea64fc6cd8355009e0a241a8435588f60d4637e8dc484f711a413d42e38b32164c1a7822c85bf0a240cd427b8b2e164c280841a839f0434103406584f601c202fc5331b6e013402b805b08ca4af202dc5970b2a14842998db708ca10fa02bc0571a8205a466f405780ae005c680816119bd015e02b8d9b02d6337a02bcd1f19be0dfc0b08d0102da36f4091805f00b6015c0328c8b0b32165c2c9834d03160bd40da81e703ca36bc65f80950eae1d6c3c187c7039e598411682e91ae652f46ae42999b7a16146e442979fde075c786422583ae3c0a111d7433001031e195829b0c9a0b8c16f80c70472013a05bc0b718e108461c083e483ff365432480c9091e00b408c82d1278217f42b284b3248e10c20a7c46d0a4e053a0d6c1ad145d0776a2087ed117106ce33483aa835b001451640e1865e0a6cc194005800a27c4001819f0d72024c07083bf1a4640fc27f8903035a3d1a070c00513e2000c0cf86b90126158c3a9872b0cbe198407083e70f9e411209cc6e707a65282002c9f10126168c00281390ac61d4c395860d0e6a4d4447297328273168c04980052dfe0f0c09c8f97035b000c05b813d0359001638b8093053e0e4c15680b70006168c6ef8497112604e45fc8005035b29bc2b88b8c800b18bc38e889f0f5e226c41984e9027a4e9c28384130a8e00140fe81b3035a0244a1f8fac8273000c09c4167adae090a09cc2450ae2139a09ac4a7314102f61f582b6816f2e4c05b8c13143a000c30b8ab8816f02dc5c98093017a1c5c3338c75161219ac65a840d0bc615c4627863f312e515c2cf98a4817b1c5c049829f143a000c55c85710726313a05bc6531571024e5ed8019816e1054274801902ce024c4fe80031f620ef4bd08830812702dc20a84850422059c14f80bd109621243b18833113e024c6318135146902f610880b7090a13a40ee81672e9202f409c8157800627c209cc29f082a18c44d48fb1274e20d45688135876e192c9ae40bd8bc6168c0da818702fe1aaca169702816f13a400c821102ce301438b829f140a000c5508187016e15c42ae8851185902de42787b1274500660ee8167026a169c09c8831003230d4502809389d23ec200cc139106220740ee81350b4e059c11282230b4a00ec19e8211055a1b44242801909d2511c7d8868f0a0a1284084847111be1da49659609017a024cb574019890a263c50e8003288e02dc55c84a1016211bc63687f70ec661642b884ed09de25f400c413997b6059c09c88452f2e27c209cd1df108a30d450291d10c1e5fd209ac1570c1e04d44228139186a5fd45024139826a055c3018167067a0774368813917b506363ac96108273164c38784e9082a1dc437c85e8826b055c14b82990c06059c19e81dd0da2216c3d487e506ae16b4679944b0822103c50e898f0006062455c835506a204e409a82770eaa07fc3ae415782ce07740ab84e909d62ed46358485143a000c8e88ab90fee1d8c0c698ce82af059c19e86d10b261c3c26281570ee113160b3885b06ae512c50e98590ff247421abc7e5067a30d44d38a0482af059c8ef91d1140a059c8ef91d1108a07742c9870f090a18c43b38a1d082a512c4a4973b01be218c23885251046128408484c502ad08465e0835717b607740b384e523ce16a446f82108b5309d413b87eb13f9084655e8863106e142409b86d10d1e18c4242841510461284274822701be11c44a480b91282024401b885b23ce164ca8f806b0f4620bc10884e089cb059c5ed84e5138d0d5e4f8800302ce0d5c2728b090cce2ae405d8c75030e080461544e58006479c3658a4a86af1b4461a8aff154204f411393a30f561fa41ba83568497092c3e8876a831b15c40c68c4f0aba1394138c0e72af507760b386d104e22ed431881dd18ea1c7444d8857143a) (ReplayFast.packedGroup 6 0x1f6034807c816301ac7fc8f97024205840a0878b015f1e5caf6406f80d201acae8406980d63fe47cb81610162421c02e80af018601a4037917880d302c48be877d016a01a4057908700ba01ac7fc8f9702420584260852b21be052c78a879d2d1e205c8ff406f81624c043be80b508ea03044898119034201bc86640c1816a004c133827504da43bc8c28105219902d6058908700ba01ac7fc8f9702c200e402480b51e2a45f40608f92816b02d48be80c1815e02c4843805d00d63fe47cb816108c2119c8bc917507fe030c058877d2cde460a05ac0af0162421c02e806b1ff23e5c0b08039009248cc3ae877d260202343cb964b000607bc43b93c30a4201e2057c0b1210e01ac0e08ff8811f4cfc25a408d9b9a0bac3be406b80d602342c5406b811e01ac046908702f2030406681591f2e047c02e922a811f02d48c084fd080e0234843805d016a460406680c1011e45e48be8461015e10f410340cd80d6023484381b50376593c82040c180d6023485a9300816b0234c27406b8a42023c046908722fa163c08685330a9a45e402684611f2e00e40b480c1279601ac24b881b0169030604690871f2e05a42c7853322f215442a6817922fa1484131804f019a03a4060980b038e06ec6f6916f2082004c24d8273228103a6046858f29d24c02066c08d210e3e5c0b4858f0a6645e42a6917d0a4206d406093010efa07b408c902481831184047808d210e073c97287b5092e204405ac79f2d3a45d41fd9736815f023484381691f2d023e04684bf22fa163c26080ae811b02c48c0917d08da3e5c0b6808d011e3c5408184c7016a06d40ef80032082460c1a68123238e570ca4d84970f0a519c3c794272e72050a047c08d1f2e373418b808e816b02347cb8175041a045c047d1c7011d023605880b50a4246048be846d1f2e005c82081232aae601427e85871b9a02347468317095a3c54b5181d1019a26a2046c0b1016a14848c0917d08da3e5c00b90410246555cc0284fd02120304b4f84972d4645e426080cd011a20ac27040cda2fa45e426081e509aa278a060c0172082024405a8f9702461de43ba87a3011a06d40f3818f22de6264859408d816246047cb816d002e41043c797c3011a327a05ad46518aa02c40f2904123023c540da917d08da040c2638c93293502c62c09182815f114c8bc408f802e4102046d48b0102481a006d14104de0034866407d857a460a037c26f22810176086917c801b45046e6826904e609dc877911b00fa4612000d17d1d1a04240bd811b000246141458363061a45e48ba9181093a261a000c80b22fa3a34084806f050e0004866808d23025144a458ff880033a348be806f00021dec3c3917d1d1a0424037817b22f2017423c9175093a3e5cb62800c80bb45e47cb91810f0e45f47468109006e05ec0b682fb04aa43bc10a922d22de0174006d041001a023a02ec77b0f0e3a348e3805d0ba20ab457e8f14811f44140da81e12d263c52006c4bf09860ddc78a400190161dec0848f9708ba11d4239918122ea60140b6849d0002107433f80c10b4600341569629243e09ac877408d88ba11d423c917922ea0ff424e97e480fb61ec1b282ce80cb16c4623406193da27c44dd865101d1017e10b82c5188d016e019817680af13c414a403b80ca00ea01ec6f50ab100ee6dc805b1a82043402f8dbd007a36cc01d8d0100ae165c03e8c95011a337c09081ab2456081c27e87b50f6e1eec40887970f82205c7a495d71b6e1484030408d8076340402d81c11a8101f6046807d007a36cc0888e571b7d01861ff93a12d4612fc24b92e52fc201a46e294d92d66018203ec05b1a8236e401d8d01197e06f466f812100fa023c64a8dbf00be36f46dc803d1b6600ec680850f095a5a8c6db852b015d023602d8d411b7200ec6808d1f024a06dc0468cbf012a01f2046cd1f016202340488c95022200f405a8db28163016c6a0803b1a0206dc0928db9007a36cc02480570b32165c3ab87b7016232540888099016b5ae46df40b1834e073a057c5970b2a051202fc05f00b6350203ec103007a36cc01d8d010092015c2cc85970eae01f43cc84bf0986052c6db8521274101f62cc859726ed017e2a381fd00bd00f601e807d1b7a09ec66f40619b360b8c6ae403d8162337c01e880f00c2350405788050f2e00ec97d8d00815f00ec680804900ae06dc0de81bf1a3e32fc6d785e71b0a042c035826704ea09b46b98dc502b63572030c0b1015e01846de850119bd0186402803d0076340402485990b2e01840898117197e325404787550242337a030cdb902fa02c44028811007a00ec6808061032a36da030c80f101a00ec680804900ae165423a80cd04c601ac0878d8523da0a046b980611ab902c62338db8815f203c3ca88071052201401e803b1a0201242cc859719be048405a93df0eaa0d34001818d1a3e066c64a808f016202bc65f8377097e136c6dc419b901e1e5401d8d0119be02d42cb803d100a01242cc81210eaa4f7c1a68003031a347c02b8c8b08d60d6c65f91f902f6366c1a78d5d059a3614139810100d5063666f803b1916060c0d48095192a4bcc65f403b99be063400b8d1f007636cc01e85990b2e048c0cd81e5197e011c04a8755100a09ec14c419b831a00ec6d980570b2a5194290819b102620f4a018db70a66))))) (q (q (q (ReplayFast.packedGroup 6 0x53e00a9198829b5584342404d81ee197c141404b809a012c87b401989fa00620a5c6610995051e0a3892482931c5427b41458e6e138a0a0cb1b2ed104ce35a8424823f014470941198d9e1a3a008c88f002102ae05380aa82230f44528410d80a24d9a085c519055d041e2a48538820b028426b406780ce469a074d3c10b8d030e1868586816345247d09195231246348c881730a020ff449a40afa32a3ff48c88f8d208d02662b98b7a80d707640ed8ec280d3615c9e0831480a301a4057805105d634c46ea87170e2a074c910405180d2592c06182d1016201bc08280511aa20fbc6c9405180d202bc088806b00d2592c0618003016202bc08293c329c60264b47815102a6014408386bb01d2022a028d4e30d5e1bcc00a80e90cc20142083c0690186000c05880af2c9601bc168818b01a60d6448e4105816201bc0578e1a81d35afc2248385260d02c605880af03ea01a4b2580c305a20824074838504fa0c42074c0690222026400180af018601ac074938d06d903a635786bb051a031c2a240b1815e01a4b25800327860444afb80e9016201aa074c0af03ea01a4b2580c305925a3c32681111baa0c1407440c787fe0532061c0690186370c17540c380d2592c05794711d6e030c08280c70e2a00546ea410580d23adc06195f700de592c057947102221334334801501d301ac29e80cd8b0a4662063d68f2bee122cb25864d0132044414e929526d601ac1ff80cd09f1030e33080692d1e592c057811100de030c3138209018d030eb25968f0c9a000c061809912b6014424680cd80060d1c1c3836b04724fb2063c0030c9a031c909823100d5030e9df82fd2d7d02c6b238014815f01a4b25968f01320444066800303d207c4ba980c307c601a406681e91d6e01a405880cd03d25a3c0f880e9060e0c04184964b055a4e3408280af1fa2069479f40af80060d34057906b2132429482b8467021e0d840b08f60815f0694001834d015e51ec7b540af8f7e1e5c0574105a15e435c7ed905f21ea43e4136810b0092058c8e9879d015f02bc29088dc81d301a406681e9261d033690182ea810b10e404240b180d20264088968f1a620bac0f481f10162030e09983de816301a469882eb03d2405c0f88fbf02c60124b2580032ea606d4b4783e323ae0c24183902922564084b5f904904a6412c133811f23a602bc3ce9652815f02c405740c18a9a12a205ac403223d02c644782e4815f004417240ad8d521acc29f408f8f2e0c62046c47d1bc902161be8ac680fb39ac0d48f7480d7000c042940500f101a6650806f00d2044c724806b1c563cfc01b8125114616143968cdb011a083490392d12e3a0d74293810908da33540b2826f04ee09cc7ba8f6b1f6601f4ba5408d994201bc0898e49114616140f4808d194201bc0898e4900d201ac71585850e5a336c79f8125036a05243ce88170f2e0124104835d021211b4a8f8263230e1ef47d2406b9c9232840378069035216143968e3d00d6023c0da8003069a149c33b84fd0a024c7423996a307fe5704322818b09b21374b17823b051a0db2047c069035232840378e3d00d6044c72485850e5a05b4b93835d039a053c27e8501263a023cb51406b80d206a474e8ca10226392497885850e5a051cb4d879d0f422054421806b03d2023629e8085800601e4172877f2ea6223c49d406b8e5a06a474e8529028e118c0b68ca12e4e152c29e835d09fa14040e684c126b24c7455283fb121210b2034cca1022639347a78085041a07947df806900d61cb2042cca11c9a02bc0bd971d114602b4042808c815f32840be872d02ea149c7df4085810a09cc134826f04ee40a4810901d20a601f648a807c815b0424825408d82be32840ba8fbf1e9e3934090817d0e5a00dc66a846d209501f616582192ed6142c6054069815a328408981b503d2000c7348209015a0d3497d87990f1a54cc98e879d114606a403e80692e3901f61f5902905be1bf4829406986be0d8c80e905328a2041c034406f82260794c80406b8b0a3922034d5fb2051018e0da80031e960eea02ec47d03410036a47820c80030004006805d210d0036000800d1e2a040c8be400d8002018c07d8069230201ac7fc8dcd001a11ac04c82eb208206d4ae891832d726014672400d80023a34084917c800301bc03e8069230201ac7fc8f9702420584058800d016a098c000854b2bca20f43c68143069a0234ac98b18811b06d4057808c800302d4131800d00fa02c4060882b00d246040358ff91f2e048427e98052306030c076879d057a05ec8be80cd1e2a044c000918703c21d82066c06923023e5c0358ff91222546cc5d917880033734a8b82eb230a000413a8012818701ac0da80af011a2c62057c06b015e3fe205ac00d016201a48c0806b1ff23e5c0908161007201243ae8797230603b415e80afafde07340ec811320824e0c8b7400d816201ac7fc8f97024200e48a0874500d246040358ff91f2e058400698050a9602bc41d40b180d24604236917c80fb01a48c0806b1ff23e5c03e917901621e6ca7040b1905645f4034918100fa45e423184c109c101f603491811f2e01bc0589183300a13f40358ff92d46125c256917d1d1a11b403e80b5208203043bc882b10ca136c78a84bf06ed03060358ff91f2e1e6caf640b582420734b6292c301d9) (q (ReplayFast.packedGroup 6 0x84c11188810ad61784545842914ad088e001886c8427000c3728737276e084c5368acf06ea1b1c32889a3086e4e4c2f185e528ae2b2c1c7842b0e2e182a109c48b00062204a2785e1042629842148a4c842722843b2889b10ae1b941ba91bb31b2151c2f185b503fa574c1fc41bf806e519c08141b387c21d22006c17b001905ce48184ff1a59048600189d2821f05d40b981be8207084c0ba85831c7e05f410985831d4e084c2c18ea30366049429380ed0f3a205408782130b06004c104815f08da456c7178501024232ac74d84ab020612942578e14821f084c0be810f0b063a9a087c223021e084c0d9817502f6057c23685831c7e38bc7408049024a00e4139852726e5088e10985831d45036e33b80db21b1084e10481b313523a840c1811f02ea38f40af81038206131c3e241b3839a06cc0dfc1751c7906ce0ba81cd02e7160c71f4167a5d251dc18086410801048627e80871c5e140474d96a3085a3a7c1fd968281f7000c3458b710d6e1772062c00327ce067c9508708806f00dc06281b300060834089972725a2084c006910503fa407c342847f30be34643e4863d0bf616449ca91e50ac603ec090816702e60f9c9f3946f037e061c2b98e43311a30b20dfcb4d1606317cc128b8882e71b5431e901f08fe3464001817325425c34384825b2b3a408ca6581be82e7067c3e78f0303a240ba0b3c6d5126248bc22a96230066494c11f83b707ce1f3c78b84c71e05048636a8003024224c491784552c4600cc9298279047e408c1db83e71c12293452e8a552aea2c9a090ca5302ce2ab207dd85f000603ec541812114a6059e4a28a648243000c2b7920c81f7617c07d857b06ea15c45cd40fb81f60dd45c640fb86ea15cc5c44037818a000c106972725a2084c00691050226004c090803722ca3e2c000915f1e163a042c0906707865fc48b182ad2292131c23682ef0446235424e861104ea09b48a9916730f6431a01bc1210226059c00980012fe200dc1f58f1a806f004c01b83eb232100de00982730226016426383eb1f4205ac01b919908da16048ca4037806e03ec971416780260004bf883eb1d2d0486089868b04aa04840e88eb903523852090c01304e652c4089805901f63d4c76b803902d639242c0905101bb131c1a940c58006160c2c2820d022603ecb9392d10426003488280c50cb2037400b825281bb000c882800d2e4e4b44109820d01f6044c2c28583018a196409080170a42098c0b385dd1f12457473f910710ee1e743c38f09098e0bbc06e41679fd63f7c71e8ec72006401c0b3827305de05ca090c0032876094c090826383b60764763412184aa3e248ae8f091cfe45847f584c72d26048429391d501d9095600185dc84a747847cf8ffb2326451c78c918f1e72448401c812103ae149c236827326e5031600185830b0a06cc106811301f65c9c9688213001a4414129810d2e3a5d2c0b3827316d6160c1ae85850e5a1354b2e9781018a5474236811f008e389497140c58e5a11b408f80470a42015cb518e25263a2da425880c484a7000c2c1858502264f4c169913f01f6059c710911722f63c4c8bf8273008e0d4a0d9c7510365092e76a81d71f7d08be9d992f7240906ce0019727220a4b440ced3b3129d05ce23684c711a9059e0b9816b1f5d03162808e2a801b000c006406983ae3c62022c069008a06741ec81e902ce079cba981b52dba16042c280c5297a08ba0b3c29f008a06740f383a900d25d4c00183dd064a376a085cb7109aa24c45e340c582f62292022c29f00d20ebc1a5952b033a01142138368808b08d408b819d053e01a41d786a7041a05f4062858328de011435d97270196159c016851b085e109c91f40c5853e01a41d786bb0d5e0d2c9f18235022e08340be853f2e4e4b4438b82eb240e5d4ca959277018a090cb6c864d086a3cdc12540c5853e01a41d782350e2e045c1a5819d2a56191c06284270a71031606282d480d3067411a81172bde078c106817d02160fa4c1c871708d60a7cb3c94ad126600042c180692e661ddc29e864d086623f2034c11700d2059ca5191f4821706740f182350002160c08b820d02fa52b449998390c9a57bc14f8717013606cc39f873d0946042c28986a504970894b8d82478fa62f4a112c5dd16d615c45b8419d846a045c14f871728e24f0c9e8809b08d659e41a58eb11cde067400189c9044a17c2118c4210abe1472112c23528e21c5c2358117053e59e475893c301364f441a5819d00062724737858310dd059e968816684333f8c0eb8f00842f27ac4f789e50e4a2782107c63f096d07fe30a88b315a106de499819e800f145c0be8007220a32c4941854d036e190491a88fc800f1f2465880030316001c00d98e500f106de28b817d196213f42a685551c0607fc107818b28ce14742a090bf2306392427a91a3036e4f9c050879327ea2a820ffc7c903fd083e87197330e8507fe1e191828127024c62141cf844a3f920dfcf251dea2caa0dbcbb70af215ac54c41ab841e092a00ccac900322b320d3c07d20410696b9b858683371024c214195911601e20c6c0a50b1905de45196b11d6d059622880e709aa14f403782bc82c70f1400f40258c7e00920adc44d048e4d440ff4159921a000c3328bd30d36636a0a8c37514d50346b9a80d130561a1404180810929) (ReplayFast.packedGroup 6 0x4e5408880d3018a190ca1998a3069a158c08a988715f22bfc52583c923d25ea410087fd15b2198494e8682822b1d4c32180c528660ef408880d3022a047608e8c210dda2b2208ec4e92e8a03ec4278a930f62641a08ac753272a190c0629433077a044406985630daa4d545508c051882126414991e91a6620043ea8c2d0fee617c97a865f0ec60c74ac797f50b821804beb411181a61d4c06286432866628c9ca856326aa2ed45e98111182603ec584411195ca55bc242870f01f62eb41488b270ae615ac3308a89181e1a0c33e956d0666124a07dc711023a0c74327868281a71d4c06286432866628c9ca856326aa034c50e8bb513ee2f4c4df83cb2ade52ac50c40d38ea60314321943331464e5436a871301f626a48138111139226ec1f1832105925dac09c820b022a162c92b81f90a5e14d40694139a3860ce2072c7530e262f94ab380e51f2a58b2088c753018a03ec4d4864328661b54389956f0cc219f42fc85f70cc2132426c85910b1655b40bc86f70a1a475a07dc753018a190ca1998a3272a158c07d89fd01aa281207dc753272a158c06298a30c8650cc07d8573140503ee0da8753028a190c3898573138627e4ab78639052628a432894b70096608424089c9141603c417c985e81ab1c6c51640c581f603543a986d5018a274c10989c9079e195c36389450e461a1a07fcbd32aea27e2062c7530daa4e54321856326aa4794062800301f60354109811107ce02648f2837509a20034c0a40998006297c1ea809881f703543a993950ac6479432183b701fe000c07d801900261a0c33081390ae62b6c1908b22827328e41908a4c81f704e40018753272a47941db93550cce158c09e815102ae064490680fa83231d4c9aa93950cce04f48f283b70ac61b5432181b106ea06fc7c584df0b15055e3a991e5076e4e542b186430176291400c856f246a28fa0a8c75326aa4e54333813d02721b54321856323ca03141db82010ae6054405d857b02ad05460a88f4328ce385a0abc75323ca0edc9ca856316060064c2f4151800606fc269830f1c3104e60018753272a4d54333856302722dfc54c813d06ea08047c5800d1ec904e63a9939523ca158c321813900324a1209cc75323ca0edc9ca85630c8600642b7923500262bec1908b4281ff27a407f81278ae626a207fc75323ca0edc07f856b0ade043e4e080eb137903fe3a9939523ca0edc4e993550ac61b54c12856b0ade27241d183d9203e558c19985f7047e5cacab685c110fa282207dcf8b049e38ba06ac0d50ea64d54a4493950ac61b54321956f01f6084c07f8bd31736308451684bb16bd03fe07f8003024228744fe8a33139213a42ca813881ff067c1de83e701fe28745da8b93120e31cc6098b51157212143d485eb067a08040d79043093e1fd207fc0ff13a61cec5be40ff86ea03fc4fe8a052f7226a207fc13d1e8a58bc992800d057903ee3a993950ac61b548f293550c86199c1db8add162e271c0ab8375018a04f407d8a4a81ab1d4c9ca91e50ac61b549aa8643055a0eec333815716ee0dd45f682ad0e1227c409e80d5154203ee0c397472eea3d1206ac0bb281606c2058d8532ae2095c227404b8dca492445387f107160cfc4008127275622ac3ef94b92c8a22142eb837b0faa1814190948110fe1cc404a837901fe06e410387b50f6e1e043d187c129360644c1087d701aa18cc11682b480330ed400183b70e265cd402592d12e4e003433180710c7a0e8c91c972b02a21ca4393866701f6000c08d92d12e4e01c4b9586630cc219f401b81752b620034b9a93e70e121a340d583050a7a02c400c819503b20f4408780050b99006646c80188357198426a8cd106350546c0b8158809718f41db9735076a000c91c86672fee444436b804b0e520af438485472612087c90681511bc20dd4531404b8c7a48e433383b72e6a0ed400187132fee1b5c39482bd2da24f9c1cf8709121e5b8cb559245038e2bf49b795d9060a42a49848e631eca4164831804b05d2424c10f813b04d206aa166c3d10c3509fe2b8857309cd0936126827f18ba188c632424d958e093456842c989fe004a162c3b300010abe45c86d285430a84b4e4181a11206047cc429d8e0a1c7214cc53507010a560ec81c71fa907067f281c120e10a3600a92448517005ca74858a84670d14119836e850f000c3444147828e3fa42918fe68387419489a83ef21fd06f68f181bd03850a060e681d11d8d09ee1a18b3e84f304a4a2e814084ef07047184185830a062453d426f811614ea055c66d015509ae6118c71173a0f240c286fa84cf308c6388c4303125ea4274985916c2212c42795a70fb21ec495397ad15d506565f389eb04ce2fc41358bf32b2224845ef81950ada29f2135c26717e21d4c2b7826b179229f400180eb10f5099e137959117e615cc2b785e114fa2f245998267003d09be38c8bdf0ada15a453e8671179109ae2b98be684cf2fcc37286c113d6099c5d5888117cd099e1ec98071665039e22880e72b3e135429e95370b69096e45d8393245d016e02d803484ab08dc01a425384a656c202dc05b2821094e1438d48847f19843a9857c84470f0400042138c7a1cbcad383ba805700ac4f8413f827e084c32f844c842704fc2b180030f921d4c0ac856f2ff2299209fc213000604fa109c0030916))) (q (ReplayFast.packedGroup 6 0x6602e89e101321f241db8005001e03143a9801880bb02643e483b7000a003c062875300ba006600185730ade0064c2f85c880bb02641db8005001e03144e9805d15d660942b9856f0ad627244d48a0d14420f6400f405d801e1f244e980990cce12141db80050c62105402e884b10922184410883319d2471496384a1288e046445a846f0bda04242b792e280bb003c3e489d30132199c1db80050ea615ac2b785731352043c2b989a90ade5d2420a8631090a13a41138abd1292037c43180b90166208c41b84a10a1211b409b84e11106018a002c00f013203143a9805d000a158415d4005800a06b40018acd040209aa02ec00f013203143a987c9000a02dc0d68b9d000622e4566818727461ea408888452e92024a025c00f0006026409f8a84801f1d4c48698a30316026406280d301aa18f46c7872f001e409c02586610cfa1a0c02e82bd00be548202ec3310666160402e847d00f605e41b6952523ad012e3a9800f204e628c6c780d501a624342b0818b0132272434c80e50ade195c4fa89bd0526012a007c753031618f43978d8f01aa034c4868099018a01e400782bd00be15bc068405faada198433e868308460cc400e84770a7a42ac0f3806f2bf60db410e805f063503460698753121a003c15e820b0c7a628cc4880c501a2363c06a81b50d322f941f191911d2e4654236810909c2209c3c096931e360ddc8789406801f1d4c069890d1b1e01e4ab6863d03161cbc06a85810aa201ec34c80eb013203546c7875301a6243403c956d0c7a154403d9891018a1584b7185810a42628c0688713022a42a400780fb20c215bc23383fd054104560c584070a6204c41f186dc81f73ea485040eb876a61d41dc83e3124d03564f880d30ea624342b098913146026406280d501d6121431e8d8f04ce034403c8af9182616f4ab680bb09d2207c4a588551066178c49486852bf63a02075c0d50ea66244ac48c0481ab1d4cc488bc101321d4cc51863d01f62bc2069c0990ea624342b082af3122628c062863d01a6049c06a8573147a2a3c7ee8a85151202eca18894b104a178c3ed867d25ea15bcbc6866114a5035604c8753312224342b098a30c7a034c0938713079615cc06a856f022a2ed40758a94822b03ecbcb8a4081ab02640c4884f0ec64a9c45692ee81a71d4c4868561055e6244c5180d3135227f450280d51439034e3a998a3121a158404c82af0c7a6244062826701a62c2457f8a4b15f25ea48f48ad910b6198494892c681a702643a9890d0ac20abc1de863d31221c4c0698c05176a2a8414983c91a7e34cc3fb8c2d0ec603aec2f865f2fea120420580f081a703ec08e8c1281331d4c069809901d62434c48856117a60abc31e8115162e28b462088d3023904563a980eb0c7a0264c4880c501a60abc4f482cd01a2067c1f2940681d7026406980c50ea61f245e9811101d6045400040eb81d628b2088c7c90ea61c4c08841158dca18f43a983bb027a04545758a27304a04845ac413d877618f43a989d715b629a4100873116460486330844d00321a0a08acae906ea1b94c12954b10b2178c33e865b0cc22d6a088c7330ac61cd40ad860c81d732045cd8c4123ce2c5a04cc7532b4e1d4ca13864b24722f4c06988b9055a03ac1f38111027a0264c43411187ce067c7a983bd059a3e82075c0eb1459030e2c6901f0186558a07fd77d229d034e5f680d31b1e000c4f440d381a6000c3e480eb81fe275a069c0d30caa195c328864f0ea6243431e868313d201e45f4956d003a05942118b4c81a71d4c075890d0ac22f4cc4898a3069a034c1e581b5018a1b943629249115622a445388af10c220cc42b87f10eca18f406881110dfe151c15e81fd07ee0c74341865b0cc20454149873113922d644958b4482231b143a985e30152558c3428d19063a0fdc1f988c50dfa044408acaeb31264df45894111852620041c594252ec103ae06987c917a655d409040d381a6000c4fc40d3818a1d4c48698a3312215844fc8af717fe02ec5e98c1d082a1d4c31e80d11d36606c21a9351029903163a98643018a50cc0888ba9022a1d4c32180c5286603ac5928753272a051432186610e260314c5185630a6e50cc075819f01a60f943a99406828b1d4c32180c5286603ac0cf81150222034cc51856f028a617c2ff86630dad05162b98a8681d704543a993952ade190c062943302222eb438680d33146158c03c956d028a03ac593856f07222bcc1488bfa8223054408a87532ade044406980c50c8650ccc5183cb02ae13a40c48847114e15cc0b8807901d606462b78ae282e3497c523415782a20314c518ae882a3045438687532ade034c06286432866054407d815700f255b40a28b3101d62fa42418bc682af03ec149819102ae19440b88ac483230c7419086830cc20f9c1ea8a5882af0a4cc144151822a1d4c9ca811101a60314c51834d0ac62ee41e582930ea64e54ab785630b4613a40c4856b1a7e5f4c6998847176e1fdc3ea87dd114e1d8c2b997f50c021204303815102ae497c54e41578ea64e542b1956d028a2d0c9f08be482a30f2c14983210d2248ec15c82b72d264accb1841158ea64e542b18bc10ea6034c32180c52866045403c956d028a628c578956f02a203ec5f6415198422eb42028b26828b190c3a98661047e0ccc34141158ea6) (q (ReplayFast.packedGroup 6 0xe64000402596ae0f743a886f300e2063409086f10ea22d5c1ed83dd0de601c40c687150e8202040258025017244742c593f7024e00041cc80eb0ada043c05d810881032d5c1ee87510de601c40c6858b07b61bc40408b5707ba1bcc3a880710b164fdc0008399198e02e2040d2ed01ee0204426407196ae0f741ed87410ea2049c37886f30d5e5194968972702164fb40388399125e166c22c8f25028e2cfc5b5410b96ae0f7437983db0e821d4409386f125a25c9c03893ed28ca13240b386630b365d4c22c81470bba15b4085407180e21322093c751251a1bcc3a881a507ba06b438a87410de2049c573864101f2086c8d78f25178906b638a86f30de21d440d2874107ba049c573804b8c8256e4141804a834b1d4409386f30d5e1bbc5bc81ad034a06bc56a8a43275e2c020d7c7510de64f0c1bf845b229106b653c83cd165d06960cd937f0761049e37981730ea233fc53c812713ce2cbc3608201068105ce3a8928c82d702dc0004161a6f20c8498240e78e2e18fc219817281a3034407340d58a8e097a05ec2930c6e02f44a9406783b23b3a02cc76f2785015e801896f1ffd001e72480571c9221e408b80cb005200b48c1946705ae3654009968f000e13ec82a8fb501aa3cb4868810104da019c8d6816100b211742348d53234101667da91ad02da00e4b478f2d00b21d749ed8781302e526cb518f2082c30d341a7800d22c9019e72491831b2a004c43c946705ae045c065800721a209b4b478f2d02023ed401c80d520aa00a401680592e6e46ac8d084671eda1e143b6816102d64024ae49164800f392443c8117019600a4016918328ce0b6cb478d95000e161c23c926b0a220cdcb1792591196455c243405780ce153402b40678a4221e408b80cb005a460ca3382d71b2a004cb478059034a0c2c8d08fb501aa3cb4868810104da06b48048067235a605c234984880cf4154290853300ce46aa0d6c87702c21e748e991aa83573f040eb8ed683370a949e2419187ca10a41f44005800a2f620bcc005049905c600281fe82cb001410b4085800a02120b1c0052a11006e002801a82b70014abf4159800a4b120abc005260d054600292e0829b001496e4149800a5fc20a2c005120104fe00298f4827b0014bf54137800a0f02093c00517c5048600289ee823b001459b4119800a2f3208ac00517f104460028a90821f001461f4109800a2c5207dc0050acd03ae8ec81bb04ed039600283be81bf37f48c940c9800a159c2a682bc813b001406482d1013a4b8206ad05503a23cb2069c6f30ea2482a062c47f013a266205cc005150102de00283c2814f19cc33c80a68083001427e80a3016e153405c84ff057a157c4388089000207f4a338895078630e48d988bf008227a44e489ed0ade15cc92f89e302c626a2020c34d10e2227c3d78895236630e4290804124be0f141e880c514e62ee4594856f003e2eca062c0bb28d646c47518ea702da048c23695c480832cd45f48bbd0ae646c40208a7e8173028c05b84f10a9a0314069856f0ae602e453a40d38c6e29ec2bd87890d824c52062c0b70a9a0314001818b27e103162a689e90ade278c05cd6fb00ad02de00287371246006c35840a3816e2bc405c80c50ca219545768ae301460346138925d08a20e0a062c0b715e20314051c0a315cd031600280b9016e2bc45778ae90d821b940628ae10ade4d7c5718895236649242b983c5003e28ea062c005016e2bc43728aef15d202e431f889915be10cc0c840b9800a02dc5788aef0bc22b4a05bc0b316f228ec57495910ada2b9a059c7510111028e2b58ae8813735d43404099806e154c41640938aa21114c6581e50a7902260028222810f197c3a895a70365020e00283bf000101e604d82e729060e92005d06503860fb4005407787ca386a03ad221079210ea031c65b009e17d40cd405f83164f0c03a975280bb2ef4a168bb2803306f47e28edb03aa41c2002c0052b22018c04480870106017400c80050ea618f432e92730d0608a423e8973057a0834af794f700be509c19c4063800a1d4c03186692d0201dc2d9822e80ef1a5c00240638032018c4d489e70aee278a031c0050ea6017431e865d0d060c8c22c856100321c4ca7b80a313c6018ca13976b0ab20af44bb84d880c70a1c1bf893080bf0a1c1bf814713cd017600282b10a15006600c80030c7a1d4c002865d089a0524ac89273064624842d993e700960dfc02e81dd0e4e1a0c33182251c5901761dd83e101c20cbc17940198c7a1d4c002865d089a56443e494271b1e01e49398323078a16cc1f0804b0032017453a856d1789017603c8019048e01e42b48bb714f20afc8dc8ae68097631497a4019977229ec10082bf030a4ee4574400f87760002002c00f0132001400c804b00ba274c3a98733018a55d44ef83b7022101762b9813e809700642b187c9000a003c06287530cca056402e401980321d4c00040198f9200140078099018a0064025805d000615cc4768a67151223ac03b8ab280bb274c4fb8a17119a234403b404b8032012c00789d3000a55d44ef404b8132012c007801907761f2400287530006067c2b9856f2b4e0f9c34c88f3280e4cdc2e9404b8032001400780c5065201740078003000a0264025857314c5012e00280990ae655d4025405d93a627cc46188c700ed) (ReplayFast.packedGroup 6 0x2e405f8a7a817b1b0405c402180421d4405e40218172008453a82c31505008605c8871112a477c156838915060f2c4008183004204dc04485ff09fe5e3c09340bd855a0e24044400f94fe028c1a680e7001e1d4405c91cd1136215c37398d90bc6435444a91df021202f49d58a70817b02e454980bd159904260de80b8817b20e405e40e781ce29d407b8a7b0ade2a0a073c65f0e2e02e405191cd1136215c37398d90bc60dd431a854721aa22843b2834d01ce0dfc2da81fd07f2042418e84ff0d0251d4b3493c70c76096ca2c80ff153506f605881bc83db04743a8800101ee039208ed719050e17742b98b7081832de459c89c9023a06d4021811d00821cdc4e48003023a06d438b829f03ca19041629753076613fc0cb81ed04660b8400d80c1008507969e1862483bb56849e8834b06d1021e059808683ab13fc34141c383c2067a012c02505b906fe3a88488837b1d4412240818166020204ed8c1013906e6279823082970a8c0a54133869204ca0d9c1d11ed9036e0da80da82e302940b841b19b760d9c4e941af8cb662820d6c5e7046906968fa82150dea113c13740b38ea202ca02ac7e300aa49f20c3cf25030d063626c85510035061e2f88b2a830b160c341409989e24fc4a7c818b013216d20b2c0b11505058e165836c824f3a242ab80bb153102fe44089a88163010c4d4406980d23fea042c29510810176050926e80871cdc021801b11b1010e04280430d821c7c45087651136215c372805d0e061c042a385e301620fd40fe85b481631b0438f889b0bc21c341e298fd0ade29dc5278a7509d20a94a168a7f241e0cec07383b11a5229ca02ec08500861b0438f8895236617842ee834314f629dc527856f054a29d402e83c50762060cc7380e714e5017692f80d114fd010e360871f112a46cc2f086e50086497c924865500ba2cac0688b3480bb000cbee81832e520eccb7483430dca1b04a2780a3110e2254c0188450c12181c32a805d06e60db41108891063a490c5e39717178501761fa870303fa151c2da404380061cdc37286c1289e226c42b8043017e5f743f1819900ba1c0409385e301622fa202ec0032fba06640c187e3078a4f0ca27889f0f5e226c42b80a306860dcc1f691b117720db402e8be90dea02c41c085e301160b6411b8be680bb0d0c1e38be712720952021c003078a513c44d88571066227443583cf0686062c37286c10ade010c55a8b2b09d21ce402e80d1166a197c0b18c092f5e21d42a384370c5616d426a892f0761058e2f186fd0bca1414af98b3280bb062c36087030e02151c2f1942d166a4e145998c690b6a08ec04984d88087000c1e293c3289e227c3d7889b10ae028c1a186c12fba1f8c0c1819902c6010c38085e301622f2c5eb973d31ce0172021c63700060dcc1f583ed23620db411088910c1e010c5e1973d1769058e00197dd0332060c3f183c52786513c44f87af1136215c05183430d82170c093837307da46c41e3836d032a47d411b88bd006a24e45d9412780065f740cc87e30e061c049c285470bc6065414781270a7a077c2da412783165a8cb694085810a058c093856f110217845938165078a007c5d141658d821c7c44a91b30bc22204593856f24be2eb45aa8ba2824f02140b186e517a650a444a91b3107e497c9248655024d058e39b801a828f15cc5e983d1285222548d9925f0af60c9c093cbc701a22fa2042c03b024e02140a3808902c615cc12c8ba882c704444408a7a82231784ad38b26810b049c0cf803b0e6e021482a80fb02ca058c1e5811082cb02140cf80891a6e411c1f3839d02f1051e5e988810ae62a22093c73709fe067c01d83e500ea049c5e9869b2089049e01d819f0e6e13fc1f28075024e50a444a904500a245b48d98185026e579c9568b26824f02148224115822a2f6c54186c1285222540938bb123d22fb2093c9f1022a2f6ca1488a10eca227c3d78a8304020ecc05183411672049c1fb831d0cc262845e0810f2361049e08a89f12852227c3d788a10eca0ecc541820101460d0459c812706e60a9431b8343078a0fac0a8818306da0884448860f00862fb2093c2a5014627c454182012d6a0fe41e2831d02a2060c33091b131422f02087c18717d9042e02c85b482131a1418e810907f100465ab87512b2233fc008803a8213634c3ff40fd826e0e0405b40f7804a4a0a05ac003007502ce01292aa80cb1a1403286828157006c01d40618502092a01dc1210043277c01086e50076578c4f1402180da27c401d802129ee26a44f1857113d100ee010803b00c2569c036c75113e101864ef86e51132194435880d113d90086030959113ce01845ab83e113d200842b489e280c327c44ef8ce3139100ee05989bb0c6e03f40da808913be04dc01d84ff13e20f2c3e582c300da042407b86e513c6391ca5385ff13a65974078953d09aa02ac248802322f63c4c744806100825a6422380b522e5042627f916c81fb26a407e89c70ae6270a07ec9a913be4e2c3af88a713e215cc161857924be279c50580d1145103de37186af0d3e277c4f887cb078a04dc01d89bb07c60f9431b82c31c8e278c4e9973d294e13541b7822100c201040b285d92c4102f68e6889d113622543ec87e923be02f4aaa40eb81d61d1c3d940eb8e8e03f2040c3e116ad01c60c582f48097)))) (q (q (ReplayFast.packedGroup 6 0x134035805d0b7501ae9fb85b480bb00fc010404d809a1624026805c80bf4cfc25c405d8316003c17a9310809b13fc0078eb500e20af2022c6a705e900fe00580b6806f188431584cf03350096010800b804a00fc0018b79001600ac01b804c8017002c01b92ac801700fc5bc8037004a000c1bf804500de017401580ef0015017601b8025009b0dfc0f680812291011601f8b79004a000c01b837f03da011402680c1005601ac8a4404d807e2de401b802500060dfcc1a800b9bb601341978661001501362c585510aa60cac3644045807e2de40128003006e0dfc0f6829f03c251c41d88045005603bc6ed94850b0a16048b24045807e2de40128003006e0dfc0f691490c8204cc2c294851bb500fe01b802506fe07b414f8717001e011402e803f0226017c026808189fe451a02fc1ed06fe003c01f82eb03a607647dc892f06ee0e74070986f0b72072c2f7837080bb0a7c01281ed06fe00dc022800f00de017c0e981c700ba402a02fc29f004a07b41bf8037008a01bc0079071037640bca7485b4808b003c022805f01025de4781408183b6071c76d405f802e62d49f14045839e076c0ec8ec0807f07040e38096806f0f1401b803f008a0f6402f81f103d20204060802506fe07b414f8717055a020c0438fed20f61674a9395f71d01021e30f8641004a0dfc0f68717055a020c7f6907b01861a0ca9380091d01020e012837f1e7606d40f6838909fe01b43729811115e1d9404387b50106383a043c7970f46064c2b582b31fd5020e103935707e50206012837f03da020202fc045006e00fc012837f03da0e240da808100be3c2c27f8f08810340dc27f903480bf025402f84ff22ba06cc3c187a5031e048c7c4405f812a3e2c091818f0f4e1e1c0d9915e808b003c01b804513e215cc4f4403f80be07bc01f405f804a052401b805f03c60f640608037078a0004035c02513a607b403686570b6a1b1c06a405f804a052402283e9010213fc197814b084e01aa01bc0250006003c1bf81ed0e2e017c27f808108821a2c01b82eb03910206007802506fe07b401f828b1e16075c7f6405f804a000c00783c506fe07b402f8f0903ae3fac01b82792e3d017e012800306fe07b438b82eb007e5c72022c0250e2e19745bc817301021d4432080f9001e27241bf81ed1e16035c4f1403f87321c5c17581ac8017009400184ff03da0dfcb1f800b188a0114ab2803f24860bfc07181e10b6a02342a98dda807f000c01f4045853e0854940803f8056451a005c02506fe07b4001800b043613fc14f8045306600fc17f87e306d25a3a01fd39b03ca00ac880803f253e57da022c37f03da0b5cb2d84bd01fe2782005c29f305e017c02283ad03ba60e40054045853e60bcb6e87172c7e178c27f806b042a01142da854701060bac4824083878a009400183d901820a1c4f886e5302222a442b870680d70a7cc1796dd0c8258fc14280250486528c03583af01b246f4b449869120a63e4060406b8c825b74b1f8285004a090ca51892d00d60f640f780c129ae63e2035c29f305e190438b82eb29ae241202fc37f004b0a7c38b9753076648a41628641010660bcb6e93bf00be01ac1758087043658fc039802504221754c344087853e0ecc213922880d70ecc04196dd047201aa041c3b3066a0cbc012806b821653ac4994025853e0ecc914802507d101a6ba78932809b190438b95a70099018e13281f5001d0076320801d00c501061318068804f01ac14b4021816a067c0728001004200ec27f8eb68043039401d80b5001e009c010803782ea00da013c083007602d40138d231da20bac2c188a2804f00ec05a800f039a00dc0ba8ec31a060bac626402183a2075c7dd400f804e297c00780f70041003e54186e5001e02e4360871f300e226c42b8dcf0bc6072c527400f810e003c02080a3013229d435f80411505026605c88711136215c2df98d90bc650b453c88c91505021e0138a5e8083028c010802701721b040438b57078a0f6c0208a4c810f028c5ab83750172008436083c507b60584527404183da0582013c02700430084538402781ee26a40208027010e02942a68098814b23f425f89230172513c44d88570d82000447b88f515821ba40588589014a151c1bc8702816316148bf852702b902968bd85892106151c1018205177656ca020c3b31352021c54180410171021e05c80431505009e04380210172009c27f80892b2204445494027814a021c05c82bd019215340138164814b021c05c95910b0600041d980a500822a0a052c58301720004043959101620452043c021010e2a2c546856b15260afc2b4808114e9021e27f8001069a1c5c1d98087004e115a043c0b9014621c444f87af09fe02942c081fd135203eca3384fd010e02ec8d8946b1d463a9c081812302da050c106878b02261e040d98e14810f2a645db85690ad629d40598aa0804302fc05e83890172297c19e802100ea2a0c3e586df0d3a29e437580b114fe13c4138874a80430e2401080d314f100860108a750ad229ea010c021010e028a05fc021014602fc53d80e714f215a40438a7481cf02fc1c480d2817f02fc0b280b8817f008405180bf1352473c05c8a73237e225442291df14f622040738a82817f02fc05c8195262e225442291df01cf29ec4d48189071a0f145ab40bf9506) (q (ReplayFast.packedGroup 6 0x82c02a81b5009e062c0198031002219040dc944500da0f5c06380511e4201c65e7804380860462036c209009e13fc03684ad083e1024160406d80aa5114105802d009e13fcad380f52ea600441f180150c8200cc130808b0412342422184091e3617c459584c7232101ae6bc806080d300541f18e1a80bb013c9048061002a02746d3404f809e002402e80b7026e054438b8343002201b4a3381172d6201a40748249072657bc09c802d013e196c035863f0606015429e858500920632036c04f026e02dc1a1800902a2017400981b52dfa079c0f4820b018204e4035974b023e0bb40368449034d01b69f6895100fa0cb2035c2090416160c3b0804912e61a1202fcbcf0dca017a02ec06d2c96013c05b81370026518c2da80550a5e0a62027c01300aa004400480632812013c75b8c9d09fe0af4064964b2ada154431f807b30e9013e00480632812004c00881b504162cfc35a804f2c96519c124849707c600548b6858100b9013e0318013167e0d14104820b0012502402a8011009e228c3308581290a079c037851f0636394c2ba40698e2e045c21380e880c7000c009406187c600546f7404f87c61a8a004c62b0c520184004806300d2013c1058012809f01ac05b813707360a9409c82a900d2188430c80130412026c9f6804f278e0db42fb8c4680d701a403586210c32228c038811b030901c6009806900062cfc35d86af0c42186427f81d500aa16041048e53015225cc29d406b822e4f02034c06100d201ac64e964b03ee004a035c06900c2188409b80b707360aa4155806b06da01b4067809d240262bc06285b709fe2d92036cca109fe1b5a035c069026e0a9431586210c521864a419763020e0754650406980c20024315862900c7002c1ca801100290186008806100c601a415283a107d2000c13d8eb723ba0af2034c01100c2188430c83e3054e0bdc0ea817680c718ac314800b0d4101861cb83e3053604da004c62b0c4218a430c800909fe386c8b680130416041c7344009802600248b68e1b0c56188431486190416041c72440098c561884314861903aa002405480131bde0a2400180550412082c26c818b05be153c10780fa80bf56cc08c405da2d63c348b4903908da1714ae140578aa216d2011c3e3002a008a02acbd1003500165ed80430009013603a8076808b01440f9403b8c5a5da2015c92f0089007e090801f0d6200aa00fc9e90076002c01580a30c6e01343728721112a46ccc0f856f13920f6400f89e2809b00ac2b9800e805700444f8402780ae35ac02680570042017400b834b0056003ca2d80268057015c010804d00ba0e9cad081e10056002cb55402b8412000c5ab80212b42046c0d8802b0cc20154198831b0aea376a02ec0212b424e049e896b70cc65aac0088003005606c202bc04d0236015c1a182532451015e02b82092bf6015c0268b57015601742c2800080bb015c0ef948506d5015e034819e809b046c9c181e3036e0132029c1ed227d01360f1800f023657bc9c185e703da0862024d1c31aea1a12022d4131e36075c7fe403f82c62cfa008c01101ee00de0cf8012805f17d42f9804e805344d40ec8fe28047018c01180130b02160c0da8521208e3ff48ca80af2322049407684fd0f3203ec96584971f4214043e69189095a3a5a011c023001e07ec03181fd16ae00a400d803b01d6376c07780c10cea002c0368731014500a6011800f03f600a4028803a8053018c005813d05560a9406680630046003c0fd811301ea3114045853d290a112c20b4023836a004e014803f0052003c00981cd03a200dc011910502ea3b2a011c0290026003c0e981d11e3600dcb9392d1033a00a40078013039a07441f280231d9500a601b92d12e4e00a45ab87512766059c4a74029806e044c106817d00de01141758013001e0734014853d005e13fc28a805f2d46014402b85a113e100be0078013005200dc089820d02fa01bc29e804505d6040c04892d103a607347fe8f4102ce06a4802847f02fe014c182844b0b5e4002014c013001e1aac193810e804701bc9688175220a51949f183e9005e04ac09682a530d2002c1d7825d0dea03f2009c037001e012400980232b2251940d540238026012401b92d1008a003c9f6804d02ea4f8c8828031005204ac0968ed7206e1a140ed811d208e05541b6802307ca0e5c2ea8904809b004c02481ab001d004e024803725a20114175811300de4adc106815f02fa003c02681670025012601b858509fe1d4401f806f256e012429e8515086e1d4427f800f00a240d47df904f02fe06fc0ec80d101e61bf44344049801e0144355403f801e00fc27f8060807f13fc01b8585008a51949f1812b007e062c9f88313009100fe9f1812b0ea2008401f93cc80931d4400784d504fe05e40a38bec802741440098fc11ca240dc8268f530a4e0124af68273011d01366ec9046808b480c01b800f008a074c0e881cd1a0a01bc6604045806e003c69281d903b633e40378cb2806f003c01b87170e2a0f946a24037808a00dc00782bd0389011601b800f008a15fc0e24045801e00dc66380710042003c01b8cc700e2002c0b5403785d600dc02282bd194200ea022c04d006e008403880632b220f9201bc04d001601742da8071008a14cc05b8037075d017600785b51d6a15fc988404d801e) (ReplayFast.packedGroup 5 0x7543428135289a18742f185b702620db43718373002637440ac86c10c6e0a72009c00700120af405084ff00060154ab680c90aa207bc00081a3025e01248e48ded0d0a18fc0ea86d90b9e178c9ad85471d220604260805e8003001c9e183430002592c02494eb1bda051434281af2d4a5132004c009000e002c00c948305ce0504009800f2712019a009c0090016004c00c800729060b9cbb4839f029a52441a1818b0e2e0664011802503421622012c0550b6a154c2968e7312ea51d494080f48047002c003948305ce5da40a680130316008a00cc0090016004c0c58007126605140a68019004a0504016802300aa001c0f597a307d6393c02b9286805b00240128141000e003c01680a100ce49bc003402d8076003a012c0090016004c4998007029a062cb2582e700fe008c00792d51f35008e0038055032e07e42c496a90a5e150a00cc007073e1b34c60964b05ce39bc28f807f003221bc0604019800e003c96a801880270dfc0f680b7227d0026003819f0b1a001c36c80130042062c02a93f30b1215442a9800880270084003813700f25da2004c0070db20084320840900261a042ef80091ce60dac6a88cf102ae3292009c6610cbe196c337801507c64d2c847918f232e462c8908f9f02d209d4260803923d5002620486410042062c00386810bbe14347398d75007a0db411e95ce800f013c3208011004a018cba98009000e13fc75b8ca100d219840e5801300aa01142c481531ce6056c987831f0069004e00384ff00c6013c004975300220132003c04f0c82004c330832f161a0754003401380c6013c004975300221904030805d07c648d4c1880128013013c0319753004a004400980550412082c00484ff0b020074ad3802300de054c01691f1081257ecb5f8093007e00d447d825101f500b600980550022013c0319753001213fcad3802300de0f8c0128641246a0b1c11581868013004c02a804f00c65d4c0c5801100124fcc028802d07c6079c90498692b4e1614056853d039658cc668402d809e018cba980110316004c02a93f300a206d400292ad002a45b47348f191f3e0b4416b8047007204ec89090cf020209b40168585232603748c7402d8022013c031975300a24ab40a74025809e0094008804f2ea600b40098055006213fc06495a7288a01aa018c04f005a00c40098055036a5d4c0c58033002219040048eb7194201a433093f3261e014417095a70a06362c7908042805b004c0279753005a0044105806d019601c427f95a7002a0f8ca03407180aa01b4105802d019601440198031021a3de403681b5031600cc0168011000e16142ad807080db))) (q (ReplayFast.packedGroup 4 0x161400b8013001e002c27a84ff30fa0062009c11b000a001c0018059032e07841a1893302720db48e1839f0636085402d40098012001c00b80050026003c968800b09fe00640c5834312665c341b6839f048218eca5194d7250224bc0204013800a001c00181e105fe03041a184ff06da39bc4374009800a001c0bd95512a6a42e4ba880c109fe21bc13e93ec800b00440008005000e05f4a9a8017004216142c0803701861b641058055031a03c402486af0d7615149a5801d011100160038001002e00840c5800909fe00dc0e1801b036a078c104820b0a7a52149f88b3f000a04dc956801501be57048c3823d0bf231a2004c0070002005c01080370036078c104820b03c2521459f8137003a4ab400a801b0a4214f47d091951ffa036c27e85012332462407d84a501e248ba000c011000e002427f8001001e0a2c0098084803302dc1bf81ed0051004e0048001000e13fc9f380130bce407c0b881910191004e004800109fe001c1458cb7001d000600484ff000e0004025800100120154064863f09fe55b415e855100f60f8a000c00900aa0324000863f09fe55b415e855100f6000c003934903f204a429783812f320a32000c00900aa032431f84ff2ada0af42a8807b0006062c003854703de028400081a3025e01248e48ded0582) (q (ReplayFast.packedGroup 3 0x1241b68003023604e40c5910502fa1984002800b0e2e001cb8682410c7655bca6b816f0cfa5a9418d80730a364cfc09f400f8006001c05b80268007000c0078009001a001c00b80052e1a002c00c834306da0194330802a80070024342800d000e005c00280030412082c02a8343005e124c1b680492b9e51b429e400d80120014006834300924fb2004c009303219cc00380050e2e029c2c2811b0026000c02c819703c22de41a1893302720db41cf831b034a006a009c0130cf219ec0038017000a1c5c00791052e4e002c27f976b0032494cb79970d028a4c3421681050081004e33c8673000e001438b80a70cf6) (ReplayFast.packedGroup 2 0xf8001000a001c00181e307325d4400589330011002e00580048013001c00181e3000a5d441cc816b0b06014a001c003023600340048005000e0044005800f068624cc09c836d00920e7c33080130332065c0f08055031a069418d4013800a001c006800b001e24cc1cf80090686)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40121 : (runProg 6 (evenMask 217) (s40121,get4 s40121 0) p40121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h47 h60 h64 h74 h78 h91 h96 h104 h109 h111 h112 h120 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7271 u64 64),(R u1 Z4 1)⟩,⟨(R u32 Z761 32),(R Z4840 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1692 65),Z5526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3841,(R Z7448 u30 30),(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),(R (R Z4964 u27 27) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R Z5827 u109 109),Z1871,Z1871⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z6838 u64 64),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4142,Z7634,(R u4 Z340 4)⟩,⟨Z1163,Z5139,Z1163,Z1163⟩,⟨Z2151,(R Z6193 u30 30),Z2151,Z2151⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6982 u30 30),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z595 u74 74),Z4551,(R (R Z7762 u30 30) u64 64),(R Z595 u74 74)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5357,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2493 112),(R Z6446 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3382,(R (R Z7118 u30 30) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7328 u46 46),(R u65 Z23 65)⟩,⟨Z864,(R Z4870 u78 78),Z864,Z864⟩,⟨Z1743,(R Z5565 u109 109),Z1743,Z1743⟩,⟨(R u117 Z2745 117),(R (R Z6738 u30 30) u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,(R Z7473 u64 64),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),Z5001,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6010,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2931 121),(R (R Z6870 u46 46) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4214,(R Z7656 u46 46),(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),Z5199,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2189,(R Z6254 u30 30),Z2189,Z2189⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7018 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4647 u109 109),(R (R Z7814 u46 46) u64 64),(R (R Z649 u78 78) u109 109)⟩,⟨Z1484,(R (R Z5419 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R (R Z7144 u64 64) u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R (R Z7361 u30 30) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z913,Z4911,Z913,Z913⟩,⟨Z1790,(R Z5686 u109 109),Z1790,Z1790⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6764,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z251,(R (R (R Z3992 u27 27) u78 78) u91 91),Z7515,Z251⟩,⟨Z1104,Z5028,Z1104,Z1104⟩,⟨(R u47 Z1982 47),Z6068,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6906,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z462,Z4310,(R (R Z7696 u30 30) u64 64),Z462⟩,⟨(R Z1256 u27 27),Z5234,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2239,(R Z6309 u30 30),Z2239,Z2239⟩,⟨Z3255,(R (R Z7052 u64 64) u74 74),Z3255,Z3255⟩⟩,⟨⟨(R u47 Z712 47),(R Z4759 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5453 u27 27) u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2611,(R (R Z6554 u30 30) u46 46),Z2611,Z2611⟩,⟨Z3489,(R Z7187 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,Z7421,(R u4 Z153 4)⟩,⟨(R Z969 u91 91),Z4938,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1825 4),Z5742,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6791,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z307,Z4052,(R Z7584 u46 46),Z307⟩,⟨Z1125,(R (R Z5090 u27 27) u91 91),Z1125,Z1125⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z6130 u30 30) u74 74),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R Z2998 u124 124),Z6939,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4365 u27 27) u91 91),(R Z7723 u46 46),(R u4 Z548 4)⟩,⟨Z1327,Z5302,Z1327,Z1327⟩,⟨(R u112 Z2386 112),Z6366,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,(R (R Z7078 u46 46) u74 74),Z3333,Z3333⟩⟩,⟨⟨Z733,(R (R (R Z4801 u27 27) u78 78) u91 91),Z733,Z733⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5476 u27 27) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2665,(R Z6614 u46 46),Z2665,Z2665⟩,⟨Z3550,(R Z7237 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R (R Z7289 u46 46) u64 64),(R u1 Z9 1)⟩,⟨(R u112 Z791 112),(R Z4850 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u65 Z1703 65),(R Z5534 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),Z6718,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3860,Z7454,(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),Z4969,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),Z5868,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2914 57),(R (R Z6844 u30 30) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4158 u109 109),Z7641,(R u4 Z347 4)⟩,⟨Z1172,Z5156,Z1172,Z1172⟩,⟨(R Z2161 u46 46),Z6206,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6988 u46 46),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z609,Z4570,(R Z7775 u64 64),Z609⟩,⟨Z1447,(R Z5365 u109 109),Z1447,Z1447⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6456 u30 30),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3390,(R (R Z7124 u46 46) u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7339 u46 46),(R u65 Z28 65)⟩,⟨Z885,(R (R Z4878 u78 78) u109 109),Z885,Z885⟩,⟨Z1752,Z5654,Z1752,Z1752⟩,⟨(R u117 Z2750 117),(R Z6743 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,(R (R Z7478 u64 64) u104 104),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),Z5006,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,(R Z6026 u64 64),Z1959,Z1959⟩,⟨(R u121 Z2935 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4234,(R Z7672 u64 64),(R u65 Z424 65)⟩,⟨(R Z1205 u56 56),(R (R Z5210 u27 27) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,Z6266,Z2198,Z2198⟩,⟨Z3203,(R (R Z7026 u64 64) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z657,(R (R (R Z4736 u27 27) u78 78) u91 91),(R Z7835 u104 104),Z657⟩,⟨Z1495,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1495,Z1495⟩,⟨Z2581,(R Z6518 u46 46),Z2581,Z2581⟩,⟨Z3451,(R (R Z7157 u64 64) u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R Z7373 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,Z4919,Z917,Z917⟩,⟨Z1799,Z5707,Z1799,Z1799⟩,⟨(R u117 Z2787 117),(R Z6773 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4004 u78 78),(R Z7522 u30 30),(R Z275 u78 78)⟩,⟨Z1110,(R Z5035 u109 109),Z1110,Z1110⟩,⟨(R u47 Z1995 47),Z6082,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2951 57),Z6915,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4322 u27 27) u91 91),(R Z7704 u64 64),(R Z514 u27 27)⟩,⟨(R u121 Z1279 121),Z5256,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u60 Z2245 60),Z6322,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3261 u111 111),(R Z7059 u74 74),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z716,(R (R (R Z4769 u27 27) u78 78) u91 91),Z716,Z716⟩,⟨(R u32 Z1556 32),(R (R Z5458 u27 27) u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2635,(R (R Z6565 u30 30) u64 64),Z2635,Z2635⟩,⟨Z3498,Z7193,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,Z7429,(R u4 Z157 4)⟩,⟨(R u4 Z978 4),(R Z4944 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5755,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2846 117),Z6809,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z321,Z4076,(R Z7592 u30 30),Z321⟩,⟨Z1129,(R (R (R Z5094 u27 27) u91 91) u109 109),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6142 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6944,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u4 Z557 4),Z4382,(R (R Z7735 u30 30) u104 104),(R u4 Z557 4)⟩,⟨Z1336,(R (R Z5313 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u47 Z2412 47),(R Z6386 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3351,(R Z7087 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z739,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z739,Z739⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5483 u27 27) u91 91) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u60 Z2674 60),Z6634,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3566,Z7243,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z7299,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4857 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5543 u109 109),Z1724,Z1724⟩,⟨(R u53 Z2736 53),(R Z6725 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,(R Z7460 u64 64),(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),Z4977,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),Z5970,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2920 57),(R Z6850 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4186,(R Z7645 u30 30),(R u68 Z361 68)⟩,⟨Z1176,(R Z5166 u109 109),Z1176,Z1176⟩,⟨Z2176,Z6226,Z2176,Z2176⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6996 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z621,(R Z4590 u109 109),(R (R Z7786 u64 64) u104 104),Z621⟩,⟨(R Z1472 u30 30),(R Z5374 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6478 u46 46),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3417,(R (R Z7132 u30 30) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R Z7347 u104 104),(R u65 Z32 65)⟩,⟨Z894,(R Z4896 u78 78),Z894,Z894⟩,⟨Z1762,Z5667,Z1762,Z1762⟩,⟨(R u53 Z2759 53),Z6748,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z237,(R Z3975 u78 78),Z7501,Z237⟩,⟨Z1082,(R Z5013 u109 109),Z1082,Z1082⟩,⟨Z1970,Z6038,Z1970,Z1970⟩,⟨(R u121 Z2939 121),(R Z6890 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4266,(R (R Z7684 u46 46) u64 64),(R u65 Z431 65)⟩,⟨(R u120 Z1215 120),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2223,(R Z6280 u46 46),Z2223,Z2223⟩,⟨Z3207,(R Z7038 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4742 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1499,(R (R Z5430 u27 27) u91 91),Z1499,Z1499⟩,⟨Z2599,(R Z6534 u30 30),Z2599,Z2599⟩,⟨Z3458,(R (R Z7166 u64 64) u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3750,(R Z7391 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z942 u27 27),Z4923,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1808,(R Z5717 u109 109),Z1808,Z1808⟩,⟨(R u53 Z2817 53),(R Z6778 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4011 u78 78),(R (R Z7563 u46 46) u64 64),(R Z280 u78 78)⟩,⟨Z1116,Z5056,Z1116,Z1116⟩,⟨(R Z2026 u104 104),(R Z6100 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2955 57),(R Z6922 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z526,(R (R Z4334 u27 27) u91 91),Z7710,Z526⟩,⟨(R Z1310 u30 30),Z5276,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 Z2273 112),(R Z6336 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7066 u74 74),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4782 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u32 Z1563 32),(R (R Z5464 u27 27) u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2646,(R Z6578 u104 104),Z2646,Z2646⟩,⟨Z3505,(R Z7198 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,Z7435,(R u68 Z161 68)⟩,⟨(R u4 Z986 4),(R (R Z4952 u27 27) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5778,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2892 120),(R Z6823 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z328,(R Z4092 u109 109),(R Z7601 u46 46),Z328⟩,⟨Z1146,(R (R Z5101 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u121 Z2112 121),(R (R Z6156 u46 46) u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3036 121),Z6964,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4471,(R Z7743 u30 30),(R u4 Z564 4)⟩,⟨(R Z1340 u74 74),(R (R (R Z5319 u27 27) u91 91) u109 109),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u47 Z2416 47),Z6406,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3357,(R (R Z7097 u30 30) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z748,(R (R (R Z4812 u27 27) u78 78) u91 91),Z748,Z748⟩,⟨(R u32 Z1623 32),(R (R Z5497 u27 27) u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2696,(R Z6654 u104 104),Z2696,Z2696⟩,⟨Z3591,(R Z7250 u30 30),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7305,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4863 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R u117 Z2741 117),(R Z6733 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R Z7464 u46 46),(R u65 Z202 65)⟩,⟨(R u53 Z1043 53),(R Z4994 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,Z5994,Z1928,Z1928⟩,⟨(R u57 Z2927 57),(R Z6859 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4196 u27 27) u91 91),(R Z7650 u30 30),(R u68 Z372 68)⟩,⟨Z1180,Z5186,Z1180,Z1180⟩,⟨(R Z2185 u74 74),Z6238,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3158,(R Z7005 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z639,Z4619,(R (R Z7793 u46 46) u64 64),Z639⟩,⟨Z1476,(R Z5391 u109 109),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,(R Z7138 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3715,(R Z7353 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨Z901,Z4905,Z901,Z901⟩,⟨Z1782,Z5678,Z1782,Z1782⟩,⟨(R u53 Z2763 53),Z6755,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z244,(R Z3986 u78 78),Z7510,Z244⟩,⟨(R Z1100 u30 30),Z5020,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1974 u104 104),Z6050,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2943 121),(R (R Z6900 u64 64) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z452,Z4290,(R Z7690 u30 30),Z452⟩,⟨(R Z1229 u96 96),(R (R Z5221 u27 27) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2235,Z6294,Z2235,Z2235⟩,⟨(R u47 Z3231 47),(R Z7044 u74 74),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z707,(R Z4750 u78 78),Z707,Z707⟩,⟨Z1544,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1544,Z1544⟩,⟨Z2607,(R (R Z6545 u30 30) u104 104),Z2607,Z2607⟩,⟨Z3471,Z7177,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3763,(R Z7410 u64 64),(R u4 Z147 4)⟩,⟨(R Z964 u91 91),(R Z4929 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1816,Z5724,Z1816,Z1816⟩,⟨(R u53 Z2822 53),Z6784,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z302,(R Z4028 u78 78),Z7576,Z302⟩,⟨Z1121,Z5072,Z1121,Z1121⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6118 u74 74),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4350 u27 27) u91 91),(R Z7714 u46 46),(R Z543 u91 91)⟩,⟨Z1315,(R Z5286 u109 109),Z1315,Z1315⟩,⟨(R Z2292 u124 124),Z6354,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3323,(R Z7073 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u47 Z724 47),(R Z4793 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1593,(R (R Z5471 u27 27) u91 91),Z1593,Z1593⟩,⟨Z2659,(R Z6598 u64 64),Z2659,Z2659⟩,⟨Z3531,Z7216,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3833,Z7442,(R u68 Z165 68)⟩,⟨(R u68 Z999 68),(R (R Z4957 u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5794 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2900 120),Z6830,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z333,Z4122,(R (R Z7619 u46 46) u104 104),Z333⟩,⟨Z1158,Z5114,Z1158,Z1158⟩,⟨(R u121 Z2125 121),Z6172,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u60 Z3060 60),Z6975,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u68 Z581 68),Z4510,(R (R Z7753 u30 30) u64 64),(R u68 Z581 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5331,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u47 Z2420 47),Z6422,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3375,(R (R Z7108 u30 30) u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4818 u78 78) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5508 u27 27) u91 91),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u120 Z2705 120),(R Z6674 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3596,(R (R Z7256 u30 30) u64 64),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R (R Z7279 u46 46) u104 104),(R u1 Z5 1)⟩,⟨(R u32 Z770 32),(R (R Z4841 u78 78) u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3854,(R (R Z7449 u30 30) u46 46),(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),(R (R Z4965 u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R Z5830 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z6839 u30 30),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4146,(R Z7637 u104 104),(R u4 Z341 4)⟩,⟨Z1164,(R Z5140 u109 109),Z1164,Z1164⟩,⟨Z2152,(R Z6196 u30 30),Z2152,Z2152⟩,⟨(R (R u60 Z3075 60) u64 64),Z6983,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z599,Z4554,(R (R (R Z7765 u30 30) u46 46) u64 64),Z599⟩,⟨(R (R Z1444 u91 91) u124 124),Z5362,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2496 112),Z6450,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3384,(R Z7119 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3677,Z7332,(R u65 Z24 65)⟩,⟨Z873,(R Z4874 u78 78),Z873,Z873⟩,⟨Z1744,Z5576,Z1744,Z1744⟩,⟨(R u117 Z2747 117),(R Z6739 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,(R Z7474 u104 104),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),Z5002,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1949 u46 46),(R Z6014 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),(R (R Z6873 u64 64) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4218,(R Z7659 u64 64),(R u1 Z392 1)⟩,⟨(R u32 Z1190 32),(R Z5200 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u47 Z2194 47),(R Z6256 u30 30),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7020,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4686,(R (R Z7819 u46 46) u104 104),(R (R Z650 u78 78) u109 109)⟩,⟨Z1485,(R (R Z5420 u27 27) u91 91),Z1485,Z1485⟩,⟨Z2560,Z6506,Z2560,Z2560⟩,⟨Z3441,(R Z7147 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R Z7364 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z914,Z4912,Z914,Z914⟩,⟨Z1793,Z5697,Z1793,Z1793⟩,⟨(R u117 Z2784 117),Z6768,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z254,(R Z4001 u78 78),(R Z7518 u46 46),Z254⟩,⟨Z1105,(R Z5030 u109 109),Z1105,Z1105⟩,⟨Z1984,Z6070,Z1984,Z1984⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6907 u30 30),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z464,Z4311,(R Z7699 u104 104),Z464⟩,⟨(R u121 Z1268 121),Z5247,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2240 u111 111),(R Z6310 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3258 u111 111),(R Z7053 u74 74),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z713,(R (R Z4760 u78 78) u109 109),Z713,Z713⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5454 u27 27) u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2613,(R (R Z6556 u30 30) u46 46),Z2613,Z2613⟩,⟨Z3491,Z7190,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3782,(R Z7422 u64 64),(R u4 Z154 4)⟩,⟨Z970,Z4940,Z970,Z970⟩,⟨(R u4 Z1827 4),Z5746,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2843 117),(R Z6792 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z315,Z4056,Z7586,Z315⟩,⟨Z1126,(R (R Z5091 u27 27) u91 91),Z1126,Z1126⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6134 u74 74),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z2999,(R Z6940 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4366 u27 27) u91 91),(R Z7726 u64 64),(R u4 Z551 4)⟩,⟨Z1329,Z5305,Z1329,Z1329⟩,⟨(R u112 Z2388 112),Z6370,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3337,(R Z7080 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z734,(R (R (R Z4802 u27 27) u78 78) u91 91),Z734,Z734⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5479 u27 27) u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2666,Z6622,Z2666,Z2666⟩,⟨Z3555,(R Z7238 u30 30),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3637,Z7296,(R u1 Z10 1)⟩,⟨(R u112 Z793 112),(R (R Z4851 u78 78) u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1706,Z5540,Z1706,Z1706⟩,⟨(R u53 Z2731 53),Z6719,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3861,(R Z7455 u104 104),(R u68 Z174 68)⟩,⟨(R u68 Z1016 68),Z4970,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R Z5914 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2916 57),(R Z6846 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4166,(R Z7642 u64 64),(R u4 Z351 4)⟩,⟨Z1173,(R Z5157 u109 109),Z1173,Z1173⟩,⟨Z2164,(R Z6210 u104 104),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z612,Z4585,(R Z7778 u46 46),Z612⟩,⟨(R Z1469 u30 30),Z5368,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6462,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3412,(R (R Z7127 u64 64) u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7342 u64 64),(R u65 Z29 65)⟩,⟨Z887,(R (R Z4881 u78 78) u109 109),Z887,Z887⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R u117 Z2751 117),(R (R Z6744 u46 46) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,Z3884,Z7481,Z225⟩,⟨(R u117 Z1069 117),Z5010,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1967,(R Z6028 u64 64),Z1967,Z1967⟩,⟨(R u121 Z2936 121),(R Z6885 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4250,(R (R Z7674 u46 46) u104 104),(R u65 Z427 65)⟩,⟨Z1209,(R (R Z5211 u27 27) u91 91),Z1209,Z1209⟩,⟨(R u47 Z2207 47),(R Z6270 u104 104),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3204,(R Z7030 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z663,(R Z4737 u78 78),(R (R (R Z7839 u46 46) u64 64) u104 104),Z663⟩,⟨Z1496,(R (R Z5425 u27 27) u91 91),Z1496,Z1496⟩,⟨Z2582,Z6526,Z2582,Z2582⟩,⟨Z3454,(R (R (R Z7159 u46 46) u74 74) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R (R Z7384 u46 46) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z938 u27 27),Z4920,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,Z5708,Z1802,Z1802⟩,⟨(R u117 Z2788 117),Z6774,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4008 u78 78),(R (R Z7527 u30 30) u46 46),(R Z276 u78 78)⟩,⟨Z1113,Z5045,Z1113,Z1113⟩,⟨Z2016,(R Z6086 u46 46),Z2016,Z2016⟩,⟨(R u57 Z2952 57),(R Z6916 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z515,(R (R Z4326 u27 27) u91 91),(R Z7706 u104 104),Z515⟩,⟨(R u121 Z1280 121),Z5259,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u48 48),(R Z6326 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3263 u111 111),(R (R Z7062 u74 74) u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z717,(R Z4773 u78 78),Z717,Z717⟩,⟨(R u32 Z1557 32),(R (R Z5459 u27 27) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2637,(R (R Z6566 u30 30) u64 64),Z2637,Z2637⟩,⟨Z3500,Z7194,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R Z7430 u46 46),(R u4 Z158 4)⟩,⟨(R u4 Z980 4),Z4946,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z5760,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2847 117),(R Z6814 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z322,Z4081,(R (R Z7593 u30 30) u46 46),Z322⟩,⟨Z1134,(R (R Z5096 u27 27) u91 91),Z1134,Z1134⟩,⟨(R u57 Z2095 57),(R (R Z6146 u74 74) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),(R Z6945 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R Z7736 u30 30),(R u4 Z560 4)⟩,⟨(R Z1337 u74 74),(R (R Z5316 u27 27) u91 91),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u47 Z2413 47),Z6394,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3352,(R (R Z7091 u46 46) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z742,(R (R (R Z4807 u27 27) u78 78) u91 91),Z742,Z742⟩,⟨(R u32 Z1611 32),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u60 Z2680 60),(R Z6638 u46 46),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3568,(R Z7244 u46 46),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z7301 u104 104),(R u1 Z14 1)⟩,⟨(R u1 Z819 1),(R Z4858 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1726,Z5550,Z1726,Z1726⟩,⟨(R u117 Z2737 117),(R Z6727 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3868,Z7461,(R u1 Z181 1)⟩,⟨(R u53 Z1032 53),Z4978,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z5986,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2921 57),Z6851,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4190,(R (R Z7646 u30 30) u104 104),(R u68 Z365 68)⟩,⟨Z1177,(R Z5167 u109 109),Z1177,Z1177⟩,⟨Z2179,(R Z6230 u64 64),Z2179,Z2179⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6997 u30 30) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z622,Z4599,(R Z7787 u46 46),Z622⟩,⟨Z1473,Z5381,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6480 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,(R (R (R Z7133 u30 30) u46 46) u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,Z7348,(R u65 Z33 65)⟩,⟨Z895,(R Z4897 u78 78),Z895,Z895⟩,⟨Z1763,Z5670,Z1763,Z1763⟩,⟨(R u53 Z2760 53),Z6749,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z238,(R Z3976 u78 78),(R Z7502 u30 30),Z238⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨(R Z1971 u104 104),Z6040,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2940 121),(R Z6892 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4274,(R Z7687 u64 64),(R Z436 u74 74)⟩,⟨(R u120 Z1218 120),(R (R Z5216 u27 27) u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2224,Z6286,Z2224,Z2224⟩,⟨Z3208,(R Z7040 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4743 u78 78) u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1531,(R (R Z5443 u27 27) u91 91),Z1531,Z1531⟩,⟨Z2600,(R Z6537 u30 30),Z2600,Z2600⟩,⟨Z3460,(R (R Z7168 u46 46) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3754,(R Z7393 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z944,Z4926,Z944,Z944⟩,⟨Z1813,Z5719,Z1813,Z1813⟩,⟨(R u53 Z2819 53),Z6781,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,(R Z4012 u78 78),Z7567,Z281⟩,⟨Z1117,(R (R Z5058 u27 27) u91 91),Z1117,Z1117⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6106 u74 74),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2956 57),Z6923,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z532,(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z7711 u64 64),Z532⟩,⟨(R Z1311 u30 30),(R Z5277 u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u112 Z2275 112),Z6342,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R (R Z7067 u64 64) u74 74),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1568,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1568,Z1568⟩,⟨Z2647,(R Z6586 u46 46),Z2647,Z2647⟩,⟨Z3506,Z7200,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,(R Z7438 u104 104),(R u68 Z162 68)⟩,⟨(R u4 Z987 4),(R (R Z4954 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5782,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2894 120),(R Z6825 u46 46),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z329,Z4103,(R Z7604 u64 64),Z329⟩,⟨Z1151,Z5104,Z1151,Z1151⟩,⟨(R u121 Z2117 121),(R Z6162 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3037 121),(R Z6967 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4474,(R (R Z7744 u30 30) u46 46),(R u4 Z566 4)⟩,⟨Z1394,(R (R Z5322 u27 27) u91 91),Z1394,Z1394⟩,⟨(R u47 Z2417 47),(R Z6409 u30 30),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3359,(R Z7098 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R Z753 u111 111),(R Z4814 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5498 u27 27) u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u120 Z2698 120),(R (R Z6658 u46 46) u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3593,(R (R Z7251 u30 30) u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7306 u64 64),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4866 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z5558,Z1736,Z1736⟩,⟨(R u117 Z2742 117),(R Z6734 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R Z7467 u64 64),(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),Z4996,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u57 Z2928 57),(R Z6862 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4198,(R (R Z7651 u30 30) u64 64),(R u68 Z377 68)⟩,⟨Z1181,Z5192,Z1181,Z1181⟩,⟨(R Z2186 u74 74),Z6242,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7008 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4631 u109 109),(R Z7803 u104 104),(R Z646 u78 78)⟩,⟨Z1478,(R Z5396 u109 109),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6493 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,(R (R Z7139 u74 74) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,(R (R Z7356 u30 30) u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z905,(R (R Z4906 u27 27) u91 91),Z905,Z905⟩,⟨Z1787,Z5679,Z1787,Z1787⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6758 u104 104),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z248,(R Z3987 u78 78),(R Z7511 u64 64),Z248⟩,⟨(R Z1101 u30 30),(R Z5021 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1975,Z6054,Z1975,Z1975⟩,⟨(R u121 Z2944 121),Z6901,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z453,Z4291,(R (R Z7691 u30 30) u104 104),Z453⟩,⟨Z1235,Z5226,Z1235,Z1235⟩,⟨(R Z2236 u111 111),Z6298,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3233 u64 64),(R (R Z7047 u74 74) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u47 Z709 47),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5448 u27 27) u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2608,(R (R Z6546 u30 30) u104 104),Z2608,Z2608⟩,⟨Z3472,(R Z7178 u30 30),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3775,Z7412,(R u4 Z149 4)⟩,⟨Z966,Z4932,Z966,Z966⟩,⟨Z1817,(R Z5726 u109 109),Z1817,Z1817⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6787 u104 104),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z303,(R Z4042 u78 78),(R Z7577 u64 64),Z303⟩,⟨Z1122,(R Z5080 u109 109),Z1122,Z1122⟩,⟨(R Z2052 u48 48),(R Z6122 u74 74),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2980 121),Z6935,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4351 u27 27) u91 91),(R Z7717 u64 64),(R Z544 u91 91)⟩,⟨Z1316,(R Z5287 u109 109),Z1316,Z1316⟩,⟨(R u47 Z2310 47),Z6358,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3325,(R Z7074 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u47 Z725 47),(R Z4794 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1594,(R (R Z5472 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2660,Z6602,Z2660,Z2660⟩,⟨Z3534,(R Z7223 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R Z7443 u64 64),(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5795 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2903 120),(R Z6833 u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z334,Z4126,(R (R Z7622 u64 64) u104 104),Z334⟩,⟨Z1160,Z5127,Z1160,Z1160⟩,⟨(R Z2131 u109 109),Z6174,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u60 Z3062 60),(R Z6976 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u68 Z589 68),Z4513,(R (R (R Z7755 u30 30) u46 46) u104 104),(R u68 Z589 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5332 u109 109),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u47 Z2421 47),(R Z6426 u104 104),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3376,(R (R Z7112 u74 74) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z757 u111 111),(R Z4824 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1659,Z5521,Z1659,Z1659⟩,⟨(R Z2716 u124 124),Z6682,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3613,(R Z7261 u46 46),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R (R Z7282 u64 64) u104 104),(R u1 Z7 1)⟩,⟨(R u32 Z772 32),(R Z4848 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1698 65),Z5531,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),(R Z6710 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3858,(R Z7451 u30 30),(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),Z4967,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z5831 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z6842 u30 30) u104 104),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4150,Z7638,(R u4 Z345 4)⟩,⟨Z1165,Z5147,Z1165,Z1165⟩,⟨(R Z2157 u46 46),Z6200,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3076 60),Z6985,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z602,(R Z4558 u109 109),(R (R Z7768 u30 30) u64 64),Z602⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5363,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2499 112),(R Z6453 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3385,(R (R Z7122 u74 74) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3679,(R Z7333 u30 30),(R u65 Z25 65)⟩,⟨Z879,(R Z4875 u78 78),Z879,Z879⟩,⟨Z1746,Z5586,Z1746,Z1746⟩,⟨(R u117 Z2748 117),(R Z6740 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R (R Z7475 u46 46) u104 104),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),Z5003,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,(R Z6016 u46 46),Z1955,Z1955⟩,⟨(R u121 Z2933 121),(R Z6874 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4222 u109 109),(R Z7663 u46 46),(R u1 Z398 1)⟩,⟨(R u32 Z1193 32),Z5207,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u47 Z2195 47),Z6260,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7021 u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z653,Z4705,(R (R Z7822 u64 64) u104 104),Z653⟩,⟨Z1487,(R (R Z5421 u27 27) u91 91),Z1487,Z1487⟩,⟨Z2573,(R Z6510 u104 104),Z2573,Z2573⟩,⟨Z3443,(R (R Z7148 u46 46) u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7366 u46 46),Z88⟩,⟨Z915,(R Z4913 u109 109),Z915,Z915⟩,⟨Z1796,Z5700,Z1796,Z1796⟩,⟨(R u117 Z2785 117),(R Z6769 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z264,(R Z4002 u78 78),Z7520,Z264⟩,⟨Z1107,(R Z5031 u109 109),Z1107,Z1107⟩,⟨(R u47 Z1985 47),Z6074,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6912,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z466,(R (R Z4314 u27 27) u91 91),Z7700,Z466⟩,⟨(R u121 Z1270 121),(R Z5250 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u111 111),Z6316,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3259,(R Z7057 u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u47 Z714 47),(R Z4766 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1553,(R (R Z5455 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2623,(R Z6561 u30 30),Z2623,Z2623⟩,⟨Z3493,Z7191,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,(R Z7424 u30 30),(R u4 Z155 4)⟩,⟨(R u4 Z973 4),Z4941,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z5752,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2844 117),(R Z6796 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z316,(R (R Z4062 u27 27) u91 91),(R Z7587 u64 64),Z316⟩,⟨Z1127,(R (R Z5092 u27 27) u91 91),Z1127,Z1127⟩,⟨Z2083,(R Z6138 u74 74),Z2083,Z2083⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6941,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4367 u27 27) u91 91),(R (R Z7729 u46 46) u64 64),(R u4 Z554 4)⟩,⟨Z1332,Z5306,Z1332,Z1332⟩,⟨Z2391,(R Z6378 u104 104),Z2391,Z2391⟩,⟨Z3339,(R (R Z7081 u64 64) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z736,(R (R (R Z4803 u27 27) u78 78) u91 91),Z736,Z736⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5480 u27 27) u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u60 Z2668 60),(R Z6626 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3563,Z7239,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R Z7297 u30 30),(R u1 Z11 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4853 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨(R u53 Z2732 53),Z6720,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z175,Z3863,Z7456,Z175⟩,⟨Z1018,(R Z4971 u109 109),Z1018,Z1018⟩,⟨(R u117 Z1903 117),(R Z5958 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2917 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4170,(R Z7643 u30 30),(R u4 Z352 4)⟩,⟨Z1174,Z5163,Z1174,Z1174⟩,⟨Z2167,Z6214,Z2167,Z2167⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6992 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z615,Z4586,(R Z7781 u64 64),Z615⟩,⟨(R Z1470 u30 30),Z5372,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6466,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3413,(R (R Z7128 u30 30) u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z7343 u30 30),(R u65 Z30 65)⟩,⟨Z888,(R (R Z4882 u78 78) u109 109),Z888,Z888⟩,⟨Z1760,Z5662,Z1760,Z1760⟩,⟨(R u117 Z2752 117),(R Z6746 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,Z3885,(R (R Z7485 u46 46) u64 64),Z228⟩,⟨Z1076,Z5011,Z1076,Z1076⟩,⟨Z1968,(R Z6030 u74 74),Z1968,Z1968⟩,⟨(R u121 Z2937 121),(R Z6886 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4254 u27 27) u91 91),(R (R Z7677 u64 64) u104 104),(R u65 Z428 65)⟩,⟨Z1211,(R (R Z5212 u27 27) u91 91),Z1211,Z1211⟩,⟨Z2217,Z6274,Z2217,Z2217⟩,⟨Z3205,(R (R Z7033 u46 46) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4739 u78 78),(R (R Z7845 u46 46) u64 64),(R (R Z675 u30 30) u46 46)⟩,⟨Z1497,(R (R Z5426 u27 27) u91 91),Z1497,Z1497⟩,⟨Z2585,(R Z6530 u64 64),Z2585,Z2585⟩,⟨Z3455,(R (R (R Z7162 u64 64) u74 74) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R (R Z7387 u64 64) u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z940,Z4921,Z940,Z940⟩,⟨Z1803,(R Z5709 u109 109),Z1803,Z1803⟩,⟨(R u117 Z2789 117),(R Z6775 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z277,(R Z4009 u78 78),(R (R Z7530 u30 30) u64 64),Z277⟩,⟨Z1114,Z5046,Z1114,Z1114⟩,⟨Z2022,Z6094,Z2022,Z2022⟩,⟨(R u57 Z2953 57),Z6917,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4328 u27 27) u91 91),Z7707,(R Z517 u27 27)⟩,⟨Z1288,(R Z5260 u109 109),Z1288,Z1288⟩,⟨(R u112 Z2269 112),Z6330,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u120 Z3292 120),(R Z7063 u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4775 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u32 Z1561 32),(R (R Z5462 u27 27) u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2639,(R (R Z6568 u30 30) u64 64),Z2639,Z2639⟩,⟨Z3501,(R Z7196 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3801,(R Z7433 u64 64),(R u68 Z159 68)⟩,⟨(R u4 Z982 4),Z4950,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5763 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2848 117),Z6818,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z323,Z4083,(R Z7595 u30 30),Z323⟩,⟨Z1135,(R (R Z5097 u27 27) u91 91),Z1135,Z1135⟩,⟨(R u57 Z2100 57),(R Z6150 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),(R Z6958 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4414,(R (R Z7737 u30 30) u46 46),(R u4 Z561 4)⟩,⟨(R Z1338 u74 74),(R (R Z5317 u27 27) u91 91),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u47 Z2414 47),(R Z6398 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3353,(R Z7095 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z743,(R (R (R Z4808 u27 27) u78 78) u91 91),Z743,Z743⟩,⟨(R u32 Z1612 32),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u60 Z2681 60),Z6646,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3570,(R Z7247 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7302,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4859 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5551 u109 109),Z1729,Z1729⟩,⟨(R u117 Z2738 117),(R Z6730 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3873,(R Z7462 u104 104),(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),Z4991,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1919 u109 109),(R Z5989 u30 30),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2922 57),(R Z6852 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4194 u27 27) u91 91),(R Z7647 u30 30),(R u68 Z366 68)⟩,⟨Z1178,(R Z5170 u109 109),Z1178,Z1178⟩,⟨Z2183,Z6234,Z2183,Z2183⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7000 u30 30) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z623,Z4600,(R Z7790 u64 64),Z623⟩,⟨Z1474,(R Z5382 u109 109),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6486,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,(R (R Z7135 u30 30) u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R Z7349 u46 46),(R u65 Z34 65)⟩,⟨Z897,(R Z4903 u78 78),Z897,Z897⟩,⟨Z1764,Z5671,Z1764,Z1764⟩,⟨(R u53 Z2761 53),Z6752,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z242,(R Z3979 u78 78),(R Z7506 u104 104),Z242⟩,⟨(R Z1097 u30 30),Z5016,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1972 u104 104),Z6042,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2941 121),(R (R Z6895 u74 74) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z446,Z4275,(R Z7688 u30 30),Z446⟩,⟨(R u120 Z1221 120),(R (R Z5217 u27 27) u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2225,(R Z6290 u64 64),Z2225,Z2225⟩,⟨Z3209,(R Z7042 u74 74),Z3209,Z3209⟩⟩,⟨⟨Z705,(R Z4746 u78 78),Z705,Z705⟩,⟨Z1533,(R (R Z5444 u27 27) u91 91),Z1533,Z1533⟩,⟨Z2601,(R Z6538 u30 30),Z2601,Z2601⟩,⟨Z3469,(R (R (R Z7169 u46 46) u64 64) u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R (R Z7394 u46 46) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,Z4927,Z950,Z950⟩,⟨Z1814,Z5720,Z1814,Z1814⟩,⟨(R u53 Z2820 53),Z6782,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z290,(R Z4014 u78 78),(R Z7568 u30 30),Z290⟩,⟨Z1118,Z5064,Z1118,Z1118⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6110 u74 74),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2977 121),(R Z6928 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4340 u27 27) u91 91) u109 109),(R Z7712 u104 104),(R Z540 u91 91)⟩,⟨(R Z1313 u30 30),Z5283,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 Z2279 112),(R Z6346 u64 64),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R Z7071 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z722,(R Z4789 u78 78),Z722,Z722⟩,⟨Z1569,(R (R Z5467 u27 27) u91 91),Z1569,Z1569⟩,⟨Z2648,(R Z6588 u46 46),Z2648,Z2648⟩,⟨Z3527,(R Z7201 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,Z7439,(R u68 Z163 68)⟩,⟨(R u4 Z989 4),(R (R Z4955 u27 27) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z5788,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2896 120),(R Z6828 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z330,Z4117,(R Z7608 u46 46),Z330⟩,⟨Z1153,Z5106,Z1153,Z1153⟩,⟨(R u121 Z2119 121),(R (R Z6166 u64 64) u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3039 121),(R Z6970 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4478,(R (R Z7747 u30 30) u64 64),(R u68 Z577 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z5325 u27 27) u91 91),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u47 Z2418 47),(R Z6410 u30 30),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3372,(R (R Z7103 u46 46) u74 74),Z3372,Z3372⟩⟩,⟨⟨(R Z754 u111 111),(R Z4815 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5501 u27 27) u91 91),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u120 Z2699 120),(R Z6666 u104 104),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3594,(R Z7252 u30 30),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R Z7316 u46 46),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4867 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,(R Z5560 u109 109),Z1738,Z1738⟩,⟨(R u117 Z2743 117),(R Z6736 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R Z7468 u104 104),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),Z4997,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R u57 Z2929 57),(R Z6865 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z384 u104 104),Z4206,(R Z7654 u104 104),(R Z384 u104 104)⟩,⟨Z1182,(R (R Z5193 u27 27) u91 91),Z1182,Z1182⟩,⟨(R Z2187 u74 74),Z6250,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7015 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4643 u109 109),(R Z7806 u104 104),(R (R Z647 u78 78) u109 109)⟩,⟨Z1479,Z5407,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R Z7140 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3726,(R Z7357 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,Z4907,Z908,Z908⟩,⟨Z1788,(R Z5681 u109 109),Z1788,Z1788⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6760 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z249,(R Z3988 u78 78),(R Z7512 u30 30),Z249⟩,⟨(R Z1102 u30 30),Z5023,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1976 u104 104),Z6058,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2945 121),Z6902,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z459,Z4306,(R Z7692 u30 30),Z459⟩,⟨(R u57 Z1242 57),(R Z5227 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2237 u111 111),Z6302,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3244,(R Z7048 u74 74),Z3244,Z3244⟩⟩,⟨⟨Z710,(R Z4757 u78 78),Z710,Z710⟩,⟨(R Z1548 u96 96),(R (R Z5449 u27 27) u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2609,(R Z6549 u30 30),Z2609,Z2609⟩,⟨Z3475,Z7179,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3776,(R Z7413 u30 30),(R u4 Z150 4)⟩,⟨(R Z967 u91 91),Z4936,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1818,(R Z5730 u109 109),Z1818,Z1818⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6788,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z304,(R Z4046 u78 78),(R Z7578 u30 30),Z304⟩,⟨Z1123,Z5087,Z1123,Z1123⟩,⟨(R Z2053 u56 56),(R Z6126 u74 74),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2981 121),(R Z6936 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4362 u27 27) u91 91),(R (R Z7719 u46 46) u104 104),(R Z545 u91 91)⟩,⟨Z1319,(R Z5290 u109 109),Z1319,Z1319⟩,⟨(R Z2320 u46 46),(R Z6361 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3327,(R (R Z7076 u74 74) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z726,(R Z4798 u78 78),Z726,Z726⟩,⟨Z1595,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1595,Z1595⟩,⟨Z2661,(R Z6606 u104 104),Z2661,Z2661⟩,⟨Z3538,(R Z7228 u30 30),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,(R Z7444 u30 30),(R u68 Z167 68)⟩,⟨(R u68 Z1004 68),(R (R Z4960 u27 27) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z5806,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6834,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4130 u27 27) u91 91),(R (R Z7629 u46 46) u64 64),(R u4 Z335 4)⟩,⟨Z1161,(R Z5130 u109 109),Z1161,Z1161⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨(R u60 Z3072 60),(R Z6978 u46 46),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u68 Z590 68),Z4515,(R (R (R Z7758 u30 30) u64 64) u104 104),(R u68 Z590 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5339,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R u47 Z2426 47) u48 48),(R Z6434 u46 46),(R (R u47 Z2426 47) u48 48),(R (R u47 Z2426 47) u48 48)⟩,⟨Z3378,(R (R Z7114 u46 46) u74 74),Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4825 u78 78),Z758,Z758⟩,⟨(R u1 Z1663 1),Z5523,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z6686 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3614,(R Z7264 u64 64),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7283 u46 46),(R u1 Z8 1)⟩,⟨(R Z780 u48 48),(R Z4849 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1700 65),Z5533,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z6716,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3859,(R (R Z7452 u30 30) u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),Z4968,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5837 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z6843 u30 30),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4154,(R Z7639 u46 46),(R u4 Z346 4)⟩,⟨Z1169,(R Z5149 u109 109),Z1169,Z1169⟩,⟨(R Z2159 u46 46),Z6202,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6986 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z603,Z4567,(R Z7772 u46 46),Z603⟩,⟨(R (R Z1446 u96 96) u124 124),Z5364,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6454 u30 30),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3386,(R Z7123 u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,Z7334,(R u65 Z27 65)⟩,⟨Z882,(R (R Z4877 u78 78) u109 109),Z882,Z882⟩,⟨Z1750,Z5653,Z1750,Z1750⟩,⟨(R u117 Z2749 117),(R (R Z6742 u74 74) u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,(R Z7477 u104 104),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R Z5004 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z6022,Z1957,Z1957⟩,⟨(R u121 Z2934 121),(R Z6877 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4230,(R Z7666 u64 64),(R u1 Z404 1)⟩,⟨(R u32 Z1196 32),(R (R Z5208 u27 27) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u47 Z2196 47),Z6262,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3200,(R (R Z7023 u46 46) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z654,Z4707,(R (R Z7829 u46 46) u64 64),Z654⟩,⟨Z1490,(R (R Z5422 u27 27) u91 91),Z1490,Z1490⟩,⟨Z2576,Z6514,Z2576,Z2576⟩,⟨Z3446,(R (R Z7151 u64 64) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R Z7369 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z916,Z4916,Z916,Z916⟩,⟨Z1797,Z5701,Z1797,Z1797⟩,⟨(R u117 Z2786 117),Z6770,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z270,(R Z4003 u78 78),(R Z7521 u64 64),Z270⟩,⟨Z1108,(R Z5034 u109 109),Z1108,Z1108⟩,⟨(R u47 Z1986 47),(R Z6078 u104 104),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6913 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z493,(R (R Z4316 u27 27) u91 91),(R Z7701 u46 46),Z493⟩,⟨(R u121 Z1271 121),Z5253,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨(R Z3260 u111 111),(R (R Z7058 u30 30) u74 74),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4767 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u32 Z1555 32),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2634,(R Z6562 u30 30),Z2634,Z2634⟩,⟨Z3495,(R Z7192 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,(R Z7428 u104 104),(R u4 Z156 4)⟩,⟨(R u4 Z976 4),Z4942,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5753 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2845 117),(R Z6808 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z317,(R (R Z4064 u27 27) u91 91),(R (R Z7591 u30 30) u104 104),Z317⟩,⟨Z1128,(R (R Z5093 u27 27) u91 91),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z6140 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6942 u46 46),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4368 u27 27) u91 91),(R Z7732 u64 64),(R u4 Z555 4)⟩,⟨(R Z1335 u74 74),Z5312,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6382,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3341,(R (R Z7085 u30 30) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z737,(R (R (R Z4804 u27 27) u78 78) u91 91),Z737,Z737⟩,⟨(R Z1603 u96 96),(R (R (R Z5482 u27 27) u91 91) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2670,(R Z6630 u104 104),Z2670,Z2670⟩,⟨Z3564,Z7241,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7298,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4854 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,Z5542,Z1718,Z1718⟩,⟨(R u53 Z2735 53),Z6722,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3864,(R Z7457 u46 46),(R u1 Z176 1)⟩,⟨Z1023,Z4973,Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z5966,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2918 57),Z6849,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4182,(R Z7644 u30 30),(R u4 Z353 4)⟩,⟨Z1175,Z5164,Z1175,Z1175⟩,⟨Z2173,(R Z6218 u46 46),Z2173,Z2173⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6995 u30 30) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z620,Z4587,(R (R Z7783 u46 46) u104 104),Z620⟩,⟨(R Z1471 u30 30),Z5373,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6470 u104 104),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3415,(R (R (R Z7131 u30 30) u74 74) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z7344,(R u65 Z31 65)⟩,⟨Z891,(R Z4893 u78 78),Z891,Z891⟩,⟨Z1761,Z5666,Z1761,Z1761⟩,⟨(R u53 Z2758 53),(R (R Z6747 u64 64) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z230,Z3886,(R Z7497 u46 46),Z230⟩,⟨Z1077,Z5012,Z1077,Z1077⟩,⟨Z1969,Z6034,Z1969,Z1969⟩,⟨(R u121 Z2938 121),(R Z6888 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4258,(R Z7681 u64 64),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),(R (R Z5213 u27 27) u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2219,(R Z6278 u46 46),Z2219,Z2219⟩,⟨Z3206,(R Z7036 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4740 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1498,(R (R Z5429 u27 27) u91 91),Z1498,Z1498⟩,⟨Z2598,(R Z6533 u30 30),Z2598,Z2598⟩,⟨Z3456,(R (R Z7163 u46 46) u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R Z7388 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z941 u27 27),(R (R Z4922 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1805,Z5716,Z1805,Z1805⟩,⟨Z2806,Z6777,Z2806,Z2806⟩⟩,⟨⟨(R Z279 u78 78),(R Z4010 u78 78),(R Z7535 u46 46),(R Z279 u78 78)⟩,⟨Z1115,Z5049,Z1115,Z1115⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6098 u64 64),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2954 57),Z6919,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4330 u27 27) u91 91),(R Z7708 u46 46),(R Z518 u27 27)⟩,⟨Z1302,Z5266,Z1302,Z1302⟩,⟨Z2270,(R Z6334 u46 46),Z2270,Z2270⟩,⟨(R u112 Z3293 112),(R (R Z7064 u46 46) u74 74),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z719,(R Z4779 u78 78),Z719,Z719⟩,⟨(R u32 Z1562 32),(R (R Z5463 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2645,Z6570,Z2645,Z2645⟩,⟨Z3503,Z7197,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R Z7434 u30 30),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z4951,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R Z5767 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2890 120),(R Z6819 u30 30),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z327,Z4084,(R (R Z7596 u30 30) u64 64),Z327⟩,⟨Z1137,(R (R Z5100 u27 27) u91 91),Z1137,Z1137⟩,⟨(R u57 Z2102 57),(R (R Z6154 u46 46) u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),Z6960,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4469,(R (R Z7740 u30 30) u64 64),(R u4 Z563 4)⟩,⟨(R Z1339 u74 74),(R (R Z5318 u27 27) u91 91),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u47 Z2415 47),Z6402,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3355,(R Z7096 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z745,(R (R (R Z4811 u27 27) u78 78) u91 91),Z745,Z745⟩,⟨(R u32 Z1614 32),(R (R Z5494 u27 27) u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u120 Z2693 120),(R Z6650 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3589,(R Z7248 u30 30),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z7303 u46 46),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4862 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z5553,Z1734,Z1734⟩,⟨(R u117 Z2740 117),(R Z6732 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3874,Z7463,(R u1 Z188 1)⟩,⟨(R u53 Z1041 53),Z4993,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,(R Z5990 u30 30),Z1924,Z1924⟩,⟨(R u57 Z2926 57),(R Z6855 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4195 u27 27) u91 91),(R (R Z7648 u30 30) u46 46),(R u68 Z371 68)⟩,⟨Z1179,(R Z5171 u109 109),Z1179,Z1179⟩,⟨(R Z2184 u74 74),Z6236,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7003 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z637,Z4604,(R Z7792 u46 46),Z637⟩,⟨Z1475,Z5389,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R (R (R Z7136 u30 30) u64 64) u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3713,(R Z7352 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,Z4904,Z899,Z899⟩,⟨Z1765,(R Z5672 u109 109),Z1765,Z1765⟩,⟨(R u53 Z2762 53),(R Z6754 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z243,(R Z3982 u78 78),(R Z7508 u46 46),Z243⟩,⟨(R Z1098 u30 30),Z5019,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1973 u104 104),Z6046,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2942 121),(R (R Z6897 u46 46) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z450,(R Z4282 u109 109),(R Z7689 u30 30),Z450⟩,⟨(R u120 Z1224 120),(R (R Z5220 u27 27) u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2230,(R Z6292 u64 64),Z2230,Z2230⟩,⟨Z3211,(R (R Z7043 u30 30) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z706,(R Z4749 u78 78),Z706,Z706⟩,⟨Z1535,(R (R Z5445 u27 27) u91 91),Z1535,Z1535⟩,⟨Z2602,(R Z6541 u30 30),Z2602,Z2602⟩,⟨Z3470,Z7173,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3757,(R Z7407 u46 46),(R u4 Z145 4)⟩,⟨Z956,Z4928,Z956,Z956⟩,⟨Z1815,Z5723,Z1815,Z1815⟩,⟨(R u53 Z2821 53),(R Z6783 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z301,(R Z4026 u78 78),(R Z7574 u46 46),Z301⟩,⟨Z1119,Z5068,Z1119,Z1119⟩,⟨(R Z2029 u111 111),(R Z6114 u74 74),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2978 121),(R Z6931 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z541,(R (R Z4346 u27 27) u91 91),Z7713,Z541⟩,⟨(R Z1314 u30 30),Z5284,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u112 Z2281 112),Z6350,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3319,(R (R Z7072 u30 30) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4791 u78 78) u109 109),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1573,(R (R Z5468 u27 27) u91 91),Z1573,Z1573⟩,⟨Z2649,Z6594,Z2649,Z2649⟩,⟨Z3530,Z7202,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R Z7440 u46 46),(R u68 Z164 68)⟩,⟨(R u4 Z990 4),(R (R Z4956 u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z5790 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2898 120),(R Z6829 u30 30),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z332,Z4119,(R Z7617 u64 64),Z332⟩,⟨Z1157,(R Z5107 u109 109),Z1157,Z1157⟩,⟨(R u121 Z2123 121),Z6170,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6972 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4490,(R Z7749 u30 30),(R u68 Z580 68)⟩,⟨(R u60 Z1409 60),(R (R Z5326 u27 27) u91 91),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R u47 Z2419 47),Z6418,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3373,(R Z7107 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R Z755 u111 111),(R Z4816 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5502 u27 27) u91 91),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u120 Z2704 120),(R (R Z6670 u64 64) u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3595,(R (R Z7253 u30 30) u46 46),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,Z7323,(R u65 Z22 65)⟩,⟨Z859,(R (R Z4868 u78 78) u109 109),Z859,Z859⟩,⟨Z1739,(R Z5564 u109 109),Z1739,Z1739⟩,⟨(R u117 Z2744 117),(R Z6737 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,Z7469,(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),Z5000,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1940,(R Z6006 u104 104),Z1940,Z1940⟩,⟨(R u121 Z2930 121),(R Z6868 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,Z4210,Z7655,Z387⟩,⟨Z1183,Z5198,Z1183,Z1183⟩,⟨(R Z2188 u74 74),(R Z6253 u30 30),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7017,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4645 u109 109),Z7810,(R (R Z648 u78 78) u109 109)⟩,⟨Z1481,Z5417,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6498,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R (R Z7141 u46 46) u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3727,(R (R Z7358 u30 30) u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,Z4910,Z911,Z911⟩,⟨Z1789,(R Z5685 u109 109),Z1789,Z1789⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6763 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z250,(R (R (R Z3990 u27 27) u78 78) u91 91),Z7514,Z250⟩,⟨Z1103,Z5027,Z1103,Z1103⟩,⟨Z1977,(R Z6061 u30 30),Z1977,Z1977⟩,⟨Z2946,Z6904,Z2946,Z2946⟩⟩,⟨⟨Z461,Z4309,(R (R Z7693 u30 30) u46 46),Z461⟩,⟨(R u57 Z1253 57),Z5233,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2238 u111 111),Z6306,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3246,(R (R Z7049 u46 46) u74 74),Z3246,Z3246⟩⟩,⟨⟨Z711,(R Z4758 u78 78),Z711,Z711⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5452 u27 27) u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2610,(R (R Z6553 u30 30) u46 46),Z2610,Z2610⟩,⟨Z3488,(R Z7184 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R Z7419 u46 46),(R u4 Z152 4)⟩,⟨(R Z968 u91 91),(R (R Z4937 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5731 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6789 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z306,(R Z4047 u78 78),Z7579,Z306⟩,⟨Z1124,(R (R Z5088 u27 27) u91 91),Z1124,Z1124⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z6129 u30 30) u74 74),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z2982 121),Z6937,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z546,(R (R Z4364 u27 27) u91 91),(R (R Z7722 u64 64) u104 104),Z546⟩,⟨Z1325,(R Z5291 u109 109),Z1325,Z1325⟩,⟨(R u112 Z2385 112),(R Z6362 u30 30),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,(R Z7077 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z732,(R (R (R Z4799 u27 27) u78 78) u91 91),Z732,Z732⟩,⟨Z1599,(R (R Z5475 u27 27) u91 91),Z1599,Z1599⟩,⟨Z2662,Z6610,Z2662,Z2662⟩,⟨Z3540,(R Z7234 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R (R Z7447 u30 30) u104 104),(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),(R (R Z4961 u27 27) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1865 u104 104),Z5816,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2907 120),(R Z6835 u46 46),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4134,(R Z7633 u30 30),(R u4 Z339 4)⟩,⟨Z1162,Z5137,Z1162,Z1162⟩,⟨Z2140,Z6190,Z2140,Z2140⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6981 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4520,(R (R Z7759 u30 30) u46 46),(R u68 Z592 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5355 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2492 112),Z6442,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3380,(R (R Z7117 u64 64) u74 74),Z3380,Z3380⟩⟩,⟨⟨Z760,(R Z4839 u78 78),Z760,Z760⟩,⟨(R u65 Z1689 65),(R Z5524 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R Z6694 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3615,(R Z7268 u46 46),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40121 ok40121)
