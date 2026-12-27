import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s23498 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102259816349724) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 1022418279878557708) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465358) (lf 17181687902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141304224653501)) (node (node (lf 9597722763) (lf 126454441230366) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 124809335324742) (lf 3959873587) (lf 3959873587)) (lf 972895731106496662) (lf 3227941)) (node (node (lf 83418980840614172431630340) (lf 12080332852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 999902480899489806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 57731139018789) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 126457528238156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 56630687948871) (lf 104464611000356) (lf 56630687948871) (lf 56630687948871)) (lf 16980484301) (lf 9060139054))) (node (node (node (lf 1204359) (lf 117654187327516) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 15235055652) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 8191246172719034187814) (lf 6107603027) (lf 6107603027)) (lf 140203773386943)) (node (node (lf 112711552868493) (lf 138550008840236) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 81373255860236) (lf 101716973740181) (lf 101716973740181)) (lf 52232909840411) (lf 3424565)) (node (node (lf 7895918115861830975622) (lf 13690830902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309023) (lf 118757188632596) (lf 4228309023) (lf 4228309023)) (lf 1071984270166999238) (lf 3457387)) (node (node (lf 999903581552427150) (lf 786510) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7047028805) (lf 122057602613296) (lf 7047028805) (lf 7047028805)) (lf 974947) (lf 12482723845))) (node (node (node (lf 1351813) (lf 17046683676) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 2097379) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530437) (lf 972885284268736580) (lf 119311307530437) (lf 119311307530437)) (lf 3211529)) (node (node (lf 1140973581) (lf 117653784674350) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 891816089708183564) (lf 34638307581975) (lf 34638307581975)) (lf 53332690001999) (lf 3375425)) (node (node (lf 14564139161) (lf 139646433181750) (lf 14564139161) (lf 14564139161)) (node (lf 139650796044446) (lf 8191048005539336503318) (lf 139650796044446) (lf 139650796044446)) (lf 892971) (lf 3506557)) (node (node (lf 99517413531813) (lf 117654187360342) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107537483) (lf 14899707998) (lf 6107537483) (lf 6107537483)) (lf 8389566517) (lf 1106010))) (node (node (node (lf 1646727) (lf 86867459031070) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 936845486160740400) (lf 1450033) (lf 1450033)) (lf 52232775720983) (lf 3277077)) (node (node (lf 1812127763) (lf 102266661453876) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 107761669537806) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 140202699579551) (lf 3375445)) (node (node (lf 102264984453258) (lf 102261024571450) (lf 102264984453258) (lf 102264984453258)) (node (lf 8338874188302428700867) (lf 1153025968278323222) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958059) (lf 1089564)) (node (node (lf 1035920284480454790) (lf 1144040757645852762) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 14765572166) (lf 121510062301325) (lf 121510062301325)) (lf 17181638840) (lf 17046757502)))) (node (node (node (node (lf 548871) (lf 12482723868) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 1022421578547707918) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412361) (lf 855787294299766820) (lf 53331750412361) (lf 53331750412361)) (lf 1153060609606910140)) (node (node (lf 10403045515) (lf 11543167020) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1022435876628267088) (lf 12550824099) (lf 12550824099)) (lf 53332287348821) (lf 3260711)) (node (node (lf 954846693886673028) (lf 1144013269855109172) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139100905971885) (lf 1153030365788028942) (lf 139100905971885) (lf 139100905971885)) (lf 128108474179749) (lf 3490145)) (node (node (lf 122606218076311) (lf 14227767374) (lf 122606218076311) (lf 122606218076311)) (node (lf 127008023044291) (lf 12617826342) (lf 127008023044291) (lf 127008023044291)) (lf 8523735143) (lf 376839))) (node (node (node (lf 1335435) (lf 125351037190172) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 1540195) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430150867) (lf 8560118009296671146032) (lf 14430150867) (lf 14430150867)) (lf 1148555359906676926)) (node (node (lf 918828891648401540) (lf 6040240174) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447589) (lf 846759202713157644) (lf 103916265447589) (lf 103916265447589)) (lf 12765696388194831515674) (lf 3408183)) (node (node (lf 1253401) (lf 639030) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 7231862348601457147924) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 3391859)) (node (node (lf 11476967587) (lf 15435874382) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 108863999754296) (lf 13490512069) (lf 13490512069)) (lf 811059) (lf 1144026464464650316))) (node (node (node (lf 319495) (lf 10603577374) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 1022418281489170468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 1153030369009254462) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 5435957261) (lf 737326) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 7674512145478718750734) (lf 1515577) (lf 1515577)) (lf 53332689936415) (lf 3547567)) (node (node (lf 50029859676187) (lf 15301640246) (lf 50029859676187) (lf 50029859676187)) (node (lf 175926021652528) (lf 12617695254) (lf 175926021652528) (lf 175926021652528)) (lf 811083) (lf 3408255)) (node (node (lf 6641602578041397330052) (lf 14362083414) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 114361960628286) (lf 1679437) (lf 1679437)) (lf 8523800679) (lf 1106016))) (node (node (node (lf 1646725) (lf 116558836432926) (lf 1646725) (lf 1646725)) (node (lf 3288703017) (lf 138001864163396) (lf 3288703017) (lf 3288703017)) (lf 103367511432038389123694614) (lf 3227927)) (node (node (lf 14161191059) (lf 9298077846437966217268) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559987) (lf 122055320911886) (lf 105016045559987) (lf 105016045559987)) (lf 17047478430) (lf 3473751)) (node (node (lf 1279038238836817932) (lf 1135009369001033786) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 104463939911706) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1663147) (lf 837756401169678366)) (node (node (lf 2751782949) (lf 15301640288) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 14765654096) (lf 130306960629901) (lf 130306960629901)) (lf 1040507) (lf 1144001175226662940)))) (node (node (node (node (lf 286739) (lf 6040436764) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 1022421579084578838) (lf 3154485291) (lf 3154485291)) (node (lf 12396644407632368042000) (lf 8191147093527231856678) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 14093884496544902529118)) (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 1022439175700070488) (lf 31339638464533) (lf 31339638464533)) (lf 12691792317210438467608) (lf 3457325)) (node (node (lf 84022336846697872777953286) (lf 138550545711156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1135011022429913260) (lf 1153003977911222292) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1062975421309026468) (lf 3424613)) (node (node (lf 105014031999119) (lf 1035945568885194830) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575462789254) (lf 14765309990) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8523735087) (lf 98965106638900))) (node (node (node (lf 1597603) (lf 786460) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 15235334214) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 990896383437815856) (lf 14430134419) (lf 14430134419)) (lf 3252619)) (node (node (lf 81604190059559036492267526) (lf 12482723886) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846777897163571364) (lf 104463000387596) (lf 846777897163571364) (lf 846777897163571364)) (lf 16913244372) (lf 3309881)) (node (node (lf 3825410069) (lf 117653784674358) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 990893083023835156) (lf 69823216705583) (lf 69823216705583)) (lf 15638257893) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 116554675732564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 122058139484216) (lf 14027399365) (lf 14027399365)) (lf 2056403) (lf 14228168788))) (node (node (node (lf 1368199) (lf 837756396002263070) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 1044959919126413348) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330671253) (lf 1153035867104346182) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 14026940559) (lf 15435874350) (lf 14026940559) (lf 14026940559)) (node (lf 3825639465) (lf 846759202847375374) (lf 3825639465) (lf 3825639465)) (lf 52232909938719) (lf 3260743)) (node (node (lf 50031738707979) (lf 112162668904506) (lf 50031738707979) (lf 50031738707979)) (node (lf 21475295280) (lf 14765178902) (lf 21475295280) (lf 21475295280)) (lf 1958125) (lf 3539327)) (node (node (lf 8412526040113757855876) (lf 138552827412566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510062301387) (lf 17181425726) (lf 121510062301387) (lf 121510062301387)) (lf 7986798647) (lf 15435874309))) (node (node (node (lf 1384601) (lf 117658348077086) (lf 1384601) (lf 1384601)) (node (lf 11879678120) (lf 17181728956) (lf 11879678120) (lf 11879678120)) (lf 122610110881991) (lf 3277083)) (node (node (lf 12013756563) (lf 116560312827956) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 846767998940528654) (lf 105015911276715) (lf 105015911276715)) (lf 193520556818512) (lf 3277145)) (node (node (lf 52228882915351) (lf 138550948364346) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747322053) (lf 17181130778) (lf 117111747322053) (lf 117111747322053)) (lf 7315693645) (lf 1144001175697211422)) (node (node (lf 3288670245) (lf 126459138850916) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 14765719640) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2089211) (lf 12080021532)))) (node (node (node (node (lf 1204357) (lf 963886874261880860) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 1044959918186889238) (lf 3959775267) (lf 3959775267)) (node (lf 14027391120) (lf 8560118003799113007142) (lf 14027391120) (lf 14027391120)) (lf 115457101795695841518534718)) (node (node (lf 81000834017446539126980612) (lf 1144008871808598060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716796102272647188) (lf 140752723886174) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 14564384921) (lf 3244337)) (node (node (lf 118207768879251) (lf 102261024309302) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 12617678868) (lf 4228341807) (lf 4228341807)) (lf 108203214782563297027211302) (lf 3457383)) (node (node (lf 855771350710796430) (lf 737358) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5973286983) (lf 104465416306736) (lf 5973286983) (lf 5973286983)) (lf 974965) (lf 1089590))) (node (node (node (lf 303109) (lf 1144039658134208540) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 2056412) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486623812) (lf 999920075367235632) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3514795)) (node (node (lf 79174434898054) (lf 6040436782) (lf 79174434898054) (lf 79174434898054)) (node (lf 846777897163456660) (lf 17181016076) (lf 846777897163456660) (lf 846777897163456660)) (lf 53332690034775) (lf 3473723)) (node (node (lf 12416393367) (lf 1135024762163740726) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672799) (lf 140750106034196) (lf 69823216672799) (lf 69823216672799)) (lf 15638241449) (lf 3391869)) (node (node (lf 95119098552483) (lf 126458065109076) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638077641) (lf 13289095238) (lf 15638077641) (lf 15638077641)) (lf 1728691) (lf 1144031962157006934))) (node (node (node (lf 79791760605869320014184452) (lf 102265185058846) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770743823) (lf 1044959919260631078) (lf 34637770743823) (lf 34637770743823)) (node (lf 990909030104334484) (lf 140752254009424) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326223)) (node (node (lf 936845489248256140) (lf 98962086740020) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416622745) (lf 96766553096206) (lf 12416622745) (lf 12416622745)) (lf 69825364418639) (lf 3457359)) (node (node (lf 837756402512576650) (lf 9371900854828492554298) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161584323) (lf 1153012774138593302) (lf 14161584323) (lf 14161584323)) (lf 1941675) (lf 9060073500)) (node (node (lf 88859811084653856798556166) (lf 138546787385434) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 127556503011396) (lf 121509793849485) (lf 121509793849485)) (lf 17248755897) (lf 1144040758115811430))) (node (node (node (lf 1006739467) (lf 1144001175227154462) (lf 1006739467) (lf 1006739467)) (node (lf 97318323159184) (lf 1044959921273897028) (lf 97318323159184) (lf 97318323159184)) (lf 118211661586583) (lf 3359007)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029098) (lf 8191147080333092323342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892579) (lf 3440987)) (node (node (lf 34636696838159) (lf 116561923440716) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670170696942895236) (lf 140750106083354) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315497005) (lf 11543814188)) (node (node (lf 7046832169) (lf 139653412798566) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 14899970142) (lf 44535523106831) (lf 44535523106831)) (lf 208915598884980) (lf 117653515976732))))) (node (node (node (node (node (lf 155653) (lf 954865381221548060) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 15234875406) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644899552838074382) (lf 846773497975144484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 141304224522429)) (node (node (lf 10403029131) (lf 138549069316126) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 1022439174492110918) (lf 12550840499) (lf 12550840499)) (lf 999917878962077846) (lf 3309861)) (node (node (lf 117110136283283) (lf 1135006070466101300) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399665325) (lf 8191210130727875624974) (lf 103916399665325) (lf 103916399665325)) (lf 107598678076773038304280644) (lf 3375457)) (node (node (lf 10551960982613777399822) (lf 138552156323916) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98530627489893313900199942) (lf 14765293604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484269) (lf 102263507337262))) (node (node (node (lf 1335431) (lf 14362001436) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 15235072038) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 1153030367398641702) (lf 6107619411) (lf 6107619411)) (lf 1153061709118554334)) (node (node (lf 774698310208405636) (lf 139649520484396) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996995749) (lf 6051198665889813790732) (lf 103915996995749) (lf 103915996995749)) (lf 12765696389844703002698) (lf 3473717)) (node (node (lf 963853893275631750) (lf 117653516173366) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341879) (lf 14765162516) (lf 8523341879) (lf 8523341879)) (lf 1071984270166999206) (lf 3285391)) (node (node (lf 1335331) (lf 138546787385422) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 17181311024) (lf 5973352521) (lf 5973352521)) (lf 974931) (lf 12483338298))) (node (node (node (lf 1613957) (lf 94568603549726) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 2097403) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530389) (lf 999906882033008708) (lf 119311307530389) (lf 119311307530389)) (lf 3227913)) (node (node (lf 3288473615) (lf 117654187327534) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 936852085981970444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 69825498701911) (lf 3408193)) (node (node (lf 972878684850667668) (lf 786486) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 139650796044446) (lf 91269531746326) (lf 139650796044446) (lf 139650796044446)) (lf 909411) (lf 3539325)) (node (node (lf 125905692598437) (lf 14362034262) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107553867) (lf 15570796648) (lf 6107553867) (lf 6107553867)) (lf 7852564565) (lf 786437))) (node (node (node (lf 1187973) (lf 86867861684254) (lf 1187973) (lf 1187973)) (node (lf 3288719405) (lf 138001327259704) (lf 3288719405) (lf 3288719405)) (lf 48934106488855) (lf 3293461)) (node (node (lf 10134659219) (lf 9371783757939645825076) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 114358739402766) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 17047478486) (lf 3424597)) (node (node (lf 15944730714125) (lf 12482986042) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 96767358402586) (lf 1613893) (lf 1613893)) (lf 1859787) (lf 229383)) (node (node (lf 126455112851590) (lf 16912449626) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306155323533) (lf 122059079008326) (lf 130306155323533) (lf 130306155323533)) (lf 15571026104) (lf 86867458637852)))) (node (node (node (node (lf 155659) (lf 1144016568389681180) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 1022439170734014478) (lf 12416589993) (lf 12416589993)) (node (lf 53331750412305) (lf 7674701308757696561188) (lf 53331750412305) (lf 53331750412305)) (lf 1153060609606779068)) (node (node (lf 11476885643) (lf 102266124582956) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 1022439175163199568) (lf 12550824083) (lf 12550824083)) (lf 53332287348761) (lf 3309863)) (node (node (lf 954862087049461892) (lf 125356405981236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916332548268) (lf 1153035863346249742) (lf 103916332548268) (lf 103916332548268)) (lf 1062977070778040516) (lf 3514795)) (node (node (lf 105014032031887) (lf 1144030862041055310) (lf 105014032031887) (lf 105014032031887)) (node (lf 963880284776317062) (lf 104464745218086) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449927759) (lf 1105966))) (node (node (node (lf 1597579) (lf 737308) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292748) (lf 1859772) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 855787295105073200) (lf 14295916739) (lf 14295916739)) (lf 17249067261)) (node (node (lf 1171471) (lf 6442893358) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 96766418878476) (lf 103916265447573) (lf 103916265447573)) (lf 104576584825607806998102042) (lf 3424567)) (node (node (lf 1677910037) (lf 116554675683382) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 990882087907393556) (lf 34638576148527) (lf 34638576148527)) (lf 57731273498665) (lf 3424627)) (node (node (lf 12013838499) (lf 16912449614) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 114361557975096) (lf 14027399367) (lf 14027399367)) (lf 679987) (lf 117656804573262))) (node (node (node (lf 581639) (lf 1144001175226794014) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 1022425978070679588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237829) (lf 1153040264614051902) (lf 121510599237829) (lf 121510599237829)) (lf 3195149)) (node (node (lf 5436219409) (lf 139646433181742) (lf 5436219409) (lf 5436219409)) (node (lf 3825655861) (lf 1153002877996924942) (lf 3825655861) (lf 3825655861)) (lf 69825498701855) (lf 3195205)) (node (node (lf 50031738724379) (lf 15435874358) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926021652528) (lf 104463671476246) (lf 175926021652528) (lf 175926021652528)) (lf 811051) (lf 3441023)) (node (node (lf 8412490009117514285188) (lf 1135024762163822678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336231399437) (lf 118760007204926) (lf 42336231399437) (lf 42336231399437)) (lf 8523800663) (lf 15301910628))) (node (node (node (lf 1253521) (lf 9371900839435329765406) (lf 1253521) (lf 1253521)) (node (lf 3288702993) (lf 138003206340696) (lf 3288702993) (lf 3288702993)) (lf 122610110882003) (lf 3277079)) (node (node (lf 10403111059) (lf 98962489589812) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 127552879132686) (lf 105016045559963) (lf 105016045559963)) (lf 53332690018385) (lf 3178841)) (node (node (lf 1302559) (lf 1144016568389992506) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904068) (lf 114359544709146) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 9224444023323630321834) (lf 86870479028254)) (node (node (lf 3288670247) (lf 15435874400) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 122059750096976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007707) (lf 11543085084)))) (node (node (node (node (lf 548883) (lf 6443089948) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 1022425977131155478) (lf 3959791659) (lf 3959791659)) (node (lf 14027423944) (lf 8560081975002093977638) (lf 14027423944) (lf 14027423944)) (lf 14093884496544902529086)) (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716797751741530148) (lf 1044959922616074328) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 12691792317210304249880) (lf 3522861)) (node (node (lf 84023517438318590189256710) (lf 139650057355316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 138551150149804) (lf 84672327663636) (lf 138551150149804) (lf 138551150149804)) (lf 57731273252903) (lf 3457381)) (node (node (lf 122606218043535) (lf 14362001486) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035945575395639430) (lf 127554489745446) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449731119) (lf 12080685108))) (node (node (node (lf 7158066364012550996100) (lf 139646433230876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 15235416144) (lf 103915460059277) (lf 103915460059277)) (node (lf 963886882651390098) (lf 8191210149419573297200) (lf 963886882651390098) (lf 963886882651390098)) (lf 3260675)) (node (node (lf 81605370651179753903570950) (lf 1144016568389681198) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 846777897163571348) (lf 114358605185036) (lf 846777897163571348) (lf 846777897163571348)) (lf 16913244364) (lf 3359035)) (node (node (lf 5972893717) (lf 117654187327542) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705567) (lf 8191183112428646236180) (lf 69823216705567) (lf 69823216705567)) (lf 15638257865) (lf 3187075)) (node (node (lf 1351717) (lf 14227816532) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 17181376568) (lf 14564270277) (lf 14564270277)) (lf 2056371) (lf 117656804655190))) (node (node (node (lf 1630343) (lf 10603642910) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 140752723410980) (lf 26941189316623) (lf 26941189316623)) (node (lf 990910679573217476) (lf 1153040265150922822) (lf 990910679573217476) (lf 990910679573217476)) (lf 3211535)) (node (node (lf 11879456909) (lf 16912449582) (lf 11879456909) (lf 11879456909)) (node (lf 3825639449) (lf 7305586271203111387150) (lf 3825639449) (lf 3825639449)) (lf 69825364451407) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 102261024473146) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 122055857782806) (lf 1597507) (lf 1597507)) (lf 1941731) (lf 86870344319004)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 114362363281476) (lf 114912724082829) (lf 114912724082829)) (lf 7986667575) (lf 15436128358))) (node (node (node (lf 1646745) (lf 9371909846634584522782) (lf 1646745) (lf 1646745)) (node (lf 97318323159184) (lf 17181925564) (lf 97318323159184) (lf 97318323159184)) (lf 122610110881943) (lf 3375389)) (node (node (lf 14161240211) (lf 9371900851529957670964) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 8191102044336818536462) (lf 105015911276699) (lf 105015911276699)) (lf 827491) (lf 3342681)) (node (node (lf 34636696870927) (lf 139650460008506) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840344261) (lf 8191102050933888303130) (lf 125907840344261) (lf 125907840344261)) (lf 7315693613) (lf 1144001175831429150)) (node (node (lf 3825541157) (lf 9371981942711529554020) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 122060286967896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056379) (lf 102258474139676)))) (node (node (node (node (lf 1335429) (lf 14227767324) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 15234973722) (lf 11611234467) (lf 11611234467)) (node (lf 114912656949392) (lf 999902482510102566) (lf 114912656949392) (lf 114912656949392)) (lf 141304358887647)) (node (node (lf 95117487743115) (lf 125355869110316) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716797751741415444) (lf 140753059471464) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 14564368585) (lf 3309873)) (node (node (lf 118208171548823) (lf 12482723894) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 104463537258516) (lf 4228341791) (lf 4228341791)) (lf 131407277777095) (lf 3309929)) (node (node (lf 999886538786652302) (lf 139646433181774) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7047028807) (lf 114361021104176) (lf 7047028807) (lf 7047028807)) (lf 958563) (lf 1105974))) (node (node (node (lf 565253) (lf 15435874332) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 15235530846) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623764) (lf 855787295641944120) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3547567)) (node (node (lf 86871083442310) (lf 6443089966) (lf 86871083442310) (lf 86871083442310)) (node (lf 34638441930791) (lf 6493992581253686394892) (lf 34638441930791) (lf 34638441930791)) (lf 53332690034767) (lf 3506491)) (node (node (lf 14563877015) (lf 1144031961552699446) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866527) (lf 1153030366190682132) (lf 140200551866527) (lf 140200551866527)) (lf 1049465172316979368) (lf 3416479)) (node (node (lf 99517413499043) (lf 138552693194836) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638143177) (lf 13960183888) (lf 15638143177) (lf 15638143177)) (lf 137454121795762) (lf 737285))) (node (node (node (lf 1187975) (lf 9371783745845017919518) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 140752723427366) (lf 34637770711055) (lf 34637770711055)) (node (lf 990910679573102740) (lf 1153043564356943952) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178773)) (node (node (lf 1204243) (lf 12080037940) (lf 1204243) (lf 1204243)) (node (lf 101716906541208) (lf 101164599672846) (lf 101716906541208) (lf 101716906541208)) (lf 52232641437727) (lf 3244369)) (node (node (lf 86871821664394) (lf 963872581281824826) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624729795) (lf 846773497035620374) (lf 13624729795) (lf 13624729795)) (lf 1958115) (lf 102263507337244)) (node (node (lf 88859811120682653817520134) (lf 139646433230938) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301381) (lf 17181474884) (lf 121510062301381) (lf 121510062301381)) (lf 15638143161) (lf 1144040758250029158))) (node (node (node (lf 1812045835) (lf 10603986974) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 140752723673156) (lf 1466419) (lf 1466419)) (lf 122609976533143) (lf 3408159)) (node (node (lf 29139004497941) (lf 9298122882434240004148) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 1153018271159943182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1859779) (lf 3473755)) (node (node (lf 52228882882575) (lf 117661435084876) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412670172895966150788) (lf 91270471270436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16980484325) (lf 11543085063)) (node (node (lf 7046897705) (lf 9372081023002843512934) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784527) (lf 15571058792) (lf 52232238784527) (lf 52232238784527)) (lf 208915598884972) (lf 6040240156))))) (node (node (node (node (node (lf 548869) (lf 102260621656092) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 1022408384407977998) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 7231916400593078714404) (lf 1712209) (lf 1712209)) (lf 139104127525053)) (node (node (lf 11476770955) (lf 139648580960286) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 1044959921408114758) (lf 12148170915) (lf 12148170915)) (lf 999917328870719638) (lf 3211559)) (node (node (lf 117110136316053) (lf 1144013269855060020) (lf 117110136316053) (lf 117110136316053)) (node (lf 139100906021045) (lf 1153025967741452302) (lf 139100906021045) (lf 139100906021045)) (lf 107598678076773038304280612) (lf 3408225)) (node (node (lf 87421577519247) (lf 139651667968076) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217785703672605851654) (lf 122056797306916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906480301) (lf 376837))) (node (node (node (lf 1597575) (lf 1144031961552699420) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 15235153968) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 1153040263003439142) (lf 6107586627) (lf 6107586627)) (lf 1153061709118554302)) (node (node (lf 918813498284261508) (lf 12080021550) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995733) (lf 846758103201513484) (lf 103915996995733) (lf 103915996995733)) (lf 12765696389844703002650) (lf 3506485)) (node (node (lf 963857191877664902) (lf 6040436790) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228243487) (lf 122055723565076) (lf 4228243487) (lf 4228243487)) (lf 1044962122311188646) (lf 3482023)) (node (node (lf 2617548835) (lf 139646433230926) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 12617973816) (lf 7047094345) (lf 7047094345)) (lf 974899) (lf 12483354682))) (node (node (node (lf 122887) (lf 86865042849822) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 1022408385884373028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330785989) (lf 999917877149286488) (lf 121510330785989) (lf 121510330785989)) (lf 3260681)) (node (node (lf 5435957263) (lf 14362001454) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 1044938477039058956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332690001951) (lf 3440961)) (node (node (lf 1269787) (lf 138546787385398) (lf 1269787) (lf 1269787)) (node (lf 17047216286) (lf 96767089967126) (lf 17047216286) (lf 17047216286)) (lf 909387) (lf 3359103)) (node (node (lf 125906229469349) (lf 1144031961552732246) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980291) (lf 2097340) (lf 13758980291) (lf 13758980291)) (lf 7852564533) (lf 1089632))) (node (node (node (lf 1253509) (lf 10603839518) (lf 1253509) (lf 1253509)) (node (lf 3288719401) (lf 1022421581366280248) (lf 3288719401) (lf 3288719401)) (lf 52232641372183) (lf 3162391)) (node (node (lf 10403094675) (lf 918833286070501428) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 118756785979406) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 14967029918) (lf 3490133)) (node (node (lf 156132597514260) (lf 1144016568389943354) (lf 156132597514260) (lf 156132597514260)) (node (lf 55531042086981) (lf 101165404979226) (lf 55531042086981) (lf 55531042086981)) (lf 1859755) (lf 1105948)) (node (node (lf 126455045701766) (lf 17046683738) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793800333) (lf 17181491270) (lf 121509793800333) (lf 121509793800333)) (lf 140753059381432) (lf 86867861291036)))) (node (node (node (node (lf 286731) (lf 13690830876) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 15234924564) (lf 15637815465) (lf 15637815465)) (node (lf 101553310987325458780586000) (lf 6789194543922755797030) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1139548160517701820)) (node (node (lf 13624369291) (lf 112161729380396) (lf 13624369291) (lf 13624369291)) (node (lf 837768498751226002) (lf 1044959922079203408) (lf 837768498751226002) (lf 837768498751226002)) (lf 53332287332377) (lf 3375405)) (node (node (lf 954862087250813060) (lf 126455917625396) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551150198964) (lf 1153043559927758862) (lf 138551150198964) (lf 138551150198964)) (lf 1062977070778040484) (lf 3375461)) (node (node (lf 122606218076303) (lf 117653784674382) (lf 122606218076303) (lf 122606218076303)) (node (lf 1035937878814244998) (lf 108862791794726) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449927727) (lf 139646903238702))) (node (node (node (lf 1335443) (lf 139646433181724) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 15235268670) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 999902483181191216) (lf 14295916691) (lf 14295916691)) (lf 17249059068)) (node (node (lf 43433863553039) (lf 442414) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973625493) (lf 101164465455116) (lf 101716973625493) (lf 101716973625493)) (lf 139103053717709) (lf 3473719)) (node (node (lf 3825410071) (lf 14227767350) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 1153012774004375572) (lf 69823216705591) (lf 69823216705591)) (lf 1621353597059530792) (lf 3539315)) (node (node (lf 12013854883) (lf 17046683726) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 118759604551736) (lf 14564270279) (lf 14564270279)) (lf 111830139851395718072385586) (lf 1089614))) (node (node (node (lf 1171591) (lf 98966650126366) (lf 1171591) (lf 1171591)) (node (lf 26941189349415) (lf 936838889090973732) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510599237781) (lf 999920076306759742) (lf 121510599237781) (lf 121510599237781)) (lf 3244301)) (node (node (lf 9731956877) (lf 786478) (lf 9731956877) (lf 9731956877)) (node (lf 3825655849) (lf 82472901722126) (lf 3825655849) (lf 3825655849)) (lf 52232909938767) (lf 3227973)) (node (node (lf 50031738740763) (lf 16912449590) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475344440) (lf 107762206408726) (lf 21475344440) (lf 21475344440)) (lf 614443) (lf 3473791)) (node (node (lf 8412526037914533249156) (lf 1144031961552781398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 14765506622) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631) (lf 1144039658604183652))) (node (node (node (lf 1384593) (lf 963857187716382750) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 15235514556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311441748167) (lf 3293463)) (node (node (lf 12013723795) (lf 12080234548) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 17181032462) (lf 103916399648923) (lf 103916399648923)) (lf 1585320401457315920) (lf 3211609)) (node (node (lf 17044242358287) (lf 125356808634426) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747289283) (lf 14765211674) (lf 117111747289283) (lf 117111747289283)) (lf 1941613) (lf 10604290078)) (node (node (lf 3825541159) (lf 16912449632) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 127557308317776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007675) (lf 3624255516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 639004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468899) (lf 1022435872735952918) (lf 3154468899) (lf 3154468899)) (node (lf 114912656949392) (lf 1153018272770555942) (lf 114912656949392) (lf 114912656949392)) (lf 14093884496544902398014)) (node (node (lf 80999653353768227677749252) (lf 11543461932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716797751741530132) (lf 127558584336488) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 14564384981) (lf 3408175)) (node (node (lf 84023517546404981246148614) (lf 954865381221548086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 96766955749396) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798918) (lf 3359079)) (node (node (lf 122608365592727) (lf 1144031961552699470) (lf 122608365592727) (lf 122608365592727)) (node (lf 4899528773) (lf 17181229094) (lf 4899528773) (lf 4899528773)) (lf 17114718439) (lf 1135006070465789957))) (node (node (node (lf 106501) (lf 1035953265466703900) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 15235481688) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 1153025970023153712) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 81605370723245044590043142) (lf 13690830894) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 828761849185206420) (lf 14765096972) (lf 828761849185206420) (lf 828761849185206420)) (lf 138553297895628) (lf 3391803)) (node (node (lf 5973155865) (lf 1035945568885194806) (lf 5973155865) (lf 5973155865)) (node (lf 34638307647519) (lf 855787293226024980) (lf 34638307647519) (lf 34638307647519)) (lf 15638257833) (lf 3219847)) (node (node (lf 55528894341157) (lf 14227865684) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 12752224318) (lf 15638012101) (lf 15638012101)) (lf 1859795) (lf 14362386518))) (node (node (node (lf 139271) (lf 1144001175226859550) (lf 139271) (lf 139271)) (node (lf 61026184060967) (lf 138001327112230) (lf 61026184060967) (lf 61026184060967)) (node (lf 990910679573217428) (lf 1153043563685855302) (lf 990910679573217428) (lf 990910679573217428)) (lf 3244303)) (node (node (lf 14026940557) (lf 17046683694) (lf 14026940557) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 84671925010446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 52232909873183) (lf 3457357)) (node (node (lf 102815008776339) (lf 12482887738) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 127553416003606) (lf 4765294659) (lf 4765294659)) (lf 2056429) (lf 94566925828124)) (node (node (lf 56628540203047) (lf 126450683084890) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 14765555780) (lf 121509793849541) (lf 121509793849541)) (lf 17248887001) (lf 15435874311))) (node (node (node (lf 1646761) (lf 86867861782558) (lf 1646761) (lf 1646761)) (node (lf 11879678096) (lf 1022431477776384068) (lf 11879678096) (lf 11879678096)) (lf 119311441649815) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 963869282344288308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1153012773601722382) (lf 105015911211163) (lf 105015911211163)) (lf 843875) (lf 3359067)) (node (node (lf 52228882915343) (lf 112156629123148) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377247941) (lf 990893083426488346) (lf 125908377247941) (lf 125908377247941)) (lf 8389501005) (lf 94566925844524)) (node (node (lf 7046766629) (lf 139653278580836) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 127557845188696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1711436586065756268) (lf 5234933788)))) (node (node (node (node (lf 1597573) (lf 1144030862041055260) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 1022418280818081818) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 8191210143922015158310) (lf 1728595) (lf 1728595)) (lf 141304358887615)) (node (node (lf 112709673787531) (lf 126455380754476) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447603) (lf 78074720927756) (lf 103916265447603) (lf 103916265447603)) (lf 14564368537) (lf 3375413)) (node (node (lf 118208171532435) (lf 1144016568389681206) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341883) (lf 107762072190996) (lf 8523341883) (lf 8523341883)) (lf 128108608413863) (lf 3359083)) (node (node (lf 999903581552459926) (lf 125351037239374) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5436416069) (lf 118759067680816) (lf 5436416069) (lf 5436416069)) (lf 958547) (lf 139646903238710))) (node (node (node (lf 1155205) (lf 1144040757645852700) (lf 1155205) (lf 1155205)) (node (lf 130304812916909) (lf 16846143582) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544308434414017740820) (lf 120959031279678) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3383707)) (node (node (lf 86871016292486) (lf 639022) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638441930775) (lf 846767998806310924) (lf 34638441930775) (lf 34638441930775)) (lf 69825498701915) (lf 3522875)) (node (node (lf 12416393365) (lf 6443188278) (lf 12416393365) (lf 12416393365)) (node (lf 12819316894) (lf 1153040261795479572) (lf 12819316894) (lf 12819316894)) (lf 909421) (lf 3441021)) (node (node (lf 125905692565667) (lf 139652204838996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 14497054808) (lf 1663051) (lf 1663051)) (lf 8389566565) (lf 1089626))) (node (node (node (lf 1253511) (lf 112160789856286) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1022418282294476848) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1761367) (lf 3195157)) (node (node (lf 1543675923) (lf 1135006070465806388) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 12617629710) (lf 1531963) (lf 1531963)) (lf 69825364418591) (lf 3260753)) (node (node (lf 102265185853586) (lf 117660227125306) (lf 102265185853586) (lf 102265185853586)) (node (lf 14161600707) (lf 846777895082197014) (lf 14161600707) (lf 14161600707)) (lf 2056431) (lf 6442680327)) (node (node (lf 92370185240710) (lf 15301640282) (lf 92370185240710) (lf 92370185240710)) (node (lf 114912724033677) (lf 114362497499206) (lf 114912724033677) (lf 114912724033677)) (lf 17181769944) (lf 16912523388))) (node (node (node (lf 1812062219) (lf 1144001175227203614) (lf 1812062219) (lf 1812062219)) (node (lf 3691421747) (lf 1022431477910601798) (lf 3691421747) (lf 3691421747)) (lf 999917878962176198) (lf 3522847)) (node (node (lf 46732801187861) (lf 9371909858729212428340) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 7674674275065304383502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1859747) (lf 3490139)) (node (node (lf 52231030431767) (lf 13690945612) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412670172896167501956) (lf 96768029491236) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15906676941) (lf 11543830572)) (node (node (lf 11342766245) (lf 139654889193596) (lf 11342766245) (lf 11342766245)) (node (lf 52232104501263) (lf 2097372) (lf 52232104501263) (lf 52232104501263)) (lf 1711436586065756268) (lf 442396))))) (node (node (node (node (node (lf 90119) (lf 102261024309276) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 1022418280012775438) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412365) (lf 1153018272636338212) (lf 53331750412365) (lf 53331750412365)) (lf 1153060609606910172)) (node (node (lf 13624254603) (lf 98967589650476) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 140752723689542) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 3227943)) (node (node (lf 810731505810817156) (lf 12080382004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021037) (lf 990900779202691086) (lf 139100906021037) (lf 139100906021037)) (lf 107598678076771388835266596) (lf 3440993)) (node (node (lf 105014032031895) (lf 116554675683406) (lf 105014032031895) (lf 105014032031895)) (node (lf 127008023060679) (lf 96768163708966) (lf 127008023060679) (lf 127008023060679)) (lf 1957999) (lf 1089582))) (node (node (node (lf 1204363) (lf 6443188252) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 15235219512) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 846777896827027504) (lf 6107586579) (lf 6107586579)) (lf 1153061709118423230)) (node (node (lf 918828891447050372) (lf 1144013269854748718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 7231790286609372577804) (lf 99517816152213) (lf 99517816152213)) (lf 12765696389844702937114) (lf 3522869)) (node (node (lf 963857191810515078) (lf 6443089974) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 17181081620) (lf 8523341871) (lf 8523341871)) (lf 1071983720075411622) (lf 3359091)) (node (node (lf 11208532131) (lf 15301640270) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 104465953177656) (lf 7047159881) (lf 7047159881)) (lf 811091) (lf 13691297868))) (node (node (node (lf 188423) (lf 837756396002197534) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 1022413883442593828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330785941) (lf 17181671612) (lf 121510330785941) (lf 121510330785941)) (lf 3293449)) (node (node (lf 3288473613) (lf 6443188270) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730988573316399126) (lf 140750105968652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 69825498701903) (lf 3522881)) (node (node (lf 32437673631771) (lf 139646433230902) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228325425) (lf 101165136543766) (lf 4228325425) (lf 4228325425)) (lf 909355) (lf 3383707)) (node (node (lf 125906229502117) (lf 1035945568885276758) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 108864402407486) (lf 13758980235) (lf 13758980235)) (lf 7852433461) (lf 786439))) (node (node (node (lf 1384581) (lf 1144001175227056158) (lf 1384581) (lf 1384581)) (node (lf 3288719377) (lf 1022439173552586808) (lf 3288719377) (lf 3288719377)) (lf 103367511432038939215151174) (lf 3211543)) (node (node (lf 12013707411) (lf 112162266251316) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 14765113358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 139652943757470) (lf 3424599)) (node (node (lf 156132597514252) (lf 12483035194) (lf 156132597514252) (lf 156132597514252)) (node (lf 97926090784102505085681668) (lf 12617728026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2056395) (lf 139646903238684)) (node (node (lf 1384489) (lf 1144052852273938522) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 118761215164496) (lf 130305886822541) (lf 130305886822541)) (lf 1024123) (lf 10603446300)))) (node (node (node (node (lf 548875) (lf 116553870327836) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 15234940950) (lf 15637881001) (lf 15637881001)) (node (lf 12396576851988690042896) (lf 846773498109362214) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089087)) (node (node (lf 7453250302387237781643) (lf 11543363628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 999917871176597592) (lf 1482805) (lf 1482805)) (lf 12691760790363645214744) (lf 3440941)) (node (node (lf 47832447049751) (lf 9371981916323250487348) (lf 47832447049751) (lf 47832447049751)) (node (lf 138551150198956) (lf 82473304375316) (lf 138551150198956) (lf 138551150198956)) (lf 8707908163813707907236) (lf 3391845)) (node (node (lf 122608365592731) (lf 117654187327566) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466154191170060422) (lf 118758396592166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735119) (lf 139647037456430))) (node (node (node (lf 1597587) (lf 125351037239324) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 15235317828) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 140750106263600) (lf 14430134467) (lf 14430134467)) (lf 3195139)) (node (node (lf 43433863667727) (lf 139646432886830) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996881045) (lf 12617613324) (lf 103915996881045) (lf 103915996881045)) (lf 14832795852) (lf 3277113)) (node (node (lf 5972893719) (lf 1144030862041055286) (lf 5972893719) (lf 5972893719)) (node (lf 34638576082975) (lf 990888684977258516) (lf 34638576082975) (lf 34638576082975)) (lf 1621353596925313064) (lf 3252619)) (node (node (lf 12013887651) (lf 117661971955796) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 14765457464) (lf 15638012103) (lf 15638012103)) (lf 2056419) (lf 1105998))) (node (node (node (lf 1237127) (lf 9371756724247253647390) (lf 1237127) (lf 1237127)) (node (lf 26941189349391) (lf 124809335046180) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307415701) (lf 8560181070686570725444) (lf 119311307415701) (lf 119311307415701)) (lf 3260685)) (node (node (lf 11879456911) (lf 15301640238) (lf 11879456911) (lf 11879456911)) (node (lf 3825655833) (lf 6124994650483552600078) (lf 3825655833) (lf 3825655833)) (lf 69825364451415) (lf 3342661)) (node (node (lf 50031738707987) (lf 17046683702) (lf 50031738707987) (lf 50031738707987)) (node (lf 21475344432) (lf 118757322850326) (lf 21475344432) (lf 21475344432)) (lf 109412288176133264657432618) (lf 3506559)) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531386436) (lf 122058542137406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7986798679) (lf 1144039658738401380))) (node (node (node (lf 1646737) (lf 963857188119035934) (lf 1646737) (lf 1646737)) (node (lf 97318323159184) (lf 138003608993886) (lf 97318323159184) (lf 97318323159184)) (lf 119311441748119) (lf 3326231)) (node (node (lf 14161207443) (lf 954862083492184116) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 7674584203072756809742) (lf 103916399583387) (lf 103916399583387)) (lf 193520556818520) (lf 3227993)) (node (node (lf 34636696870935) (lf 126456320278586) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840311491) (lf 122056126218266) (lf 125907840311491) (lf 125907840311491)) (lf 8389501029) (lf 10604306462)) (node (node (lf 7046766631) (lf 17046683744) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 17181573200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2072827) (lf 376860)))) (node (node (node (node (lf 1138821) (lf 139646433083420) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 1022439171270885398) (lf 3959808043) (lf 3959808043)) (node (lf 14027423888) (lf 846777896155938854) (lf 14027423888) (lf 14027423888)) (lf 14093884496544365527102)) (node (node (lf 81000833945388945089052676) (lf 11543511084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568007182266614972436) (lf 17181728988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14564384969) (lf 3457327)) (node (node (lf 84023517546408279848181766) (lf 102260621656118) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341815) (lf 101165002326036) (lf 4228341815) (lf 4228341815)) (lf 108203214782563847118798886) (lf 3408231)) (node (node (lf 122608365592719) (lf 6443188302) (lf 122608365592719) (lf 122608365592719)) (node (lf 5436416071) (lf 12617908272) (lf 5436416071) (lf 5436416071)) (lf 17047609574) (lf 1135006070465789959))) (node (node (node (lf 172037) (lf 15301640220) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 1859804) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1153029268558086192) (lf 48933972254741) (lf 48933972254741)) (lf 3416479)) (node (node (lf 711647915559436422) (lf 117653516173358) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 846776247694688404) (lf 122055186694156) (lf 846776247694688404) (lf 846776247694688404)) (lf 1826911) (lf 3440955)) (node (node (lf 10268893333) (lf 14362001462) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672815) (lf 999902481302142996) (lf 69823216672815) (lf 69823216672815)) (lf 15638241481) (lf 3375485)) (node (node (lf 88253503491431971867082756) (lf 1144030862041153620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 13154877508) (lf 14564335817) (lf 14564335817)) (lf 1859763) (lf 14362402902))) (node (node (node (lf 335889) (lf 837756398552432670) (lf 335889) (lf 335889)) (node (lf 34637904994319) (lf 1022421580158320678) (lf 34637904994319) (lf 34637904994319)) (node (lf 972894631594852500) (lf 999920077514719312) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260687)) (node (node (lf 14027202705) (lf 963869282075590708) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 91268994875406) (lf 12416622761) (lf 12416622761)) (lf 69825364451359) (lf 3408207)) (node (node (lf 102815008776331) (lf 116560715481146) (lf 102815008776331) (lf 102815008776331)) (node (lf 13356277955) (lf 17181098006) (lf 13356277955) (lf 13356277955)) (lf 1941707) (lf 8925855772)) (node (node (lf 88858040197222780681601030) (lf 786522) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 122058944790596) (lf 112713566560397) (lf 112713566560397)) (lf 17248886969) (lf 15436144742))) (node (node (node (lf 7379454317793767374980) (lf 10603937822) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879645328) (lf 124809335308356) (lf 11879645328) (lf 11879645328)) (lf 122609976631495) (lf 3522845)) (node (node (lf 1220629) (lf 963869282746941492) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 7674638246268285353998) (lf 102816351084699) (lf 102816351084699)) (lf 1876195) (lf 3391835)) (node (node (lf 52231030431771) (lf 13690847308) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412634141899923931268) (lf 8191183115727181119514) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389500973) (lf 837764097616855084)) (node (node (lf 3825606697) (lf 138553901154406) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 17181638744) (lf 52232238784583) (lf 52232238784583)) (lf 1711436586065756268) (lf 116553870131228)))) (node (node (node (node (lf 1138823) (lf 117653784674332) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 1130525562596212762) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 1153025969352065062) (lf 5839167571) (lf 5839167571)) (lf 141304358756543)) (node (node (lf 112711552835723) (lf 9371981911925203976236) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740197) (lf 846754804666581004) (lf 101716973740197) (lf 101716973740197)) (lf 977398781112287384) (lf 3391797)) (node (node (lf 711652314142883974) (lf 963882476215304246) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309039) (lf 108861583835156) (lf 4228309039) (lf 4228309039)) (lf 131407143297191) (lf 3391851)) (node (node (lf 999903581552459918) (lf 126450683084878) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5973286981) (lf 14765391920) (lf 5973286981) (lf 5973286981)) (lf 958515) (lf 139647037456438))) (node (node (node (lf 1220741) (lf 16912449564) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 15571116136) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237843) (lf 999903583498125374) (lf 121510599237843) (lf 121510599237843)) (lf 3178761)) (node (node (lf 1187857) (lf 14227767342) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 8191183108030599725068) (lf 31339772698647) (lf 31339772698647)) (lf 53332690034719) (lf 3350935)) (node (node (lf 14563877013) (lf 737334) (lf 14563877013) (lf 14563877013)) (node (lf 17047216314) (lf 84672461881366) (lf 17047216314) (lf 17047216314)) (lf 893003) (lf 3473789)) (node (node (lf 125906229436579) (lf 9372081013107238862932) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302231115) (lf 1802428) (lf 5302231115) (lf 5302231115)) (lf 8389566549) (lf 737287))) (node (node (node (lf 1384583) (lf 963857187447881758) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 1022421580829409328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 52232775721031) (lf 3227925)) (node (node (lf 1812111379) (lf 837768492777685044) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 104463134605326) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 69825364353055) (lf 3342673)) (node (node (lf 102265185853578) (lf 9371909862027747311674) (lf 102265185853578) (lf 102265185853578)) (node (lf 14161633475) (lf 882808891124514838) (lf 14161633475) (lf 14161633475)) (lf 1958091) (lf 229381)) (node (node (lf 1035920284480454790) (lf 15435874394) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960662733) (lf 118760544075846) (lf 130306960662733) (lf 130306960662733)) (lf 17181769912) (lf 17046741118))) (node (node (node (lf 2885902347) (lf 125354929586206) (lf 2885902347) (lf 2885902347)) (node (lf 3959857203) (lf 1022435875957178438) (lf 3959857203) (lf 3959857203)) (lf 999917878962176150) (lf 3195173)) (node (node (lf 83418980732527781374738436) (lf 98962489688116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224218816401005428890) (lf 972880883135217678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1876069) (lf 3539291)) (node (node (lf 52231030431759) (lf 13690994764) (lf 52231030431759) (lf 52231030431759)) (node (lf 1630279) (lf 12617809956) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 1144008872278605868)) (node (node (lf 11879653543) (lf 15234859020) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465414) (lf 127558247841886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141304224653533) (lf 139646432886812))))))
set_option maxRecDepth 524288 in
private def p23498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34961fc84630f55197639a865c9a47037408949959a4612e425d84bd1329348e69189a5099a2732691c4cf09a6263a4e0c99709b22702690c9c50982266a4c6c4c3098e263268fc13b023d0b16162874b0d571cc43554cc98b8a1cae398872b0b591a7e39d869e8ddf1cbc37746518e66194228ac5cf08ce332428a464b8e6a192a351c3b70bb919fe33f86408c8b1c6435144938926016432286f08f9f190c39786da8d031cbc34047cd8f9a1f3c03b4d1d828201da37ec4950961057e2e584cf0846129437e870b0d761d3c17185470c3105760af802702b931e663685bf18f1346e1718d1709553466145828919c9345e35e86c90dfd34562f885950c490b1e2e982c68c2f17ac25e831d0c2d1b9e39886e69a271b2435e4cc38d5a1c6639287188e8b17b41968cc28c271d1435985e90c26169416f4d118e0a13ba687c70d0e6d34362f68317198531c62f6831b029a31ac170854d18e1342e21184b9094534262f6814d097e129a635c31b18d5332e39d87048b9313d466545898b92162430842c7821e0b1a683c3810a2934161da8076998b191402c46b18e021ac2390c63d0c21153e390854e8c6f18dc39c463d8bd61d143a4863d0c6e1cdc37b8cc50a7e17ea681c37507d534063a386f499ff17a430b4cfd8b1e185a67dc5e70aee098c2fd834f19f31ce439d86c28e13173430a46398c721c2267bc0eb024d33d637a863d0e0613c2679c42b085a00ca13ac5f3067618a2138c27500da09c2678c5910bd2173419b86128a3313d428c4cef840607f428641df89f213f40ef471d8c7a1c742a7471f8a9e097438f873b0d2933b62a787370e8e1c72675c6390df917d626985e919d217d439b863d0dea1d1464b4ce989a60f0c2c785e90b32167430884170945339e39d86f699cb0f1c1e28032882f105c37b4ce3805e056a670c5bb19bf02341af80f30065337618385830485336e27d84fd006533662e584d90c211b5639286d499af05540ab803299ab16146584cd38bd2184a668c4f70af61432667c4f70afe32c2666ccbf0e892f661838bd898df31bc2a74ccb87021462664c7190e4a1ba2663c0d304ed33162f584a30b3a17e2661c28105bd18462f4861099831bd465fc7470e6d1a5e392869683bb01440ee46458e46191265ec357071932ee02881ff03b9028e01e823b014503a607480e70b752f9e14182f897bf16e423e446b88d616ea5eecbdd17be0e5c5f34bf597da2fd41d28be697db0e9c1d18bec97bb0e641d18bdc997300fc09e8076996f13e428f856a9967014c6594bd983fe07f41214bd397a62f641ce8bec996b28c41cb8a3299670d6c1c54bd3874a0e845e94cb18be608742b54001801e000421b836696f707ac0f88b7a972707ac0fc8b9296fb07e40fa8b7c995f03940834cad81ca04f40834cab88ee16ea654c3ab0831329e02983af00ed329611d8278994713e4650c5f10b75327e11f8c8c993b32340528c958b0a090a646c03d014519fe39a867e991707f402881a703c1320e5f685d717dd1ad635a873b0cf517f631e87370bf932062f386b30d7618f431c87370dfa1294253859d18f314fc2fe4c75865e02bc0c14c718b5612a2630c5ef0af618224fcc5e90b9a0ce430c47d581c6042a3e8c06b093d18c631889de8e1b1d1c35944178c6e1d22209c41300de105a318c83b13f231c431e86c10e6e18c40a2814b12de1c3446883270be61a64646889d043a0c02386c5f30bd20c544688c8d0d32227410e82ff060e320a34cc263069d18c64fc883b18e218f438186c10ce61c344b784bd0bd21f443ea831d09e213bc0b28167069e0d341d18133019207dc02c86430c621a6436d8c6104da164410b861718fa0b8a630c0c9097a17a464a8093094e0f0c207470d93f231c431e87370e1a322c4fb470d93f220ec638863d0e1a1c0c3608673097a31e42778487191a318418383050c0605940b3889d121a03dc07e80931372260422d836306ea27c427985c50ae631d2630c5f3097a17a4630831519021d2431b86f7094a129c21083c11372260425685810c193236141890d12960c8c63fc2cb069931e62f9883b18e218f43398c8d060e0c140b3889d121a024c63c8c7f130132363048c8d0c1531fe2c0860698e312f43a28c7f18e1326e14182b6992b084c37e86390d761bdc31b8749063a325264cc4f70a15325e2f4858f078618442d184a2992b17a416f85a50c2a12f44ef46c78ea20d3c31dc63b0d8d324e1d985dc9923318c3814c8f868a2ed2646c5ff178906060878180991717a4632889d0bf217ec2e085bd0b7e15b42ba890d13e226e44c08c89838e321e27b83750a2132162e085770bed320e4fb85f90bf617042bb890d06062272640c5e90c2a31fe2e6894a98e70b842cf8c7298fb1d2463dc73b0d6931e60b2816701fa024c4dc84ad130131de13f82de98eb06d42834c7385c615042fb4c718bd218442c888d098c317cc63082f898df1cec38f4c6d8bd610842514c6b8bd605341714c6984c61644193834b0c26319e3608c638e8e1d12630c5f305f6051410e889d0bd631844fb8c650e6e18f437a8c63094d31962bb85fa98c70f0c4d44c618be60bec0a285590bd6318425384a5078210844c089b9095a1832630c21d113a234437a863d0d82098c1a788d1063e252a62fc09302cd3176035807104f1) (q (ReplayFast.packedGroup 6 0x31b46758d010e821c0c38a84f11112101c49085850bf217042df85bd11b624b464489489b0f168c2cc8d859ad6128a373c20b05b5119e23386e70df1360e09e81068693098c1a44d81811202f26bfc5ef125212dc42983c305b60c1414e8309123616ec444831b029a084c20e8bd89afb03a40834d7b98f23192625c1c705612d865b08463189535e62bb85f69a2324fc24488531ad21d1e6888ce70c6e1d1a329c62f0ca535de24c85e09aeb03f446d4d038afa340a6b9c5810c0d35c604480b68e370f0438d4c6d98da129a6b7c5750bed35b62be8375193135ae66085f89ad313244944d67998217da6b2c5810c1135862c084ad0c0d348e1e084a28a2b214c28a892909aa24fa64bc4ad06f1145628a88531aa624b464b88ac9a3702bc5764c979a1624a40578325192d342e4948d3d127d341e69e8d010e0613ba65fc20d0a75329607e892c993b0f0c2514c978dfe19f449f87fd0292060a63cc43918ef1b3c37c4c7382920f0425340bb819e02ea637c2110a9d31b60a487fc92970d5c1c74515926e214c2f085df0a2a136c49445158a52252c28a88ac98d331bc38b4515890e24dc2c68d610a2a0e044944c65878231b25ecc5ed1a35145627a851482bf17b40af47478bce31e239dc03d19391cd62f38c728e6317a4634450b89ee142a397c5cf1a0d1cb62698c968e4f17b463b4725808e348a391c5e9197d1c6e2f58d0a8e2b179c632470f82720b6a385c58317b11c262f4870880030e7c000470181a63292171c5ed05c5140e2798502836f00e40db436780760d9a1b4c03b06d1026601a8098812b00d404a4097806a025a08ac0470229044e0238112822f011c08b4111808e0442080c037020102c602280b08167011405940b5808a02d20ecc04903b1076e02481da83af01240eb436b80760daa07fc03701fd0e1602583848707012c1c146158bd21852372c73b0e1d191e3a386468dbb1d1c38a46798e8e19e2319c7230c651a2639186888c9f1c8c32746578e46195a368c7230db91b3639186d08d931cbc36646878e5e1a1a334c72f0cd1197e397865e8d4f1b2435346938d921a4a33ec6c90cf919de36486768dc71c2c37246758e1619d22a7c7250a9d1a8639886a08d9f1cc437146bf8d7e1b3a379c6bf0de51b7e35f86de8da71afc36946cb8e021c6a34dc7010d351a2e380868a8d071c04341462f8e6a18ba324c7350d9516b639685ac8c8f1c9c2d640598c920162320c64700b118fe32080588c6b18fc02c40158c6a0052319c633002918be31780148d7b1af436487510c311bde26b8333029a0b842d585e905c615342d285470c321d2439d86f7095533f62f48cfc85bf17b416f42e78bda0b9a170c5ed05c10b962f682e48bf7179c2fd46198bd21862253c5eb094d12ae2f584aa894717ac25144a58bd61292254c5eb0951141e27985069ab7014c6ad4d1f809e347a6b1c1fd03b9028e06980a299df13dc6774cbd80a632f266ec21d19b933de0278cf699b3163c66c4be78be62f9a656c03f195932be01f8cae83c301440f041e580a207921c7c053071d0e4e0298392871b014c1c6438b80a60e2a1c8c0530721189e2f886268c4b17c431246238be2188a314c5f10c51078e02881e2839701040e543018be60c02305c5ef0c15029e01e80a6814b00f405241b189fa06c21b0c4fb06c1042e01f810a821300fc0844107807e041a05cc04d017102f602680bc8a4f13e429347d5807e1f52090c04f0241048e0278122824f013c0934125809e049205dc04d017502de02680b6815300f4054411f809e047a086c03f0219143627b850c8a4b13e4292452389f2148a290c4f90a41072602081c883a301040e841cd808207320e7c041039d0dde021837686f7010c1bd437980860de21bec04306f90be62f982f885f717cc17d42fd8be60bf217fc5f305fd32162f38c848a1f13dc287451189ee1442306c5ef0c1918262f786088c0f17bc3034d478082351a0efc05103bd3586211893e9abf234c13188a09abb159411182210b76309e21784310065303e2b28563011e336a5adcc0f184e0afc5ad4d5b86b60e326acc4f70a1a177c1038d4a9aaf15cc0da822886bb0d746aac053090510061df840708012c165828253183d142e649850a9aa712542f0435d890611fc1ae838c9aa310a422b4d4f827604e42f04d4d893212026a5c5dd0bbe050416d4d49888a16ea6a3c05f004607326a2cb6d16a205b45734d43803e00840ad4d41893617722fec5e70bf9145e27a858d0ba2145a665c2170c270cc4309473999961ce228bc1d50a2d184e2c885e70c2534fe2de856f0bef179c2fb46918e4a1a4269ec3c318d934ee0b18a1a9a7300fc0208c9a9a6f2d8c58a8163155534d6633834c9a67085c68645f98bce17e263bc21718ed08b6116856a95732c9c55c816316e132fe21184cf0949184e2fb8cbf0c251b6639286d89a63133c30846b3955e058c5b345fd8bfa1aca697c7430c760d2a282c1b50a09330e14685ba8e23330c696468f84263432282c5c509e615cc13182110a0a08a438887310d1d34b613e82cb058534ae34b86b894b307a452c4d2985220d2237ac70d0d8113b637a87470e0613b23e7c49508f91c4e39287128c871cbc32180588e671f3c02c467f80b219fc0db46658e661992693c7190df51ca639d87290b59) (ReplayFast.packedGroup 6 0x1fc43f582cb0b8e09f4149829504c634a25b5cb6b0dfd346e6ae82f896d719dc5b54c5f8c06187c5da4b6b82d61d84272862b02d604941908b6b102a346c256897718be223c6c8c3071789346e40a84af13121604304830502ca03f44764b6b82d6049468d85ef1ba61e1c70484ad1b22104c45a840716d60bcc5e44e098fde12bc45f85810c120c140b280fd114937f62e586149bf315d42fd4de181d604823b0c7611bc212c46fc8e1e8ec31d846f08de91bfa129c2d583c31c76255267dc32519f51d860b5876109d137866758e2f1c6638246f08971063618b430f8e3c9bc333ac7178e09107e05246f04e0999d638bc719862d0c3e05ac7048125064238f60b58de91c6f05745b44e0999d638bc7044735829a0c6c39a4e0982d63822719ce331bd238da71dc31b1ba938e64aa840712a138de0b58e3582ba2dc2719c16b1bc20524704883e9bc305ac0928e09135637844694e318b0618226cec4871b3938be3a7816b1c5938a62e38e289c5b389c0924e299c5223c2715c0fd108138a62e1890a9c4f0ce43844df79ad237dc0a48421103538962c88cfe9c4716fc2fc4e219b9a182270fcde3094e12b41e189aa9c3b05341724e1b86de0fba6f6c5751bd9226e2b78577113538660a48e178842129270ac3650a0d384e0e382b69c1304943b083210c5a21040a48e089c23239c20388ec9bc7378c2534e0f850635745f34e0d8786164c2014d69894a129c21083c31311346e4d08de111991d860928d1b0c36187c25884b3064217cc706814502921d843b28a2d1c1e35a41804e0f945a1d943b082831a3233541898bb49c1b139421485f3145a2da45da8e0b85da16ea68dc12509660c84704814917a2290431087ef19f61fac66a83c7102a02f468d4e0997a22dc41758bc49b2310a46c88d53092a16ec65185dd09ee362a703c24907ca1442702cd5d05fd380e2a484a29c0315d44bf4dff810200ca6fecde90949057e0a5815e9bf717042fb4df9829220fa6fbc4a3094a0f0c0a48814939f17442e989ce9beb04dc08f4df3838e14326f8c4b106ea377c28881c7120137be0ea825c9bdb15dc4464deb85060bea6f4c14d029220226f3c0691b2131be2c98c6e9bcb088c17e4de387860f044bb4de1866a374a6efc5c10bf137760938cf701da0bea6edc6470e6d307e0ea8c1e880302bc2c984009bb315a41234dd785020b826eacc8105c1374e1e180af094e060c6e8c67d0dfd373e10081e29b9b15443124ce18c3a33846584dc788521152429c283056504964298dc710a6250c49f84bf024a1ff46e5c14917822f3c5b78dc985d605726bfcd7f1251371e19288ac9b8b197431f4dc3838e37062bf85109b7f16fc6b78cc118c936f629f85f69b770c143064db984260b8a648cc9109dd36de10e82f89b6b0a0c2dd4db38b7e12242fc8c6d8e7213ba399c733081d0496274812518da18ac4a64db18e3615d46d7cceb0e8217ea6d6c21d17cd36ae1108da9844633ca6d3c085191935a6110822319e616ea636c85318da250a092c853128635a40928c009b4b14c46b64da38b2a188a6d0c5c70e55367e63184a30a8a18426cec5290bb9366e014828c9b33052462f4d758a6235d26cbcceb094935d629085250aa233bc6ba81dc999b33342fb4d87835607226bac1a70a1935061ab838a8a67343c17045038852114a092c12509d213942ca8503070e14cc2904d0b97de2f941fc8aec8a0713a4272850312511c4e10181dc8a07049468a83150be2250c49f83c309f23664281894d0bba178429882c90e2624b421485bb1a820e246cb4713896e35d46854503896e04944298d9b08ee17c42f584f90bba17842dd85290a6a14c46c3827b129213cc2b785bd0bee1cfc39e87370e261cac6808503084234241b1892d1236115c141813d05b5366e09285950be212dc27c85210a6225242b785bd0bee1cdc6808d0b094624b420e8d411aa5366609285950be213e423885210a4e14d423581ad03b9365e6b0837708ae04f46c9c0e90542041a6a0c5bb090203b46c64d1199ce128a635c5bf1add049642989431ad20494600451586ce1afc02c450b8af6181a092cd110a16253428a894300e6049449b84b700ea01bc3cc8853127e364c635892d093635026bfc4071241344628a850b129a1e646c8892d092e177429b89490b8614a425b8d0b0df61c4c688856d0b02140c1b289209a2324fc6c9807500e618245208d7e8a171454039850b126e0494688892d093601d4039806f0f3235066a08ca71b2b2fdc5f2846316ad34464a1850b1a2224da285c4b70a2a1e646c8892d0b7e142c2fb87371a02342a285c56d0ade252429b850a9b23125c03a807300de10a46a08ca7076a36421b9c57d06e632626bdc57b193131ae211807500e612246bd82db060a0c2448d8889029a084c2528d1718d535ee6308609129216042e1892106ca35ea6c9c5df077617826c8c4570902038c08f4d8f81d6363609c811e8a2b214c4a18d690a2a30026c5c20f0a75145628a84e49aeb1bfc31d834c990712243a3451590a614544a18c6d129a24a46ba892d092a35842ee8413124214a42038c829aeb214c4a18515096e24a449f8c6d129a342c680870309e213bc2038487124217742c0820f0a76182427b8d7f0ffa04f416c8d75164d36262b082fc98db24fc49483c3096e))) (q (ReplayFast.packedGroup 6 0x4820dbc1a50d161a0c0db826303ad076e024839b0a26190434581da9e6f0e441c9806f005602e2725c13f1c951f4603787d09e6b083c103850c9e6710a424a8456800b1b34662800507053c0603e80b09ce3090c12480d3014928662318a18951b022466d4a7980b609da53acf01145529661db8e7094a329d453c839d151929165228a5914a1025603d80949e6313dc27e8e44992f325c1bb4f2f826e038c0844f2d87c20292522c1f503de291253ac3a5074229d233fc1a50cfd3cae22883e506f53ca606782769e4f007c02d80a49e4b0ab47764a05809201145024f23810202e277fc3ad1dfd3c8651a8a3b09d628ca78fc2e102ca19d435d4f1d81ca042a78dc0c119893c66657805d1dc53b3e09b8ece9ddb13dc27e8eec9e2f14045174f1581723c4e19f81989e23012c0238a129e1f16d427c84fb071a1202786c2e50a9a12a2785c4f709fa08240e64f0998ee10ea783c4b91e0b108c2524f0389ee13ec22583789e033b6c51b46cb8d96190277fc4f909f611c41c7475984a609b2388c5d1063e145c0ea87108eaf1d5c3ac80769dfb0f6c1d883769df70afc5074ee3807e3b8a35fc13d02190dae02c86bf06d5106e1d880d507ba106a77cc4f709f2018402f853a9def3b842f14919863a246277ac20704893bce29d8d4a9de313644314eef89be263a776c20703993bae1f080d508352706307899513813ba65138a2105222832548c4f709f214ea50bca831522118c50b491986462462773c14912c13b9610782da9dc703940418cda9dc313dc27c8edf80e601c429d4edd889a34a276dc60314813b6637f8d1305c13b5e1e184a68ec3052c3b04ed587723b4e06b84188deb1bd41a741ad835a0a32768c57f1931395e09d8e569d9f038c0834ecd86ae0de2765c20103c13b26071813702453b1e0d381c89d8b0a2411082f88e27149c38985209d8714441048c989d8316141244ebf81a6035c1f74ebd884612aa75dc20703a13ae617f818f06893ade22b83e508a93ad618286089d6710a42dd4eb188463aba397c4f50e5d3abe2fb8cc11939191e13e85d30c8d2e6e5cd8bc9068e2eaa756c10f16a51b7636e87369a63172c6984eab895a1832754c08305f93a9e689875119a53a961918cd29d4712fc2774ea199a6151c16f4c9381e610ca1bec37d076a324a74fcd830bc13a761da83769d3714c42f14e998db20ffa6d7cdaf19393a5e16484870bc13a562ea8d6c9d270c8c3f64da98b7239fc6d482fe991316146444e9186da0d8219cc33903013a3e1418c9b056204f40844e8d87721062745c24b048e06ec10f80329d130dd422c4df38afe37ca707c5f31c1d18c631889ea823300b401381191c653a1e09c8e85824603be07780ed0b75196636986589cf739ec31a4e8381ba0402740c5510abe0fba1fac5270a750fb61fa855707d90fa61f483d90ad539fe144822105fd39f62bf850c9cf71994088816b016d39e601a80c90c6939de28d838c9ceb00b401481609ce70ee420d469b8b2a18a2136c6410d3609b248ec32706320c7c48e4e7181ae106a737c0d50831378e0388de28023044400881d69cdb082c13b4e6b875e0e4245bc463116d23062a8855f07e122e646084b9098222e2460c8c1097622da734c70d1ccf1b041a64e6580ea01b420c46a387721a8a731c0e90211398606b841900ea09da1f1c5830c190f4e1e983e30ad5110622085ba9cbf14241bc4e5d81e216ea72dc0dd01fd39660d581cc9caf11d40914e5581ca0422729c0df02c603fa728c0830149393e045815a9c9b0afc0d281da9c9711340844e498102033405b45a18b4216a4723ccd318fa0b7a722c2050399390e10381ca9a0b010c6824013998a016433586d3022a004c1c14e41886616ea2d2c5a505bd38fe0618b9a9c7b031456c452f8c821b2c2974e33984e11fa4a5c3a9129538be0d281b698eb08dc0e5432f865e085c63a86b505c538b61a282fa9a5304fc0864c5f843a0bf2333c48901fa107c21d42938cba199a05ec2931a5205ac05e8c5f0c0627940928339176a05ac1a24df18106056a694cc5f052602f44f2816b065238b43a8863b024a38bc5e24c5f852602f46f8873718c638b2362c16d15bd0a563508294817b0a4c05e816b024a0c8462f899902d6049419089d70d8a12b4694897c8d8b20ac25789b30b02182471983050d8a24043508e3b8b8e0b2c13e8e3581fa0a524bdc40712f502f60b584e5052605ac6f884b109661d0c214863b017a187c09285f3064231fc5168db5120102f64cc816b1482232419280af17a21a645768621112a02f41e38cd49c5b05ac71689e49c671824717c8c9060a0c1c480889505960d226f8c9e309661c542fd8d3f112a15b46f889dc9c3f16fc6bc4e1585fa15843124de98ae238523b0c27f05c10a4e149816b0ec237a4704c329063625ca6f4c3411c791d866f487609bef0c840924de98c5605ac1498de91c69378e0358276887b03f421e429382d60a4c2744401998a10026e9c591119919ce68086729ad3098c5d14b6b9aca12ba200c6f1091d0a4e3b0862b0ec20a4c200814910622dac256880d102a34a6209840717dd2dae1498df68e0f1c1c27744019bc612b46b4429396d605240b581250ec218ac41886ff0c761be435086fb0db20c843b088150fde10044068581095a206c3048305060e) (q (ReplayFast.packedGroup 6 0x411e2708626a08b051c1975043828e2dc2820ccf9069940b681683009f3f085c7cf8d0ca07f16a4394503d89c209d281dc1990c3e066a683c4bb1a0d40e67c28feca06f0c1c6db4fb5860a3e0479e83051eea0a0c306833b0ab23ed2290c5950a4131962bd851089db101c25d84ed18c940d602180410a2140ce190834c9a7b12ec69e503180b600ca353c6a70e850d2618f8348812708441318092a05f1c342d4502d843a0c4a815c1471ff516a62a585a905bd40a60a681471059409e18082fd05060c4a812c31f0fdd408e2be83ee9197250418f88caa0430e94321501da03a2f3280fc163156940761758bbea0370efc2a750198b26153a80bc14b16a931c63868d0118e1405602880530a4d1a262b4824483af075c344866aa0270c7c4245011863e24fa421c84304c62122807c8a504c6221a806c89504c62322805c14902c940261a38bcc8a1f15f42874fe1829a3f82803c0e90215330e01780311985401637186a4a007052c800c319042e0b8a7ffc7190e5d3ff621b8bf09ff70c5c6eb4ff99a2e0b8a7fbc03106de3b0a7facce718f612a42a682e29fe7020c0b04ff186f20fb2786cd010e1a3c327f7c67702c93fb6125816096eb2dd478e8b309cd3052c43c4bff8b2a148a5aac421078612a2575cbff15d605ec5aa4b639cd2375a115c041007a09020b4c6a50cea05a2049c0930af208aa0c1c0af09aa060a5a6cba116c605c45a24ae195c205ec5a64feb969e05ec5724fe995ba2d240bd8bc09fcf2b9c5a8817b17f13f9609e8e549fc70874141830305fd36b61818dac9fc3108426a84ab878612aa1f3c3d707ce15aa7efc4f50ba207543544fdd88423f6e1e084a89fb3021c0524fd78ca2004a738ce71010609227eac0d301513ed67da82fe99c70ecc1bc49f993f20bfa36fc02b19c510360a48b6c80b3016436f840c8d3f0d3434f86c29f9b3f344514fd380a60e240194fd181aa3dda7e7c20d04f13f3613188d49f972eb41a38b9c9f93023404183f09f8f0d7c2dd4fc5884212a27e1c04f009a06827e0c0d704f10d7e1af84329c5738ac4894d1f97be347c2424fbf90960c7c42a4fbd87da0fc40218ce49f7717ac21087289f7308fc1f74ec38a223b0c0e44fb78e321462688cd310846133c68887489f6b3d4c7214fb38106029a721c2831f66039464d8e4305653ece1418e8f039601c41038109056524be34b86ac922b245418e8317125d24564ac832312293ec607181209f5f1734631870d19a6151c6864f7f8066014c7bf4fad843a090a7d5cf531cfd3ea64ab881b029626ca687c2171a7e343c6864fa78bee1cdc386831d0b9a34342a38ccc9f4b135c0a68cff0c2a151c2a285a317b13e8e1d7838a9c8b16147608e45048d3d4e014802d02b53aa6014821b1ce1021605380851d511a4e6ab86930e8533366668cd28e4f37ec68787269c0b17cc7024d1b8be6346a703c57d1c0d000e1cc8002836f07cc0db4df5872a3d4a336c12d0cd9076e0f781da94f3017c53c4daf897636ba6aec5f31ab91d162e687448673137419c411980ca04622d0c0e31be9150e2a185a0990712e46414fa185023e827bfc5950e253cb60628f2c9e73031c79c438587420e1279dc12f1e7538a621a8e28817b12dc05e4e278996389a11bc0d3046d0d9e10483669eeb0c147bf43c7878e3dd27a8c2071ea13d1e1da8f469ed7080c7b54e2f83d238ba73bc3af1ced1cbe2c5872e98eb081463a4e3f818a38fa71ec0cb1c791c9609587249e8307fc0f0470b843a1c2a380c20b0e013c8e0408f409d9b0ea47664f03819a3c8a755c3b31e053a9e2c08eaa9a830ea46a04cbd875232f23a2c32d1d4e1d127d0c213065a0b7a6b1c2871ac53e7e68987430bf13e760a584a69f370c243044f99882e18627cbc53d0a82391a7cac4e10d353e4e4a689710656234a68ec20b1a3908de102823704f11aa639486a90585045609e8e6280270e8c0658634800b035405440038096118c0098005000619ac08a4f91808e04bc3214f8f9932072a364c07500de09da1b3c5090399002601d86c90c8600241b34f8d81a63dda7c5c06b08313e2606a83e11ca13e1e06880b89f0b0234045856a9ac70a1401941a7834e358a1e7c57507820f3a6dac5f31b693e0e1d5838c9f0315ec3064f7f97ce27e62ac860c8cfb1d4467f4339867219f43a889f89ee33dc41f54f7d837a06c27bdccdb06ae16ec14480329ef313ec27b83789eef020c6464f75813e3dce10f808e9ee3161464683ec9edf06d46014e5b8256396a336c2d50cda04427a2c0791e89321e2be8c869e8b030404b4f2d80fa3d12378ccc50de2124272ec0d51e59092e0798e5c848309042ac824a9edb009c6464f6b8a3a07827b1c1631ec53da61da83789ecf0ebc1c74f6583923b440e64f6380f6025a7b0c20f00ed19b6358866c9ebf03bc0904f5d81d6048a653c081019a02923b9c209194d1dc63b9877100ed3d6e00c802100ed3d660d5828c9eaf005c00f80769eab0a7c2dd4f4983123d227a9c04b06aa14527a8c29f03993d3e1558d829e9b03cc0b04f4b855632b2043c085010e15aa7a4c4731e853d1e28483769cbf0ed472f4ec783fa3b1a7a2c3f901650e161aa8513070935c60c58d709e8704ec6f04f41819a323279fc3190e4d3cf618483e29e77118c0894f39844e0262341c13b08e6) (ReplayFast.packedGroup 6 0x281c0cb8a6709422782676c4f909fa079451144a1894233b2870cee300b63dda86dc96f03aa22ca77ec07300ea0b6a628ca7518a1144e2898a3098a343846288eab0c5a2a5a628d0db0c5a177254dc4f709f63bf2289ca230a2628fa3edc7db15352a1e09e8c5094b713e427e8eca8fb7296c2898a868f1f1e7c3ed81d50f1d43868708a751dda0aa43168a70a1cb082c7e050e1a1c229d431650e38c0618b253dc2ab0d7d294e54d8a7b0a02294a78bcf17147d438686d84f7153629ec529850113e9437e0aa815719b53ae62b285b71d720cfa86ec18f05fd212e45783211095335e2b285b709fa13ec3c688af0f1e0c5c4598cd70601436e2eb8a40a1b33adc1bb422793fe28941138a20a06313f427d80632061435e0e582a9048d34ee69d8a0ca1ab019c031826ea1a707cc0fb8a46a05f0d8c22b4475878640ba1eec3dd06ed0e3e27c84fb08ea0e3a227c44f219534be6978d3e9e2f3c5c51050d18406077a867c4f709f2431e03790c6a19b13e427d9062a1970ecc7bc4a7789ee13f411a82050395293e527850114ed2a360758a8ca1930eec29d50c780da14ea715ce2b137943162588bfca05b40b417d50c38afe14c428650c184c61e1a85fc22318b702e40cc4295852a17da62ac4950bb9314615582da96172c2c1fe8c50961b316c62a83f9161940562ca90148ee701043b94e57875a395c23a802f071542f610081dca17742ec26184cf13ad42ee4e490b9897a270a85bc5cd064634b285ac57f037a3aa2859c04f00a61212497c7af0f5a00ca38bccf1128517260ea85c90e2e31ec699425f858e24bc12f4c59880e3162858c5eb1b5e169c80c46a984fa171c16586a884bb163412e50af9a02169c64e50ad96a6187c5ab44ab884612aa855c3ab071d17262e785c88d6f174435b4da188423682817c4d5094d1af62f685f70e7e1cdc81786bc99db13cc2b78ced1a7d42a639b85fa8bfb17f41724fa381aa39ca695cceb0e9e1bfc6898527863a1692195c5270a460d6c7d1425d865634cc0ea8d2b04b9429e10481caa14b0a241108300a147021c051471f8422098c38f45c98b161722850c5751bf5384e1908c7e98970c0c7f182831c26312c6448fe4a13f020c019509d833a02240d04d21808200fc15a42b7932a348208ac2b1022a0ada492c4b90982249264ac21d0606325284dc0490cd138760a68e1d0b56129284cc4bf212f2f34849cbfd0c3e2fe2831c3af071938962798e249fff17b48314c37863e1a62603cc370a02301a4cdc4c913353e6631d90329b3f34046cf44179a7a105c7cc4e258ae631ba6dfc3230e111b561938e248b4b33fc30a85470b491af610b9018879f34fc39e86cf0e7e1b5421083651b7e0f3c275843888d31af42344fdd8b9a152a778cfff0df536e62e68ef098d73f746608c6a8deb36e413186f49f33163c26986108e47133c7cc87228d970f0c8494183864a060a296c6cb0a59386625f8e18a12b0eb41c74f6187723d82849c58f1a2142462118dae9e1334f407e84211e11423e13e85c70e513a962e68ea4a11b10a424a847e8db312f425384170e111a1e36c84028cff0ca4405466983d219fa008c6690d0e0042845c07901613e3611d8f8c9d8f08d4763508981de047a843c3b3008601340678d1ca10b2f6c5fb8437164d0f8e18383e2a1070a2c1804dc58266037c6e2504181a609e2371d0411a7d1a9637186a48ce3029c7d9822305fd18ce013806b020d054e319867102a53b5e21184cd19391bde0a584bb1dad0cce19986f69fef15f47fb411980ba04626f4c5c31bd13d460d58f509cf7012473d4ce18be633827bdc0531ef5420682780cf03411ade14086b71a6541fe2a88622a0fb0cf4313507b8af640d283ccd011a7941de10b82dea0eb41d444a45338a6617e283acf9b120141ce4d99071897a26d2837c21b03b941b61ab8376a03715d480d450786c6141a835c55f07e5419e0a388769f4b0cfc0cf454ba0ce134c2a5445986c611627cdc5831f351bde37b8c7d1f4937166e28100a0d312f46914dd78296375a833c58f09a61862778c281065a3bc21b7cc2719ca0dbc0194fb5895e3ed243ac14b118d049e0a5887481db03b409350559c3e052482a50658aa223041f983b108313a3e14182b701ca3a3a6edc4f31bb634fa7dbc04f009a066214ac2950e791d1610987448d6f075435b86ab05851ba607781268d7b3edc37442e78d7a0b9a831c217077d4186140893ca0bf0c145f385591d69417610181e28dc71b8c21d4d318b221c8c20b8d309c1f0c14707505b9f0a05827d3c5eb0c221d2c7d387489c8f0cc42c882171c8d31de21d8c7709450efe2c983bf0e3940661e19018a0b313943134fc58ac2091a2a1c27f0a850dbe7e9836f06c1184e10985770c2536f667386371b7a3f1282bc57f039941566608e169f630a8c2dd4def8422098c6f74137826e3ec2829c3271d411c7e27a858d03aa1c7a81fc89704c6233228cc1d50a313e9e3958e0399ce380a2a1c5e90a853bc67cb8fa69ddf17b463d903e9d43164466945ad8b5a137477845ad9dde21ba2a5c4171939150e2a185ad0e56344c3a58ea08a87152c2a150518c062d9a431c86320a2137c26b8996a0a3276c26a89a4a09f06840ce80890171218e43e887509a6218a826c3af0905412e46682171a1a250a824c14916e1)))) (q (q (ReplayFast.packedGroup 6 0x1a141c280ad03b1113e1c7852b089e28ca295c38f018a032c5018a2507661f64295444f9f1228da1eec38f004e397451b40a3946603140658a03144a028c51543b3807a13f427d8cec871f27fc1c780c714490e3e1c780bf1cd90e3e1d9826f071e178a1bdc5b506f612021d9c3b313fd0e3e4ff838f07670324519438f876e02fc20c437b87563c3a1b8c4f909f63e0a137c3b90de507d61aa838283af075c08841b783ce07e40fd81f5036e2972113c5d5148107f61cd8cc4836f159427b855309fa291c86b8eec81c7083c68240db809e3142055ca9314322a1203dca41015628bc501807b076a1bcc2eb8991145e29040558a0301c613dc03d83b509f214ec5138a2503ee28cc0658a0d026200dc27d84f71ed210d41da8377009a010c2b1855309fa080c1048a2314423ba402481fd146a3aac1f880810066036c08086610cc633140db8cb5057e0e3c50741fd809228940658a0d006e121c1d18e6907ba19a2071c4fb09ee01ec53e8f6880f7264451f81fd144207d401c804d008613e427e8a33074a0ecc2278a3504de289444f80cb00f61a047c88a0f01c6336c04082271d96288c5338e2e80f71f6450d864d146e13dc27d84511e560dec4ff83c900f63ce2137c3b309f628cc13780c913fe13dc7958a3684df07f451089e11446033c1d9844f146a28fc51983a503ea00e4026804309fa13ec13789ff010200cc06d80e3141e04bc73d82bf1cda289a137ca23009228fc51983a5144207d401c84f709f60dc4320868b04de289c2968091144628fc0fa856309ee154c1f884511d9a3cbc2898e4d141d09be04885650416192c5438ec104dd0dc62278a35026a04bc5138a0f041632e432583711e5d192e27b84fb0a5b29f41bd43b3947e28cc1d28a0d076627fc064852d0c9604c40998a27210e28d2325c1fd144227845118049147e07d401c804309ee13ec31f864b0cba1bbc50d8f630cbe394a377c9e11446033c02684fd09f602245468033141e036c73d82c11ae228b2296ca33076627fc0648a0d147e0e940fe8a210072013402185650aa613e427e8227048a1dec2968a8d141e04ac51b8a2b1d56180c2f18313051e0b5c33481e11445197e21a83c906f514b64ff8d3b0fd514ae2da85b701ea3e3451543b3942a329a0feca3f009a158c2a989910a56289c0fd865f0dde283442589c1006e04c41f880cd113e28d486583b3146628940658a3f074a010c27c8495093a252c03b8a3103fa012c289852c913f121c2f146ef8a56227a32fc52b1d56178a295ceed055228aa1fec2af1e150f7627b84fd044a429c11340ab945e14ac0558a128733131c43140ab89f232f402184f709f628c41fc83fd146628ec1d88a9b07ba3de41bb89ff086a0f247a2864d0cbe1bbc50b844f146a0e640558a0f08c604bc24740ab8156013c0718c0f0312168250bc4350ab616d450684551cb6283c2398f491436394c27184e50262065451385d90c4928561f28a36942714ac40a49c18b6a13dc27d837b06ee0ecc22a46e38c3e13a2295ca2f0a56286c4e08a3707ba28cc062804509ee13ec7558f2b07ca28d47348a0d06f60ddc5f68133147e290401b843500de0ea451580a91462180c112823f04760fe45108a2516fa37144d389ab04da0a4412b86e2938313dc27d89ff1a76113c51b8a2b08a229ec7b485e287bb13dc27d83b107b926364c689c08cdf19bc54583f91505117e50b8a1508be11845094a1594fe119450a49fb809e03ac4fd452b945e14ac4c8ca9b146d1bce27b84f9197d14ae517852b1d5628da295ca33146a1bcc6928a2f0b6a13e465e8a3107f214ac4fd80eb0902283c23189911cd2144c52d85e29cd316d427b84fb076a43647b4452b89f228bc65e8a31146a1bcc27b84fb145628dc7348377079228cc1d18a0d0266031401b852b141a00dc27b84f9197e14ec6c582030412288c5108ee9044e426a295ca3307f20e8c0628045147e13dc27c89a7135214ac3994e699cd20dc45208efb8c0612c2734ca411bff180c2594d25946628d402780531bfe283c6928a308de728bc07286f314fb114451b46f39ef201cc084466f87f60ff453e4491822619bc37984909bff16d4027805309011e06160878099db01346ff4cd7848a0c4a628c0e319b529de22684b094cf0a3c7674a1d87c20012503c3e114ea12ca3ecc04d0fb1280627c84fb215527ee27e84fb007a427a4f9c3231159212e2db8a7705663cc23cec23b04e1028e04080a2849b1e74126831f049a0c5466b884a8f3f0c8418b885a8f3b22bc3ce879f049a0c542b285b7123a0c9418090df10a90936126894e93c313e427e8f40921f12c451b489f889e178a41eca0f02da280a3ecc03f09fa13ec04480e500651e3e175830c894340a473487e8849b093446a4295a19e3f3a12acefb1445093627c84fd03ca093419f8a5703aa095453a89fa84ab13e427e81e5049a0cfc52b84f703aa27cc68790da849b31442b285b709ee13e4126825505fe33b40ea89f3107a128453a823b1fc627ec48785bd0ade09f41658a1d1402058c14a44a184e2093212ac4f909fa079451184f90f1e07543ec8254849b13e4676878f03aa1f641268255a1be0d14516424d8aca16dc1808345144a16dc2b2830109f213dc0ea89f318a20954129824d04c6227c53a8fe313f6243c2f382cb143a) (q (ReplayFast.packedGroup 6 0x3ac21e7c5c3079d1b6619186d88da717ac6d046cd827e398a35bc5b91a3d1a4e01c909a8d17172c39145b186321bd22b6c5bd0ad900be2d8802e8ccf0ee454843998c1e0e6232bc3230f3d0cae2af832a8a1f171c28746138b7e36f20fac39503e915ce060908a8adb179c6ed45158abe4192287c27f1c6914162e38e3489bf17ac80c41838292060a1e6d009173d025e1918fae800704bc0014019807637d2007c3171bad00261578ec6800f0f34004864d012e001c007801889b314241ac84451ed112a65e88c0102fe2bb2221c01706ea10b46798ce5013e0fca20ac5c70ccd0efe3168c00876310a41d843bd8852125422a43b3860a3e021d8c053009e1254240438f80a601345f58ae907f22f8a1c2c3f307e20ec41c1c0d108310d561cc8863097621e21a5c0171ec101f609f807d1cc502ce32b86cd0166003c1c1422b81ba3cea0dac355072a0da209cc035018218d205bc4290f9d02d626c84df10d9024e1ce83a5189d01a601b8035154100be09f84431cc500ae015802f02c1019e5e88347176501962c2821f013e0912031c08902c1010e09c908880831aec6898ceb0e8612a429f85fa807f090412381a9039900f600b80771a3a08342ef401d97562b6c1fc8ba8803703141fc80b4803300ec1e6839d0a29005e3c3801d007a010c00b801b00321e646e18d0f0f95006e18c801d042e15b42fd803d0e6e1d0c386863b05be0d2c13d82c91a41005e3d1801d007a06d40328063007e010403380690506326c69083030592005c3c6877f0aee098c00d87a9070a1f342de80b70bed006e01e803f0082326c0da80170ece0074181877f0f1a024c348873f1bf100668608778802f00f401f804119360c0c00b801921821dd200cc017007a00fc0208c9b0606098c3bc401780ca006c01e8063007e010464d8303003a019c03480170ea61d5467d8756802f00f401f804119360c0c86a8019002e056c1de401b8676019c00d81dd002e018c05c803d007e010464d830321aa08ac5cc825995b2096c5c3422b807a00fc0208c9b06060a0c69082c9003a1dd438a80b78e8618ec1a8401d803a1f7201ec0b70f4e00f43bc803d045614a4287806300ce09dc3c9801d00821f2c86083131edd08ae05b87930f0e1e9c01e87790a0a1bba01ec06300ce09dc00e8613007902de3d68787016e101c3e240b78f26018c03483c9082a005c05c8065007e019c05b822b15920a4416d8afc845700743ee85750f2617042f3806300d20f2420a80af0eda08ac12b8259071e0efc39b8d6e871f018c033827714c108ae00e87dd0aea018c03483c9082a0e3c3c987270f460cec5e440b7803a1f742ba87930b82179c2c9806300d20f2420a838f002e02e40208a4d15de02bc3b68d6f0e7e1cdc80d8fff04b21e8c19d8c0a807b0c34115401d80c6019c13b803d218202dc00e8c2e807b007401e804104821de205bc62b071d00761c780b70c56007205bc0b7061243541828019002e1e0c3bb875b04c605841de401d816e0c141c7801b003a01a42b985951b4634541d987128ae715cc83d806700d214ea2b9c38f0ae6177c16487990f0e1f4c30bc3170d6d15ce00d806703ba2ffa1e5c6070b060c2a1d9c33d09c20e2a08fc21704b902de1c785ef00ca018c00c80170036019c034862b07660f2c05b857309f216546d18d1505d60ba416d811f0e26328c2f0876d1956127c21f8d448ae7019c1c7862b20f601a477943cb871e18ac83d806700d20cec68a8ef2877b00fc01e8d3687670e3c315806700ca0b6c2f08d4b00360064146907b00d214ec1c7862b0bde006c00e806909f216546d1871308d60e2a1c7c1b50fbd0cde3018b9e836b018c0338277066e41ec3c385910bd200f402080430f96185c3d183b319ba1e4c3bc82110ae614140da90c1180e2aec6028c03071e180c30083cb077a0fcc3d346178f0e164434587931e7e344c3a887bd0c2e1f12345c3370f0e164434587790e8a1e6219bc3370fb91a2e0318067061209dc115450f8082010c287461380c600f402080670b0a087413b8244866f1e1c2c886f30f620cdc01f80431e661a2c3da43378c261bcc01f804100861ec43d38793190e1f2c2b783370d26172c79987b4866f1e1c19b87988d2717043c385911999184e309806300ce1e9c3bc82770de61ec40208c870f9616f42b68787192a332c3d146138de6010434987b10f0e1e9c64387cb0b7a184c3d182831a42098c19386d28d271bcc02087b10f0e1e9c3c98211190e321413186930f951bce37987988e3b075485b46f38b9a16fc2fc873718c6414c3c346ef8f960e143d346d3859234ba362c0fd16451a3625e8d2b20d11a2e3de868587823442340c4f31991060619081808cd333d476b456d8ada15bc81a87ca8cc734242a68e1c82eb05d40b68b528cbf2ba40b88acc8cbb16e422b464b96d21b145a5462f898a3ab2296c14d0a573b64252444f9646407c5b643dd97aa3ff459143b3860a34e2056c0ad0cd50e3e279871d0d1a355a1c2c57d206907661d4906c834b034465440ad806a011478d40a38bde17cc186407d888616ea02bc22f1b4d005600a8a0e80ab0be40b04015871e028c2278a1b01c20f7450d838f09ee13f41d98a03018601f45128c7504de28844f0837100f628c41aa8a3f00aa015c01d8a230a26069400a862f0da6) (ReplayFast.packedGroup 6 0x5ce325817315aa05e459f4af785762d0a280c50115ed303617485ba8a03032c60643a189fa16ea01cc0390a020e841b54acf809201145674acd808e2b320ffc05103fe01da614cba505222dfa37ac6f517a12b2e5658480959b01145664ae3826204ac5a34369873a0da242bc04d10ad2ace05f8a9d009a01da555c62509cd030656c80c115552a7655980c9018a2a72559cab301822b8a0b6cb7115da05b45ab4c27809a033403b4af79c7e38f457b4c1995b22d140bd8ba09827139483e43b5876a0d5c0ec85310719303e2aa856707e11e4e2f885951f0a1e4a606c0c315c5302e02983a900ed2b4e0228ad28837106c22d4c098186031c54e4c07826604ac5a741fd809607f2602c18719ed2a4e1ab80329487130c25c882c9337266c5214a9195262a42601c7250526396a4cdc5f10bde18b232cc4bf13350fe62a9856307dd07d61fc8f2d0cb207d25f6c1910b410a9e15385ba9793012c0248b8c83d72f245f681f903d630625f6cbc9181a07bc6144bc983da07ec0fb8c12961307ec8104acb831211f24cfcde500651ade14586b692f310842cc47ed80623b0a359c6b3163105ce325817302de2b32005c2530015197e10b87dc82eb1fb40ba865e8fdb2b5459f817b16dd1b964cf89531176185c49346e192ee25e44bf8d3d12f90fde58683fb07ee2c222e1c1b10ed9141e56583f91675001e1ce800684bb169c12e8f9b0ffa18ac42085cd04f6391c3f7425d8546169c2f687fd0fd620ac34782130d7220543f783c304c6389412e88370dc220ea151c5a70fda0a8c28387fd0fd61a3c68987511791141e3fe87ed03660a8c0e38f3d054e09ec2e68831106e13cc5e487490a0e2034256881b0b8620aa283c57119ce1b946f4881b10561c6c83488230b3a141c79945c38b863eea43cc4bd103d16ce3158f9a854716cc2db85b91eaa0a8c5f688410c56318443c4bed9f362f56315884086db0db40194bc98b9a3a843f745a785062022057c1d509b60e0405745938aee08442f383c30b26169c2a786fb0e7e32742ce8d788b4f169c2cd8eae8fdb0a0c3f690250fe51fb618b83190fd9119e21184671dad1c4e25e8dbf0b9a1c4c3a4443d8b8e10f2356c75319a91a1e21184d109490b1e3018b7084bf03946f840af815e164c163825f0d5a15343434bab840a08d413c41a983520722248c0e1074612425c0c133026a2c5a284c47b03310d662848f510b7610a41ac4b5587163504215845683af367c39b81d6966f13dc2888ec3005a06ac7204b2980522ca2551c14b0a5527360a5885890b7128442d48219042133c413487d82c62c6a42bc0cf00ed201e1258aa2824f201c3f2812710ad201e43e8ee7100d21f60a3814d104d16b642f85ad10fa273426889da966b12542148ecf1afa43342404b2b86c63a7403d8cc29653009c1464afd84fa17347d3420380a2080c03b4aef9c3205247f786fe887709fc210814b1e1a10ea564cedd1d3d237e13f88de9577092c2dd8aa39b360582550cb6b0c152a6e79981d9016d2a4e54984bd098623d2549c8ff099e23da548c909120a12e447e4a8d880e205243cc285214e177a21bcc43166e10dc62248739c72259a42fc85f0996131425f89c490bf217c43c84b910e52a2e82685dc932b16b4265885f898e130c42f498d932a2632542cba717020a4458d4a8382961662430c5b9051a04742404399873212f4265886094ff3d5c7ad816094fb01d4038849e931b263415b89da87370e6c29748df91be09f448b47a798f6339c0a58f9d094a15343d349f985060c144fc4a678a7e16742514a618b8236e2526c5c71e11291e6048c3b05222cd216fc27f05bd1ce627887390bf528fe2dd845306c601ea517ce990df528663158d64942f045403882071cc60aca50ac06b05b5284e145815505f514662c6851883bb33bc0ee47078d9e1c1a506c3230b9a0a0404b8f9721511b661e086d893c3082410782b493830aa40e4499184363df24a5c2ab1d9d0d661da835906f122d60ca85a0913f082c1038240892304bc248486d864634d46df47df84c622d2390c4d70949166634e84bd1b2d075e2fd85f90a7a1664390401198ce1a62006cd2b1c2d002e0f580110caa02c4005800d03ad186619f819c8a93173434e8ceb097a17a421084a30a8a152430c908f0e9111c623884e28dc314c4668469d8e9e143e25e8cff0e121644456443b8dc21a742e380fd0a1e3a5c21d47dd9ff22d5235ec3190d791f4e0a587ca8f9f052c3e6d05116d91f2e8008d1300821d0c2ce85f88f8b0c841a747bd81ae3b541b984188f6b0f141b047b18afa17cc2b58cd504463fdc01947ad806a00e401d803716562a8c1f28b288f53081c16d454b8646152a3d3c5ab05c915fe2fd8cc11dad07962bf821d06063f8c0e38c4b1ce1036e0f181e500ea00c41c64017802e036a3d1c01721bd0dbe00b836e8f3f005c7074799802e3f4a3c9c0171efd1e3600b8d628f0f005c7bd4783802e3a2a3bfc0171b551dee00b8da88ef3005c7024777802e38ca3bac0171a351db600b8c268ecf005c670475b802e35723abc01719bd1d5600b8d188ea7005c6724729802e33ca019c017006501de00b80768e4f17cc0ae468b8b221a2a22cc5b508b201ea391c1e31b9e080c2f2471389e6171413e87288deb2bb40bc8b568de704b408846ef8972))) (q (q (ReplayFast.packedGroup 6 0x34cc49f465f907e25c446989e313563e4c0a5865e99d33cfc68b8d3c992315d4203873898f317ec53385f88a9717342a54b3183420bac0cd48a3863241da396c2d700ed1a7e2108c791a7916c667485f90e6e3404631872c801b125424388a30c5a17643018d71001a0c1434f8e2b1226253c1658b30801b12542d8883112ce26d44f789d7029636f400645b1892a121c2d88e1d1bb6209e2438da1063a209c4cc8d97192233f26d0c4871b413876243880910560c74702c4bd1bc9376e8398957136613bc18e8dda96eb209c3628900965f206c70288088b63228c31684951ae2180c2ec884112e627940a58b2f061216c2597c8411c56244c5ba8b2f04fe0d1c78f4e198fce20240a6882a9147228c5828495090e10ec182869f8d3e41cc478892d0d4b0b2c436469f8d3e20c44eb8907128610842e380fd0d491a7e70c8e1d120224fc71d82cb06461a7a70ec4bd09de1c0c31c8c630d3a36fc19388ac9c3320ac3f88dd99bb21ff221dc495090e10ec4da9073136624546f2443b892a17bc366843b1f360a3c2438e191062259c4eb8897063a052c10987dd134138666d0831d1c32209c7054e19a0ea24fc3a285911191382e18e882b0fd61ff42878c7d0d1d36866d08963123613bc21085cd1b3e1c0a21dc4951c1620c44b389b513ae10ec4834e0b892a382c839881b12ae26cc707c7a7063a3712705c58f063a3814413890101fa2c9a702c31d10561fc42a487fc8b1f163c4b148a393ca12544de8841160a121c21088a3060a38ac489894f0b8e1a963528e3a914712544de8841160a25cc21d814b12263e6c2d8c8a30b6223526fac92d1be718f46df4afd934236f467e458f897a108447089550b8e163c57e891a9bd312fc3a34de589de376e31c869c9bb30c8c2a44a0d941a250a6ebc327116137163a4850e9b7b36f425e84d3134136f64f784bb1359365e4f28d9713ad36864b38da112e536e607e8aee9b571f9c4268865149a21da6d4cdb91285368625e89629b37217420388649b2f131c4cc4d89864e0c644054d87a0fe181a6abc7990b2d11be0d0851d1f8611bc43c8aba87e3355c1f84c0d814630341864d57878a3fc25edc55f0aa20fc4740844b09612c4e3168b058dfa2ff257acb0504a2095c57a486785120a1418545558aaa159c1f7483389c2368a413c14b12f1204e5768bef16e22f6c0fa8be48e4b1c9408980e116251f8e0a68d5681671c94059866a87330e643f148119022204c26a8826902312fc264881087330e6441984d7104d0e6625f84cb10590d561aa88630732219a003c0c9000d34e60aa8d3891bf0a3c46f4139808a04e205ac4d3016904ae0958e829383081c4e041c38a72070a3b3c2f30ecd198e25f86628cd312e4334471f863e1c7a3c3c5f30f0d1f9633287248fc71f8c3f484bd0fc9338e586815c8cb3218c1cc865890a30c7c18c885098770fb4187830d187637cc1e28ce28467021c1194b078be21264844467f863619fa075c1a11f8603ac019404b809601145834d718bde1b326b7c4e10c4534be10481b09a570c1c19f4c9f9a5634f228ec19908e6067a06dc51d01b52ec62f783071a5e0582586c5f31c15290e175833e90f317cc17687a30b75205e43c8a43102e12f44084a438976131c41648799066204c269882690ab29d42f7824b01063ddc1838160846708cc6464821847e327c03681ca854721545d8428d851a20cc5218824851b2084521887884870ae415182b2835f3d6414681af0485070e0e18e7c96172db45a8817117f100f6026803c87ef0fdc5858b0c9ac70c3c186823f056935760418fec82f72d5c600817b15d90f2e1e5830c9aaf10842954c0983163602060cc09018134ee6da815c9a73055c69ac289006502be19a80ae9a5f29d41254d258b821bba119c585046615aa690c23307d1019e0338ba29a3f0c3c5e2483d907a286a68ec5851876112c1f74ac782c62b1a68dc585048d34662c2821b048934262a8906a9a0b41bc0d3824499ff041c0738c9499f72dc45ab816f17a1033e1048d86807b033c01e4cf7a04e0c3a67ac55b1d091106220843f08960fe42dd4cf39b6a312a677c3ef096533b61db849e963f04b458f43eba1960faa338c2830ce10fae2a9856307d533965d28bb519c30d1c5cb4cdf9b1218a21b6c75306da310a66ec5b7100d110622c8440933f3b14509899e99b70bac1874ccd8f1a0aca58fc2bf001524d62588bbe8a270edc737446589f228ec5138a31141e288c2898465057e24d2569c04715a508b611e822c963b2c5458f8b17163a07dc00c4ccb803228c2664cd3b13fd330e03e82a5189532e61068856996f2d445e6816f16d92b5e128825715ad32d604f80a11ee1328e1578244992b32bc816830c98eb020c07281608aaf155c6ec4c678aa23f12628c33b0341313e2f89038875b0eb41c8444188820fb2625c13f1af92ffe0418f4c8a4317c45ff8521196632da61dc58507e1305e7ae81a090ab2e841a38bce8caf195c428831d10a92d761658b5d18760b0460b46898aae1a22621c0330e520d82614cc29163130be7988205046a361c2dd4b43846a09c2553c037007600d455343a19eca39641d04ad380962b4a571cae3161e04b458b41eb83ce078c0f5439785e616ea0d6cbff035a328a049c39701252b561c68acf89f6330a325c047159d) (ReplayFast.packedGroup 6 0x26842668c812002259c19d86270bb20a8a0f2cfdb0dfe33ac68987412002428469f8967120e07944f44ab1979626341df487d96d221f4558470f8e1e066a556cb17155a058c5b24bdb85d60a8a5e5c98d173b30045c7cbf90c062f025c6cc17033d2cbe2dc8b2e812f025c1658e66963f030c58f4b7584ae096c6084b4f887e2c3259fcc95194633da0bec9eb0b9e0e04233416f82de2f3a0b8c17116d205f459f4b43968e2d141a38b4a966f301c59048519c4621a2423c5b5205e01ea1fcc07b06c60fe2422c851108e0c5c4224b2f8efe0c02552c037006a2a9258dc5b70b6a28fa589c07507152c1e10381c8960b01cc7c54b019f82439457ec20d0bc52b960bb8bf68fdb1fb459b46579c12195a546cfcb1795292e6168b0104a6306a4ddc60d0c59209e4cd83e882ef30042758bee82e305c40bb8b4a8de733845d24203977613ac5e04111825e3cec08882c1171906e615e86f28363086c6138203037206c2353c2990d4e17da1e9c12f104d001606a83d30009209e09a8b468fbb1f745ce8ae5175a2d3c58f8b8e87a7369c1e9416f96de05bc5a947f9835e16ea370c6e10fdd1fa62e585cd0ff11ef63de841287eb34bc1fa47dd973a030c57247cb8b961734499474584e22e7a0afc31d02bd1cb63a289428e57108c2cc46e1864e0c943f446a996a22f842318bf08d3f09fc777468d88461a3234bd0c71ce519f616c872c8cbf2fc45fc84eb17d117b610d80328b8b06ec08a45a99bc61b9a09cc6510271163e7f1818f1b59150e2e2854289db01ec01c8019149511be2aa8e81207111ae04f836c88772a3440643cf964a2adc0b18b6e879b261420389ac850b0f345d7403d973e031c55a400d807a28dc006403d801a3b6c0068495121d0036006803d050a0c1c138403d850a00f434b8b12865f344c33e4285807a12544b389b513ae0a14197862b18da2682197c03d13ae12544da883112ce052c21089ef063a3fd43a48afc850b00f4395423d884231da01ec03d047a0c1c142423d807a17cc0068495090e08f4142823b06061b34258832f089e407405d84c913762b9c5fc817908e62d42197c81b0fce20fc6f4882a847b00f42f9800d092a125c2438b1309c20cec81e82711da636b411d8d2908de12c45ed9081030a113c40d882b102a13b4406422d82961f7201ec32f045a18ac006823d160e126424b803d092a121c0ae8285061226ec19e8172850b09c4006423d8932125c3158261092a121c1388d6f208e20cc5a1823d0612161c18a86e70bbe14a465f851106c617b41e7828512ad0f3e6de843b084212ec34f83cf0b3e14aa21dc8c9127e047c4ef43cf8d3e052c2e387f0845b0cbc2f8800d092a08b4366830f047612c40ae8b6d089e3862142c8bf125a047c4dc422d801a0cbc1388b05061a08d42f884950d9a176415a8285050e13842dc90b3047a17542868487096208b43e5865f1c461cdc680870d0dc235c41e784ed134d08b611d85f118761d4c06b851504590cbe24a8487065e255c4de831d20e637944d9432f865e2c4c21d8603092a17bc366858f0b520c2418e846a8b53163c19788271c15163e6d0832e88d712545978b750b1d10ee197843b16250cbe24a8b130bde1b34006849512e609c446a8309063238ac19f8b1a801b3134197800d13ae1a5c31585a9134221ec26a846a8d2f12544da89d70bd610844f6869710f6233419284b11062407420646978b7e138419d8275119a1a6c2c3894313d60c7c2e881d50bf213d4354873f120e1a5c1818def112d3136197800d092a259c4da8c4d0c5626844eb8c6d98da21ec0a68fe10dfe344c7fd812498db411c4668315042e1f740a58830989b0cbc395c495136a259c4f685bf0bf21cdc386904a865f0034197872b0c5616a41828495090e132423589bb9b5621a2235c62b08d618943138551017a181a235c5f105d211ac600472b865e003424a84870e5626ec4d98c4d10d212fc6364c4d9366138419d88bf131224b425d831f09623132636cea30e0a1d1e673863718f11cae197800d090e1d1c264872a8e8f138419d82750d36161c636872b8e561d1c68389aa98db31b44f188c9127e277c711831f03aa174439f873d0d2e1aac6f78d2d112a0c0c4804c6d8bd6108425d89ab117a24a44d48e23063e075427a85d10e7e1aa434b88ed1bde1f8e181888e8e57278c6368e2289931cac25f84c913311cae43b84bb10c916a619d9046865f16a40068d97092a26244ab862b136612ec3958869029a0cbc45f472b89c230022d4c00d1b2e17c431585a91ab212dc235827b1bb61f8c4cc88770e5623223f1c7e31c3b0c6c18c88488fc71f8c43288491a7a345c83b4ddb92c621640ae904910113566315907c8e57411441545a98c5613846b79047106615442c383151b7a16a4464893f13be185c165811f04c641d22d4c5a906121cac45e89291352223c131811e8b5335642d4828104fe236a6acc5290bda1cae25d8c008bdb22f449488ed0e2226a22d4c4210bbe35641648e290b5234f445e89290c2e26a22d4c5ed0df21bfc68985a920ee1cac46885d1115936f64b1895512de22c448d85eb084234f427a81d50ba21bec354869711c237bc184888a9b2f12546cb87cb9376255c45f89b31f521f2a6cbc65f1c461cdc680870d1ae234f440a8955001e24a26b8c9631192)) (q (ReplayFast.packedGroup 6 0x29344964733962e2d9407e8fa886630cc40be440792fa101c4cc47118d96101432f8603178213ac5de46cb97d2180c5dd43318662057c31586cb0df3104c4b08bee8d97057c198862b0d9612dc2098bef0df22ecc1658d7e8df318ac2098bef05921be44398703069a1b0c63d87a71ae11c0e18b831911591be6315841317de0cec6c88d1517a209c46e78ba3172a09443ef840711791b2e60084b909822662198c23d066212cc20989ab12b62fa2198c4b306620efe1868bbe866308f46ef87430c761d0431c833112c213c438183be8663057c19d823d1bbe1cdc68084b308261b2c25b833119223b5c4be46cb8c4e1b2c37c4703882a22e237ccbf9175e0b2c49246cb8bb2197a1dfc6f9124612ec49842cd91be245c83b88a882bf0b3448982cd13a6057c11e82cd077e12e44f38ddf0e8618ec4658c7f12810efe0af84e3077d1aa60c486a8859b057c11e874515221b2c16687030e2223946fc873718c636fc46c470391d2240c38d8ceb0e9e36fc46e46cb8e8a057c54888fb11ea18f444442cd8e8a0b343888900859b172c0af823d0e8a2a4448184231b3e1c0c27784f10746122c48186cb0b96108c6cf86c1079223743ca8797064621b4166834f01961cca444cdbf11ad1d164c686a5126e057c352894d0e2224fa37cc91f1246324449c4699897a383a0afc15f02f91a162118aa282bf1a14489868513a627940af89850e361bfc31d88d5129e1056165831f0699057e34289e513a612e40af8415137a3a9c25683071f9a1d12342c6f911f21be4548815f0b9624042118d9f0d821c0c277848911e222942c883270d321a1444388e7060e3a9a37cc6f92176229a37cc4c3082a1a9444484c30d4a24fc49086f91159222626185cb02be24fc2118d9f0d8224b475383071112230c45648a78d4a24da0afc15f11c623f44af89c50296229a471c15f12ba270c85d8e0e914f1c1c49d415f92d2057c471890502963c1c37f8d132006229a0afc90102be23824b4c96912e627940a58707129d25a64b489550d96258a4b4c4c30d4a057c49f4707862e0b2c5b14415882a1224383496192f6264a198c9771b622662197c331065e41da4adc4071305254e20984b318ad209e77e85e28a6f36c447343738a6e0dca297c585104e091a10dc21b037a381a0f7c1ef0a5d18ce05386330151223619389f28fbf1f7c446494584c6224a499c44f05d62f3248cc327064622a247bc31f0b1a37ba463c57718dd230e1938698917715dc2bf47ed9bbe2402398c02b1925194e32980b08e23172c26781d78846075a37dc9e121911b9635c88a287970f2c00745c9801e253a221c1c721850f2e68b84cd079510e62c284428867306c76b42e1928a1cba11ec17d106107966b0837708ad05f6170823d03ca0cec2f8817d0c561774710905f1b22345431385e1207e09c43128529096e083c2a8855b0c0e2a1c77e853b087210cc2e489c71266230c38888f6886712bc3f68ff707ca34dc0aa8433161917266b087310df61c644a189eb0e5e22ea21cc9d5127a231c38888fe83cb256c11e82e102fa0794499862b0bc20b2448c41e592b608f4170817d087217244b7895303ca25a22e4c2e1047a256c21c817d084618ac2f082c90b92133437244398872258245dc517117525a61e184230c56177425185291de1256e4e482e1047a18ac6d184b713ae108c2e489668fa735ac3e949459a4e3b5a48cc95b138e185c46147d3829617f429f84a6847b08f4170833b139227b44eb89a11dae33ac3a08ddf0e2a241c6d6889689573c0c0c68ab8847b12ac4b489d90296251400786bb19d608f22fec5f70e6e34040a584a7094a15342d585fc8957259c46687d313ad08f6255823d139507960f2895a85c30b8441848ab84e22e5a170c2e113dd12ae4e589d90956268a398c4231dae348c4ba46f98b221a12367c2cb0e610b8617086cf0df2272485d85cb060a23346e986110e921d44673863b064e275c2118d2312fe3a9c4da8e17028a3f8c43ac699112d1f2e3a587491c061b4a37cc90721761a944a146cf93da42ec4eb8df312850b8617089668797052c25542e38796182a170c9ef0f9624646e98cd30e9231ec17182e102964182170ce4710ea0b8211ec9d9099a268a0f2c961099a254a0bec48703ca12dc455823d0c5620c44e489a113ae23341e184230d9e0cec68a817c8d9f259c0a5821706322f622e4c14b094a1bfc68982e3a0020b8a21cc93d118e27542e48996847b079425b8487106227244d089d713da108c76b83c30df233ac36787411a7e27a455889b50b7e387c11e8439112e03f41b18dc3120d2ac676b8ceb0e8234fc4f486fb0e322ac46b68da50a521cbc4f54c27859609f418f8fde983733ac3a08d3e982f17cc679472d92ce1cb444b4c11889e180c3594bf7860e317a558ce010bf522ae27181e485c73fec45541e5956227244188bf703ca30443e88a7d04ee275c25882e312ce0cec31385d9050930464e485f1093a275c1718967067609d467a819c85c72fdc4f688cd0632085c0a582e319022f2e26689a083cb2ac44e48bf703ca275c25889a1099a2fe20f2c14517ee27b44668bcb13ae09c421181e512fe26842668ed7190233ac800874112ce34fc19d89e91d2a189a5fbc8cd0c56189c6d189a1067627ac4a185c912cd2f2e0a288cd13ae) (ReplayFast.packedGroup 6 0x1acc1f283b481bb384448340ada11a3b3c00ecf33197a02da000c17d02be007419d80010159007606e801d000203e46c8888701f6229207cc00111c2007407c88a481f709c46b440f986322f4206ec01d02be0374186833b0c4e037400e8bfd096612c400e84aa81bb00745e240ad827623e446d80dd12022384140868480c708742c18c670aae15aa00ec15f0c5605f40008063003a384406e895280c7057c07c830d067600740be8063015903e600e817d1782000406ec901097223e2062c45107dd00760af84b702fa00043158911003a031439c857511cd03164b0853712010076000817d02be18ac07c861f0c3612dc2f8816b01f60c3400e818d031205540628a2d144e1e8c50782bd0f21031618682ed062633547e3830d05da0514189821d0b0a0f2421a8b0d083a0314361870509de13c424384050bc604041428d490a020fa422380dc8203098409d834e81bb121c0a183d3043a2d0c12280d9034e1dcc58e80dd02020a4c088401d9f6e007207dc0f902be187c67280010c3617c45da8bbf14562e9402b80fb03122d2415e88da81f7057c2f886b301a7378c6be405781a6015c1f440f982fa057c000862b01f23bf42ec815f0c56186c07d8cad02560c34189815503b612c451b8b0d06be33520edc15f1dfa03ec30d861f0c561764656812b061a0bbc2eb83130b0a14841c882ed031206340a282c9000212dc2f88847161a335420e83e7018a1b0c1a88261048a081c16d812903b61aa447c41db99aa16146a483d117a62a740348225159a34143a2813b91b60c7c452412b831200040b58bbd177e2d2458c84b1086a04ac32d866504562d545dc40fb82be18ac30f861b1f6e0074515815f0c56186c30f8fb7003a17c474380fb0e6503e620984b317d225844808537122103166738637094a1fb448140b18e0e2de201fca9f158a2b0c55e8ac1018a076a000c15f0c4218ac1988001007e02b419d830d126902b60af862b047a17c431485510abe156c1c280b1027500fe0af80010c4218ac11e83310be2018c18a861d06760c34515803f01f208e46148b97015a16145df90390a5e08c435940f9861a28ac6be8c4b01d2378c5df8bbd172e111c10180ad0b760f7c0d7403f861a2f042ec85d70b522efc5de8d6d172e13ac0568bbb07c2227c01f406382be17c4314869b1f8615442ad823504960e1409d808900c63cdc1b6828901f104ee5c681a10276378c5828a8d054613ac5cd43859d0e0cae82782cd80da285211ac15f0be2067c0ce8f031d9e3a1c742887d155a378c1a38d3681f3156c2af8f031f0e0e146a48e8081633c0c2588384815b357c6ef87370e861c3431d8c7f059a1d8448d403f8b0a00fa00ec30d062640b485285b705161ab2000c15f0c42187c30d862b066217c4056800109622efc51b831319aa0f141c5815505da3902000c0ad02be188430f861b066200745158a131d8a0004672827114f21ab2000c15f0c42187c0568a13176a28ac19883c90be205ac2ec85d70b523a1c6c18bbd17862e5c5a48b190e6604bc1d381f9008e00dc0c68add04ae030c31f8cc50c6a19243358651045602c45dc80011a822eda00ec0ad02be188430f861b0c560cc4189856d003a33fc6f1813f0bc63b8466a82850716111c586401d8ada02b40af86210c3e18ac00e84f70b6e16d47748d4710f240b200ec56d015a057c310862b0626087419885850c3e186c2f8816b19aa0e2c176818d03122c3407c8e610d92428c11a844119662a14643843305960074165831f168e2ea445b8bac81f303e41ec828481f32d0c5718acd078a161421a83c900d203041228285034e0f441ea843f06562e6c3ee839307462c7407c81110cd61b44662840f05a20072088c11104562f1a2b6c15f0c42187c315856d027a33fa2b6c15f0c4216a477e80ad0c560c4c10e83310b0a175c2908d6d0bb2187c30d85f1108e33541c583e7031a2c3420e856c87cf211c1ec83e708b515b677e83911b9e2f2411280690182091410382db02522c145fa87450ada10ce4a48937129a24fc21989288adb09f44e7831f11a615b4467474597322b7c5c58b930eb10e2e7db8755205902b60af86210c560c340568934847330a411b82050d6639d481c9057039103ee09e8d7c815b057c310862b061a28ac30f85f1015a35f46f1813d19c902b60af86210c560c34515861f0c3602b46728c2904e208dc11c8c4f0d6502b60af86210c560c3458c80fb01f228ac30d83310be205ac2ec85d71dfa2ef46b68bc3074e3a1c5a48733005640e40c68abb0716161456e8bff177209c475d8aaf1e762df405647338d663c0c81d462182be1884313833b0e660c345e247338c42057c313833b047a188c2ad83310be2358439985e10bba2b945828ee48e67401c2438a7d0e8a352c16585db0e651c1e5638b388c430cc45e28621218a12ae0af830d067618942af8d150626161425585e10bba3bf47728d8b160a321c1ba8fb889570cec52085f1093a330c74284ab17fa2d3c0cc462182be29045e283310be235848038b27095603f4576862106760c1c5e882711746095c45f462182be05f42f88a41066235848038b2701fa12ac6b98bc506161c1c2f085dd1dca353c3108795033118862f88621031e348455c4707890e1d144ab8fa90e0d1cce39987958e622aea3a2c93f1252))))) (q (q (q (ReplayFast.packedGroup 6 0x24c17985bb01d61754236852500a21c2c0b440eb80de18b42f7806314ea00040058039007e020c78180590c060f941ec8cd50b2e024c17985bb083a061c18a8f8901223a9c0808145022e0214075862c82d3126424b8076822f120c28d85e281d70b242ec8711046a09f40b489b713623f744c340998d92378c0ff409382aa3f0c76280eb0eda1e643da406380de00e4005803f0106000431685ef0bfe3c0c02c815507ca180c75381011eee01b4166903100c60bd41f4859700f20744614808480f314c464c406382aa020c818805b1e060f94762877501d61db417b87b51aae0fa202cc02b1cea0cfc075403f80de002c000862d0c063a9c08080390bde17fc5e083c908ba067c53a824b035a055c031821d0b521b247308de31d821b2c10281a7010a215c13b8ab300b62a945d282d305960b4401f80790062086c1bc8e8100b21754291407986de391201fc60303de2a94365821d14ea08941e4816b0b2e335435683d50eaa356c0d18ec504360fd401f8093030e2f0c73c80990cca01e408b8ad0835b092c73a90391576058419f85610b2e427472284791ae9067e1388b97207e3f3426384bd133101663888058807301bc871803880af0c8c2e682c51d4900e60fa80570002002c75381010d660f8436583e51e06066c72b800108ba05ac01c40578002002c0fa8ea702021acc1f086cb07ca17bc1e4806f08ba08ac1178e7f1e06066c0cf804f023a046c3bc85b717be0bc402b83e90a02165c0d6851f070e1e642f1809f013a3d5c58381e70f5a0162117c00103ea002c75381010d6601bc11742359256251c493893d09a610da117cf031f4908ae000800b1d4e040435983e10e2107d6037862c80b307bc0fa8059163204cc5de41f587460e7462041ef8092011457840598de2016462283fb15fd077637387a90e75057e0aa815e839f0764240409995c62a943658ba5074a07ec5848cc50c9a19ac04c81171551037607487f88017002c037862d01ba01bc3168603001601bc3168ea7010b236c04281cf1211021648988ed1202021447841cf91d623bc47f81298842152a06ec0dd08261b2a042c5cd082d00e65b38add176e07d45dc400b800201bc31685ff0c0617bc04284af027204a40cb8195031e30441f283e1039e3ae402b806f0c5a17bc09c83c902d600e400540579cfe09c465d8cc7045e015c1e3820d05fe165c145822a80172e941658ae30a0230a40d3800a807339fc037862d0bb2175c2d48b191af6140460380fd007208747d68f5105fd00e62d48ebb217a192c5cb8b7b176e2dfc01c8bc2839f0214037862d0bde04e40ee812882731afc0868d291dee401a094c06f000218b430181291426021425785ff03de06340c4815702720f941ec81ce82d303f40b48504846324ac19189b6839f3b1431681cf04e2331c53a8cb10e1608342cb822b8f3214920e7c62d04623b140e78a75206e3eb40508cb10b72069c115859708e2175429241cf9d86073c61442318bae16a464c82cd191a40dc7a88fac8273284c7628139176908ae2f181430ee6120209cc1390de609c4730821d1c8a070c13b805b00661d4c70d413982d617642eb85a917862e5c0fc8b1915ba2abc5de8c0704ae15cc1d3813883df01bc000862d0c06284c76282fd05f615a411185b918223edc1f28f03006614241b041db863a375a095c5c701fa10f4802829a82530214037862d0c0601bc58c80fd122a2ed206dc02b071a0eac65e846f06e20fe2042c00100de18b42ff86030bde12dc0b584291d4e12541d88085032e06540c78481025607743bc828b1d72360c08385e300d604a46f180db035a3f6403181db16b61a947e641dd80de0cfa0edc4130a02002a0d6c51b0b2d002e56e8b491712002c5cb41ab879a27ba095c00100de12542148085032a12040c781970c5a180c75384130bfe17bc7998847182235241da81d90bc613fc6688f35035608dc16d850102520774325841316322fd45c48bc3006e07ba042c00100de18b43018ea707621254214843508ba05ac09587751d8a284c0428ecf08a2360c08384810bc601ac0948f6b035a055c69c879906a63b7c27f841316ba2ef45dd83a3091e1bac37686650c92045c1b48b5e835b42fc17e408594263a9c7998085030b12542148acb02bf055c3c3408597ee0214608412b800201bc24a862d085217bc0af8ecf090204ac2f18b35219a16ec0358abb16523c52095c5d71b0604ac27c80e882bf000421485ef159e12543018ea70bfe3ccc4238d4915762ca40af85e3076a3d1c4308ea9014e30420afc5ff1dfa304464b80a51e6a2852037c62b00dd0156041805482333b3c76e847e820304340858d29023103e61a38bae80df000427085f101f204040a2806f009e046c0c381851f2a18a42b0855b02be0efc0ab81ad001a0c4c17681db1f1a08fc1428dcf0b8616ea0edc3130ac2154457381db04563984142422b97f2230432f8be913da0fec4cb898718d625d20edc5a91dea0b6a0d6cbbf02bf03e4258413b875e2b52095cacf0bc63bf41c6406f81f2040400084b100de04463c78bbe80df13847ca904f00de2efc006835c8203000427084b102023b3c5df844f061a3c0c19d819e82030004270819d06760efa07cc00109c210a48468495016e04747678455108e007479985951f2a40f40c38c0d035a) (q (ReplayFast.packedGroup 6 0x40e2025c00b0002026c025811b1dca3154862404b81620004001804b0222068201bc0b901360004005808517fa0b3407c8e51006e12c207ccf7710aa38c205cc09b0162020416680b88163026c001800b0e1e083c2ee40858136002c07c80008007026c0058001010a32b4058810d02162a84006800301360b3400585dd022e083c13c411781360b3477e8419010a000c00080b101360b347bb818d0182042c2f9800b0bba3b9402e87a3195a043455082ed1956062422e816b01672f745938aed16ae342c0598be48217000c0058313178902c6001830b00162f12042c0850002002c04d80b10be62ae435f813d166a3152058c0850006002c085830b0161042e00080030136002c35f813d18aa2cd42f7831114e50216000800b010a003424a8101954224d2042c001021617cc042800b0bba026c772820f0072000c16680a91aca3c8c0cc82e9020211dc6b983e5143a11740b588128203353486685ba810b0004042800b0201042e00080850006002c08585ef06162a846b285dd18c210a4595845682170214001800106222efc49a80370965021600180010136002c35f813d00ca315459a85f306222f12009d0c31979000e00580130216063c04d8cad17a2000408b8d9105c6138453a85830c12003408c84af0bba17bc81c85611cea06340c482c9157642f420e847702623b5454e8bef08de0d8c48a808501fa04ac5888b2d16762cf428382c103d2000a098cbd1048a0d648428914823317bc2148aba822f0004085809b195a002c5e2830d218a04360aa81851e65004e085800b002617bc6c88a751ab9004e085809b195a0004005810d059a3944009800d218a00de2148eb680270b34728821d02aa020c0c4818f195a3b1401b81dd00ba05046a68eb702be12c45828012821b042c000800b1fe60c34078843114e229cc2dd410b8002138404d800b021636442c180f9059a1824171800d0bba083c7728039021a12bc55c809f1e2904362148d611e660ed46a6410b8002026c00580f90203431455c8bfd0852125475b84b281f31afc09e8ee518a903ae55f8b7702c62cca066c00b00022ff402a8ab88137026c00580cd0001035e175830a81a701bc30440cd9aa617840068aa08147437417c409b8016000403780010016354c2588c4681270dd422b408d960a041a045caf5186a305412d8afa80df00342f0406d88ee04ea032c6331ac2019202ac055023101a624081d908a50196086810b00d63db202ccecf211a040202ac4290201012e84684b0807f080c5de401387da1d4c65a400b80160004009803f177e0034767837b160a028c6be403f801600045df800d0026002c01f844f01aa39bc7468826807f002c5df800100de18b42f78013001a00fc7678f1d06f610a45868aba807f0004037800d0c5a18042f78013001600fc185806514ea022c04680831f0a39d4209851507e6035c1228367059a178a01fc001001a0c1c7e88b0112662e7c07c8efd059a1062009c01300162efa01bc5b908620152009c013001601bc000862d0bde003400d8037182204e458d80d2806f0004037800d0c5a17bc0058037027210a41d88b1b007e28fa01bc06f14860004009803700de002c1de800d00362fa45e6820b0bae18b43008efd059a2eac13c8cd1060e0fc4439831d035500e608d82da806f01bc521800b179a00dc0c4800b175e00041de8b51057a2c8c65288da806f002c0378001001a2f341de865f04622c8c07e8084803708ec3808afd2081004e0058bbf00020034009800b000200dc214845306c601ec00d8d83014603a200dc03700160004214845306c601ec0098ecf090232f41d8801b00de178c74d83b50a6a303c07485bb1cb200e431688670c023ef201fc879100d00de00980a30271004e000800d0036002c00083bd173e2fa4227845d02d62fc401b85d717f607e402c865f031a06240348b23159a301c5a887e5002500de22780370cbe063c1424037889e012c0c582848037002c5df8001001a002c0378001014618b4300801b1d9e04e42148b1b08a612046be83a906ae32f4035813d1d36178c1bb851b07ae08ca00dc06d001600041de803f0bae2e7c5f4800108ba05ac02c865f17f62c8c5f881f9026600dc0ca8193003500de01b804716a1006e5e68bf1164604cc32f816b033211ec00d4059936a1b14483403f80da002c2f18b9f175e07dc01f8be9000211740b580590cbe0a140cb8195159a00de5918bf116a200dc00986650e490166000804b009a3c8c0668081050a065c0c8847f0eee120c0a185b9075e06c2025c00108ba016200dcbe900962b9c12b8be116462fc400d80371fad01b6005806f00da18b44dd85830b023eca036c083001601bc316806505d62154166828480b300fc2808baf16462fa45cf8bf115ce07dc01b83a300b101965d8830a80c7301c59b812f161d016602286f0807f2e0401f40398d1216140328d1915260fba005c001001600e402c84af0852423405b8119023a046c79980930c06018c05380a91faa00a403682cd039230a48078b96812700e4259406386ae076479381c3216a302c04d803280b3000401c800b00de18b425785ef0852423424a8119023a3ccc4238c11030a2aea01fcbad02622c8201cc001001601bc31685ef007e0f641f280390106180c781805900c629d40508cd50b2e) (ReplayFast.packedGroup 6 0x20415782ab06c6158c2a983f3086a00ec00a8f11021a012c2ea8a59152a06dc04d863f0c9206d204dc07b06c6293a038c0170a2600da025c027002e04fc01b83b7001a012a013ca2b146e009c0388a3b199213e427d8017001a42542ad85b7013617642ea80a5000205f415a80ab0c52061c0d384648157093426190b8814b372431485ac813701c451d8017001a156c311898c80e3009c6648017001a156c06b8a2d00e2180c312824d09ce000418281da80e3009c66480d7145a005c7a4801509f213ec006909500f616dc25984b100e20f2421a85d90baa043404d8001056a212c0f58cca8137057405e9013024901c606b8017001a156c07c402789f213ec00b800d212a00dc27e8e5d143a007c0138a75013500de01b8017146e29d453b4037802e02d403d83630ac6154c01b8a2b146e0fbc6ff807b06c6158c2a9803707de01c451d80ab02fa156c311824d09861be201bc01700e202ac27c84fb212a156c2db8a2b147600dc4c685d904ea18ac6b14071802e02d42ad80711456332405280d701f101c60558001002e156c2db84f709fa01c4041818f09c618942ec82b310420ad2038c0ab002e3bfc00085b709ee13f451580370bb20ad411f88211e46072c013807114fa048c22c903b21c500de515803700f60d8c27b84f909fa177c0988ecb0fb63c5c4f840ab802e02d40558037002e156c2db84f909f642540848a2b146e332451d8f43132a093431186290bb2180c3c78cdb056a07040ef84648213005c0558e4909f213ec84a8a030cde28ec26489a08157005c05a84e4814b01ec1b185630aa628ac51b83ef1bfd00de00b85db0776175401b813f0156012e24f844d152d00de00b85b709ee13e402580170baa156c01b8623049a029405ac00d145502964ca8a98806f005c1dd8037027e02d405240f98c4a138a05ac0170baa176c055c55301a6354c48740a5893e113451b40819dba28da01bc0170b6e13dc27c803700971bec0004037802e17542ad80371456332400680d7155500de00b85d50bb6154c27280d31aa600dc25883ea806f005c65390cf1ca20294519802701f21a0c41e4017802e00dc0aa8a3b146e28ac025860309660fe404081170bc502062b28553027a3c94155819e809705542ad86230bc20aac00080590b59005e01b81550b6a16bc00b8ee313f6018402990b30256117c58d87b31dd63c8200bc03702aa005c2f1804b034228da025c5b51e42012c040817c809716d402581370103433423e404b9e4216d427c84fb08fe3d9c22f8e4902ea21ba00bca37140e02ac02581551e4a00dc03d83630b6a13dc79080b502fa11fc00b808114663c5c5018a3b07f6267205ac5650b6e049a055ca3702aa04f42da803709f213ec0c28f21015605f4831847c815705542d080aa809728dc2da803702aa01ec1b184fb129629ec155847f0096000472e8f21150e3924589817508be21ba055c5b508fe156c27c84fb0bae3d9c311845f049a392405a898e806f05542db8037022202ac2f18109146e29d425983f90cce3b8410482b1195d042605585e30212045e1dc90cf0831042605585e302aa178401b811101ca01ec1b185630b5e154c1f78dff16363b8408440ab82aa00dc08887d900f616bc27c84fd027a3c947f28cad1e9610d458d82d71d96281408b85dd148a28d40c9839f0322062400a837b025e28040be80ab091613b41e484b30c56138a0c8c07b073e03942d08119002a187c0c8419382aa00dc0888f4b146a3c9427c84fd195a3b2c09e85af1fca2c6c16b8117148a17743ec8a05086a01ec1b185630aca16dc2a983ef153a2944259862b049a06440c780a3032506462d084e708ba04be03d803b025e100208bc5650b6e154c2eb860909660fe486786a3069629fc0518d428223039478c90e11be2163c63a40378322178401b8a371456180c2f181550aca16dc2a9811104de3b84316861f167d04460c88037146e17845158603022100de51b8a75145606442f181a1006e045a0d0c3e11f4500de0c885e30bc205542b284fd006e12c4081862d0c3e3be467b90cd0135045e0c885e30bc205542b285b70342187c00d830121a2168408b41a1832218b42f04191832228da0cfc3130dce09120c8ca410aca16dc0c886030c560bfc1268eb90327076c516419194820554515818d827a16dc1558c950c3e438a0c2c3e101aa3c9c1a5412785fe049c50d41638bba083c543415f8986131c3d54155828228da0a1c6a31b15050652088471df628aa09dc135144d04ce8698a5c816b19bc05a8a0a825f04bc5074131847e2702095c02100ba042208cc15d1c9e2f9a08bc5b7050a04446b18f03022e31d481d411782ba20f44228a651422295c52f8b1f1411044603d83630ac6154c677410d944e04b4507410b8e0621ca07ccd9b10f5035e0c78dc8818b12cc2588585018902e605c82bd15ed02e605c8b4a819b319c1208557199e073205cc2bf171502ce6ca80b2816300040ae409b896611ac25840938e52024a025c0271b06115a005c75b0601000e4cf815700650006000800b0006012c042c00d092a2a82025c00b17fa000437e80038002002c04d8003009617741078039010a062c1954085800600dc066404b8002000c04d800b0162012c2f785dd041e00e4241908d08fe06842da842f15420bac06b85831cee))) (q (ReplayFast.packedGroup 6 0x4160827904ea2cc409585d9020109e63b280010b1e0dbc02d805f04f22e8c5cf90e3172d0b061c5819b009a013c1b2419b82da017402d805f00c20e540cd87710ed205b443d87650d321daa0cdc3950eca008400f804d009e05840cc819b062a12dc3e487e10f820b043d243958042007c026804f02c20e2c270819a871705b43b7436589c231421b1c447031905ce02d8061083105b60b6816b1a8605ac026804f068a05ca159c7b706ca1eba0b6c01f004205ac0ad804d009e0acc0b68172856705ac026804f06c501f603e82b282570ec4859812b0b720aca0afc76502be0e1e0be887a858f0b1c5b34385860e0bfa1bdcb591846118c6124371839e139a1b7c77d04c61e2a1b4cce71d790d9e02680531a150d961c087d682db187c0b643639a8605d21b0c3c30b3e16ac25d8d8486bf12ec64e43598c5617821abc62b0bb905660788d3502b10d561388fcd17450d4e13187ea86a3251446242d78bfe18045df422790761fbc3f582270e3d003e18b8281001e052c16b42d585be343416a434b8f1a04ca0d8c0e503610d1e0a684bf1902198c67587410e690b5e299859d008107962d081cd08fd073e2f78069085213a413784950c56354c62a8de700960a7415082d7090231840f283890a7501a61988069095a10a42f7834718c212546a982950096073c799434780d2181425684290bde12540698c55052a115c02583b509010cce1a081db17a101a627483330c3e358428584951b8e22d403443338c56373430343318c5613a2197c5ef02c501a621480688657051c81586b503010c4e1388ba286230d145fb430d8c56189a0a0c3051f56160c6d68fe31a86050217bc62b1745010e25b80430b590bbe6af8ba285d30e8c73c42e7874604d432042db887e1cc2169c46109d612420fec919119507ee0fd81fc85a3060c7f942c58cb20d520f6c1ed08010b060a58a830d3a168c2d58ceb1f3a15342a282e6857b1e7c3bc824d862a0932153c3cf1b922f0214dc19102b50a560748ac8836b353c0da42938bce231a13ac04f1aa909be21481a084b70cec000879f02f909661d98e4313f1095e20e818c84ab085c35e859b0b3e137c3724097863a025a126c14512f1092e3158d90837706ec116424586362da2120c62b20b108ee1a786c30d8231ec63185a48473111c09942378b72111c15941db923a076a117c82b10821f9c199880883b7076c117421f843e17b211acad704b102d6250880b016a2592119c11110160c5c3ff42318306056a00ac381002908be4578317116508b63b6818c845731841548c64844f15e43f5421b8dfe344c801420b862e08b206ec1491399001e00380dc8407001c74341ff800e305a0fac007054d07c600386e883df001c2e24005800e00120f5c00708dd07a60038cc283cf001c67141df800e2c320eec0071a7507460039038839b001c62541c3800e1e4a0e0c0070d5906de0038fb0836b001c7af41b1800e416a0d6c007142d068e00387b08343001c650402f800e00ba03ec00700f9067e00386cc822b001c08a4193800e42220c8c0071f0906360038db4810f001c0434185800e35f20c1c007049505c60038f5482df001c7314163800e3aca077c00701dd055600383e88283001c3b340e9800e03a209fc007195504ee0038cb0826f001c2b54133800e16ea098c14908e9010e00385f31aa6010c846412f8292032a005c2830015049e0a48720822f02f44414111864e3a4a086c5751019042600385f1072d01c60388bb4802f16ac00b40039d8a000a07cc4d71b95032e23a8dd10305031663890a8816b052442d40ab800e04f46c985ba814b001c2f98db51af9026e7f58bf280e301c45e0407b82e205ba038c17f15b9012e0038042808b16441974037892e2a2a013c5eb0e25006e8568b42802f173c2344015899a119a003ca2b146e006c00380170bbe0034301801509ee20c441b883f104615bc2de882b0dde205200dc227000d005e27c84fb000e003484a85db0bb2029400a807b06c613dc52d87db14a620d2003ca37145601c42f1802700f613dc27c80070cce09bc0d081e70d2e026c1e480ab086a00641b88a30800f01c42f086030282178c2b18007052a006c062400780e2178430181410bc60ff4013801500f60d8c2b18553006e005c1f784b5086a27fc0038a32802f01c42f081410c0602d4189828f0bc60ff401b804b002e009c03d803b1e46032c7908a03008a33143578a27144a0b541a38a2d21a222d412a40cb80e205042f183fd006e012c00b8027002a01ec01d84f7105e1d7432186db146a28cc2498365082102d60a080710bc60ff40258017004e089405a828f14421a4c8688a22816b005c025814100e2178c1fe803709f213ec7678a35141e011c0558435025e11742318f67146102ae0388efb0bc101c603881550b5e2c6c53d8a6c80e305540558a2b140e04f415581630c061b9c03840ab946e0554792801500f60d8c27b8a410bae3c5c4178f211456180c0c640a580f60d8c2da85af09ee081c15483a08137289406389fe8103139419d84e280e315942a98eed19ad012e51980cb144900de09990d303e22922013c13b1469005e03d839d073e2a2200aca2b002e009c09f8037076e003424f80810206048c03d84f909f6005c0069095004e04fc01b83b7093e11340388a81072a) (q (ReplayFast.packedGroup 6 0x80600087f083ff0de4753837683f73fa443d40e7995a360c07382fa83e707cc4cc84b9132507ce26084bb138507be4d589a71a1e24a20f4cd6d06ea15f468183f3077239ba0ebc163054a0ef20d2c82b03ae069416e81e90b4e063420e87ef10621fac10885770226111c38a8daf0e7e1a4411481b3056a0b2438a87430c760d243fa41e98fd606943f887fd190a1d0c31d82cb06921fba0ebc4ad061e09c40898b96837317d440a41a5895a20fa0afc5cb03ad01ee273807a827b09c4177412d84e22e8c089c3530fdd038660e8c3304a62c0a06ec1b7185d00be01781fe81770f147484021804208f203fc5f300fd02e63888ae480ef10843e54047809a057a01ec49b093a008a004cf03001100d603b82b302c607bc029400996da113c5df8a3904ca00d40048197008e1b8c2f04035975e011c5f88135089e00245f68b5101c22fe458580b908c2044c5f4866b156a00d40d28be1070601d41dc8f2917f600f40fd40b996a22fe458582d28133037483389628013113c5df80091d9e0a947978a39066d00265df80b9089e011c5f8809900122ad204cc201150d011e5df8a3903d2113a004c44f01722efc5d7800916a2038465b8bcd03721994096804705d22fa40688099050900260f981f7170600245cf40b98176113c5df8b9105562ebc05c82bb179902e605c844f01762efc1578b8305562ebc0f982a5147204f45a88f2f066f058c764413d82d60a3c09e40b9889e02ec5df82ab175e0abc5c181f3051e168465b8b51017204f6070866c8177113c0008337027a02ec1424337889e28e40c2416f885205ba193cb6b09610c660269022859f17540db8bc484cf0d2c6004265827a0aac0c2425b8096354a08fc2f31b92058c55040cb804221ec41880cb0292275a065c8cd004221ec41889d701962682010c8cd0042259c4188001128634cc35c871904b6047c13282670f861f1c4a185b313da0c644f586170ba2343c28b8519059e0e6a18cc5b313da250c2218318823f250c08f89eb106618ac22189ed0633343c4f4425b928634cc38686c1063221d2010c83100020cec6d68943207e0c7c418800104b60cec1418dad004209c461842c18dba35e214bc027062102be0c68340802f02bc08784db0702005a13cc62b17f9095e30787ef102e1b52122c28304f1089e141816281f303e441c40039426000a0ddc4e7180103e641680f913de2104715800115de22120c5c62d06a9049e0ae814d024d03e607c8959103a00040a5815d10d62564093c341048903e612b89bf0ade23cc40e80011bf621ac39b81491a0211d44c5407f885a0a2c09940278022009c03f805d01f2063400040f981f20cec42040f980fe0bf42ac8bd50c1101fe1838305000220ac42085eb067620541e187fd0c56358468a82271019015e19b8ba2804f004401380f9060e00043f587f10ffa049c3f74027802203e4000816b111a00443f785911d4e183c01387f1105620343fe82cb024e0f04678827d1062015c3f58d110e961d2425e8c030d421aac6738d230e3a167431882970366430a013c7ef0b223a9c2f488310fe21d7c415880d0ec61ff441b850f0db2009c1e084f30ae21d34212842700fe153a093c5cd0d9d03e6182805d031900464d980f904ae22fc19381271fc622444da80110a1d049e12b80f9024e22fc19389b3028a062c34589ae83170c147478157117e0c9c0d381bb04e222441318c2b031e062c8388a4a84af03e418289bd14323ed2093c0f9136621a416089bd065226d434e8ceb04ae049c40d42c1860a18ac1608eb5017a41fa07cc397137a0e744d98869065226d434e86751036052480580f902ce03dc05e809112662efa1cec00110350e5e12589b3136a206c44888bf04e200041318869173e12fc05e8ba0822b17bc182828302290e56000882a871f12f426b887a86970d2c2d6435d89c2073a01bc03706b90e2e4998ae702fe2fe21b7c1831be10db64028d3d10010d0e1a18e36842b132c60041538b46128a03fc07f042e08540a942b7a1760ada1b3c62b1c610d962b0861d17cd0d2e000828c838b14e40e2850c858318ac30542bda01a0c4a0a0cdad1f360cec0a041599f92056a063cba1018e2ada022c27f0089007e00f81588567007c1a54279803e0af212dc01f04b5087e00f821e845b007c11641bb803e06ea001c01f0005002e00f800a8127007c0494169803e05a213ac01f165d09ce00f846a846b007c33e41c1803e3ef20d1c01f1999066e00f8c4282e7007c1b6416d803e0702071c01f01c5057e00f81a28257007c21c4101803e1e7a03bc01f0f19018600f878280bf007c3bf405d803e1dea02dc01f0ef1014e00f876c80a3007c3ad404f803e1d5a026c01f0ea500ce00f8728804b007c0194023803e01da010c5f102c612c200fc04d003e18ac02d401f82da040400f87b902be04040b9804f071e1eaa00fc051004a008c00f8021125d01463f08cd90e92339c76b87c0809b01340298173009e04043db87af07ee0174260862d00a6013c0808051202a0acc3eb879b184207543c5405d82da1dbc080823c809f013c02dc1730042007c011802506ce24ba027c04f0202138a027c61f02561d94000805d00b60144026804f00be018481d8a7f1b5a09cc1b78b99046a2e1c3c08b4482571394080c765009a013c1d8819b0716) (ReplayFast.packedGroup 6 0x3c404b85e300da3a6c29a8e59148e001c6f18184812f03c401b80970006018459485ef19ba007c1668c5a81e300bc001833e81a7025c017800300c2007c0008233006e17bc66e82010b7212046a681cd001a38c42ec833f001a125c5238ce5040a215c28e4097805e000c030801f000208cc0098201006e160c08e811b1d9e06542398f59012e2a1477285dd0c062f3204bcf59035e1b9c5234013805e000c030801f0402000401b85b900b2004c04b4053867e291a009c013006e00bc001806100a6007a009c061003e00040178003006e160c08e8f5901a603c4009851081e303e4094881a81a7018402c83bd095a2a6c861801c812f11f4242800d023a38c47ac8233067e176452340538bde337430c402f803e13840308001106200dc2c1862b06ce034c00682cd15ca32a45ef40038496000c030801f0002205a001c03707c63644144828b060e007c030820100a6000c01784710bb2175424a8c29095e069c0b685250b2d000e00f8037060e08742dc8583012e0bf40018acb06b60e242cb813a812f00dc1f182890516007c2dc82f3032a065c1108481095e05b41e38d5680a70c1c5e0401f803e014c04b83070dc2323a04bc0530682007c3f3805300c21fc433f80970732049c4058bcf039e09344014097812e2012029c01f0fce092c02982e91009014e030801f10621f9c125815d0c5635641ae8b710b06034c164814d100610840a0401f806e16e42c185ef00a6057436f8f5301e2077c10e8d91003e0a6c04182470336070c30d86c9071a1ada0cdc03700a605742dc81df0dbe007c04482f309d22f04038819b1769014e02981e506220d0411dc657176907961b3805380a60c1c04c8b7083a70c1c19941a18bde07940e7813880a718ac30183070682068201cc253177d00de03080370002014c315824b00720cf468a403980c2014c01b824b04de17bc09c85830c56034c1b3800d00023bf41ab82e3095e057455c823f07ca37046c5403780a609bc06580610b0618ac1b3828501a6003420e82c906ae083c0a084e1106600e401b414184961fc43f388110282200c1b686ff0c760d3419288b0828309fc174831b0a59014e2f7816300c20504100823b1366171c0308001040217bc099841d105a17a412b87fb0e961d2419182cb0b9a09f4355869f0d020b0c402882903a608bc4c8805284770184000823b1081014e0ab8052847701841008001106208ec119881b049b108441884bd0d3a15242878ceb0e92128c63d854d05be1fca11dc3071b6e0044126822e8343195c5e6414182820684117c21d0709068632b8343013208ba0a0c15d060e0d146db4119906220ac2cc884080c3160c2f78f3d061208ec173814102c600d409984af035a10c421782d500a6018479483c7068a04620a0c2e704760c2479e85830bde05040d0826f02ba00d4218842f05aa014c25781ad00c23ca41e342e79f3618ac11d82830b7202bc32b84e9058a2f3a16ac3091e7a17bc2188429085e00d4012809f095d08ee18485ef006a08ec116cfe302ae08b201ac031005200d2136c1db044508ee7cd862b03b60cfc111c3091769085e79e8f9b0c5606ac256821712e60ddc4aa42179e7a3e6c31581ab095a085c41583791081085e79e8f9b0c5606ac2568223042e26f44f290170dfe344c2e442178812102c11286990f7e26cc3dd831d19fa08ec3a4874f0ea231ec31c863b09de0d3424681f704da0b9c10b86b105a906ae0d5887286f3205464f881a86ef255c4b184170b9a246a111c9ad12aa1a644cc41ab880e06ac34c8222853b0a742f043558c5638821a9c843207e132c7e643139fce210a15ec737008108a637a8d8119f503ee1a982290c56089407d88b084530af4315822506aa04b41898225201a1f7c114884286ab0a3c000812c857b18ac11282bd0c5635cc256828f044a286418580110bde0a54096822504e20a3c0008db901fa210c58a435385ba18ac112828f06610cb61968fa118fa1c22189c24b0c560c4a1a4cf3f0fdd05e65a38adb02f22e9a19bc84317450cc61858bc485df09fc295412990561ff4094881484b30c147d5825884870bbc07e8147120e0bbc0a38001048603f419b833117f90cde5fc838f097e213c3158d8685df051c21a85f302722c8a121c0fd1202051e1828bbe816b0c24121409785d205ac16e815d06360d045b48147016a025c3fd42e982d60b740ae862b208620aa172cb4d1812306200ac5cf00290b4e0a48d670d0d0aee19f81db176901062fc85fb0b3a167c2a0804105c90ad62b7883683fb22f446883c3070213345178ebc81c307f4070417f97322e840bf8ad88193002457340c787463e42061c0c915d2030c5d080c70f3a2f02064cf03018f2adc0648beb1cc2031a159c29d0265069625981a5096108e615082391fc9061e0c3814506760c54455900d1f9a40fc4bc82ab211a004203ec5d900f90aae8068fcd0e560d42152c05f02650a162f7813284cb287457242538d660f845dd4223887620c20e5cc611c62072a051c0a309cd088621a802683fb2dd4579825115f1066e0fe838f1f7d047e2b482230442066a088c7ef02220c7c3ff40e781ce000455080431781039e00086df18c217bc2738aa11aa6058c08f8c55092a35940738e9d0cb908a625f8c730ce63662028c28300a2028a108c4470155)))) (q (q (ReplayFast.packedGroup 6 0x4e421a8371004e01da030c005000e00e40298c110bde04e40038005000200e40298c111d9e0dc4846806c80a72ff402985ef0529014e0038039000a2ae201cc039000e00040ae80030bde09c402982eb05da0904065816300220bdc421900d1b72403a029c0390c562f1201cc007000213a401c404b953a1bd40594039800e00040ae8003007232bc656805918ba0d2c5ed8bc0807300e4003800102ba039c175804b095202240ad80f303cd012e0018271066d00e6003800102ba000c2f78b8f0306056c04482d704e200e43018353172d00e60018271000a001c000860d173e0e2c4214005800e00042f7836f007218ac0028053059a01a2002c00700ca0004274803900ca001c00085ef00c201a40358193000601bc053801300963c8c0ba887b000a180c0aa8e2d05e23392002c00300de029c2c080650bde0184002860d0cbe003403bc34b17f101be03080390bde0b5c0434069800617bc0548c8d0b02021a032c62b0071018601c862b00a7014c00380010689014e01c85610026012c17e8603000e00040018b9f179a3f3419488428097001c00080030616057404c8b668073001c000803909ca00e4003800100060194025830b039e003400880530c0e12bc1f2908480a7000c18580110af61604302837d07b9012e01c8007000201a455040398072001c000805310f6000c791806102f617bc0254061978a300403785ac80a721ec00185ef061a032c81f8271036a0b9201cc0070002000c01c830d0c4609c42a8860906160bac17b8b71201a05244214039800e000c000833118022f14021885f002200341328242803f17bc0d8400780061fac0298007003e000c2f78831007220644d98011100620743158aa1101e0c2c03784bb05661fdc20e868f1a2e327201cc07700c200e43f8407780a62102030c06100a617bc00f882504ba058a030c01f1046097413740539056014c0308830804f10a41de81df004e0682030c7f1097a1a943fe4053803e208c12e832f1062001c4d98011097a200c19687f6800f014c41880070c5620ac42084bd10120cb43fe4053803e001c3158823105620c40298305048a2102029c0070c5620ac41887f11bb22102022c0bd180100e607d8830805f0c8c49b401f800e18ac088882b000e18ac42085cb106212e400181130d8e1852009c00304e1001e09680038006007c4118007003e004c0884007803e20ac00f8007028a004c2118118803f00e400980030002139c00f8307005d00e6001801f060e0a0c10e8013014600be5e080130006263200fc013067e076c1118003000e05740a280130696080400088230fde007c6988d8908460bbc405401f905a011440240078026000c2718053051e001c001801304cd001e017831500c220c4009800300a60a3c1a5801f000e08bc13d80390bd21fa430a82970e9201dc40f87fb0912107c547908e8073001c117830700c220c4009800300a60a3c1a5801f104a1ffc01c80270912311201cc83100061f9c076862e800f000c0308823005e0c5400388310026014c147834b003e08940618b6f17e62c9406f8489091603fc330864f012a2adc01c86c30d8231ec631807b1bfa202a03dc8310026000c147834b0a4e2f0405c881d0c06106a01ccbc1069a08fc1488b84805f0184009805317ee00e4017800300260a3c1a5807b179a180c61f407b802608ca017c23317a1001e03080130006014c1478ecf000e00bc271819c800f014c147800700f6004c001806c800f01ec2c1860d00a60a3c2f78007095a04e2003c0130006139c003833e812f03a47ac813280f70c1c029828f0bde01ec14a82e280f7004c18380610c0601ec1198bcc80a70184029406d86962f02030c0130006018400084e706962e72030c09700263f8c13640538fe2014c03080b51e5e025c017806d0339025e7f1807b80260cfa036c0530026000c2738061016a3cbc00f819900da1b246f18cb90bc501b61848ce480c3000c7f180130bde080c2718013067e067401740539e7a12b47f1800300260a3441884e3082606ac5f5402f8026000c03d87e6803f007c01785d900c2014c3f88f3d089a02d2029c01f00a60c1c04b8003104620c4009806c812f014c1838061005e175400f880d1ada000c4118013108220ac40488370b9608cc211854280db2104415868d1011014e009801f00da00bc2ec85d500c2160c306844b0fde362476885ef087e04cc14781cd012e014c1028e58812f004c01785d9006e01b6030843500260a5a030c0030fa229f413b801f005e17640018013051a00e45e08d2b054500e6009800309c500de19f8ce4805f3644009801f04660cfc5e8401f8026000c00f8f9b069600040dd401f803e004c00185ef005e3cf4184807d1fc612b42dc819f007200dc11e82b7042d007e00980030bde007c0178f3d061201f47f184af0b720a1c24e844d024630446538f13006f02bc11d402f8026000c1a5800109ce2e3a00fc0131f3638c400081d2802718ac2d9824b0006004c0008c12802718ac0098d610b661fc412588311056202440d881519d21fba009c5b30fe2000c1258823106220ac40688090e361bfc6898348800f0f8c11084ae800700bc001833f000e00bc0018061003e00041198bcd0c062f42003c013005e034c238800300c2007c0008233006e08042dc85830bde) (q (ReplayFast.packedGroup 6 0x1b7c2dc8071092a007a038c5dd20c61202031c6b3018d0186225843f01ba1442021c8ed114a221c480859300c100fe15f8b40804f31c415e401f80ca2efa00ec7471b89005e314801704be007c460801d1a11007e12f80a502b9007658280170be2060c224801e802f18a46c085870be2060c34d8145003a009c2028e611cca028c0f1812501c202e400b4027804e37c474040278aa20564222844b02ba077c6ee803e803305ac36f815d004e1c9c021869b0c52189c2a8855f1b02060c0ad8083014a00741c9801907de11140ef8070803300740b58d81079210d41ed8e61160a2a9c060817f1bc2018c04d8ad3010e0e7c00c85d71d1a05e486381f709fe0daa00cc09b073e2b4c57581f90802124c00c84c517c5029622884471d022c14052404380e605ac0ae804318010216042895481b710346e48bbe81b326d4032909881af1bfc3a18c7881a7377c67c8e12806b00d4116404199820102064c0250206068a063c069018720c43fe8809102a20ac25d87ef1a6609547cf86bb19d6299a05cc1fd1189005e00b8876816b363c8418d8c802f270c4648999002e277a059c05b024a017c0288053002e00da057c33b1b5a000201ac5f3060600d200bc1d50b1a005a054c07317f9029e264887b13ae13544d040a383e6275c5e589c8812b012c4aa895d012a258a042c085117902562de856f0ddd02260c6842900c9021e5708bd6807f00fc0fd400380060692042c00303dd01f6001818a80f7000c08b40778006357a039c0030c5901be001830e80db000c4f64069800620fa032c00309610186001891080bf000c441405b8006274202bc0031299014e00189aa80a3000c469404f800627f2025c00312e100e600189e2806f000c4fb402b80062282013c0030965007e0ee810680270f0c642873f0e6e42bc149400980123512008c0031a3d001e001862d0279001644d85fa8007001400983050506007c00189f905fe12bc02f818c8007007c00980070006004425782428007001400981470026001418280070056000c01b8187004e007c33880390b5a0d8c153403980260014141832e806f004c0158027000a0a0c2f7818f09ce058c00f8013000a000c2578258805700140098305003e0a0c2f78f7517ce0a942574027800a004c182802705ea0d52013c0030026001418282710506007c7da826f0bde2f9c602833b004e022401583650c3e06442ff8313173d00ae0098005060a2f9c19d8fab003e3ed45fe8363000a004c18288531936081c0e5402780260014182833b1f56007c7da80330211007e0098005060a17bc1418d6500fa000c138801f002600141828ea700222e5c5de8351091240fa00fc00500260a0c1828d651d4e000c2c08dbb003e3eac2f7818d022a06b401383db1f1e175c4298b0502dd009e002801305060c146b2805b1d4e000c2c08dbb003e3eac72183730bde01f40c6804f04e208c40418089022a0fbc06c84d9046a178a00fc00500260a0c182805b0202000c0288186802700142f78013003e18ac13c8027082616041ed81d10b2a00ac1ac83570456050a015c08500a5009e009801f02ba0084315802715ca02140f98c00804f000c009815d003e09c413c862b031e13841aa802705b6012c0334027800a004c0ae818f003e18ac31285510bde060c0b08089000609c416880d906b20d5c5e882d901c607ac0858bee803f007c5fe8027002605740018271173e3f3480684bd171e063c0ed8bcc803f004c015815d000a17bc01b80e51c9601842ff8239003e178c02b80391cee2b2a02bc013088e12bc02b873080c30184009803701ca392c19384470bde02ac2f04061802600dc0728e4b0c063d2c2f0405388262c142568cec809700142f782b2806f00dc01cc02700260514001827103b60cfc1558b98806f009c0098145000a000c2f780370576180c2f082b3083a00e458081db067e2e647e68599201900e62f78005057600dc301829d002605740c1816101120b440138ae50312035c09f804a806f004c0028e750006003424a80850baa12bc2ff85d9057200dc1ed8e651f1d00de002800d002617bc168849703060584044802b000607ac0ff81c502d209c406c4027800e004c73a815d000617bc0be82d1004e00dc02980390c0622aa02bc4ad0c06004c00285ef0b020b440c1802b02ba392c11c8e550bc601cc58281eb03fe397c74d82b10b72036c56540398b0217bc0c18003038200e45808b9e80a7000c81f4037806e12bc0018271207e2e7a01cc00d177d00de003801302ba05f400285ef092a058c2148acb006e178c150829f1aa233440ec4037800e004c0ae817d092a00ac00285ef006e075c2818f811d3900de01385d70006180c1388036804f001c009815d02fa00ac00285ef17fa02142ee85e1004e35840b18211053a19746308e9c804f004c5fe85ef095e16040e88587000e26d40018027134a22644ed896b128e084c105402780061cb2009c013004e2e5c02b8027800e000c013805300720b1a029c0031116098c4584027800e000c5fe802711161e844b1896704d609a413187cd019202640a48f010caa18ac4b98dd7097a2fe45e6869d032a18e45a884ef018e13c2013cbfd0006009c806403982964032013c7cf000d0016002862b00a5001601c8005000e000400185ef00a63044030830b0c06) (ReplayFast.packedGroup 6 0x3f45918f1d0faa002200fcbbf017a2f0200bc8cd000e225c70f8737002e21ec0108c630e2e27ba00bc0071062225c2bb85bf02d6275c82a82d310c6032c4e44015800e0ad43f88823106220542e0882b0dde001a009c4a71e0a0f0c4c9400d8afa321c6b68375002a003400b8013037a007c0518025085a10ac019843f009a087c04f83ef080a0ee43de841901a2346c0118f7302ae0bac272801910e2219443b866910f5009600a80170026028c64381bd001a35b410483750afa115c6d2803d1cd6028405d80291a3a3afc068802300fe033401281df1ee5008e0638023000200aa014c013190e35b41048375002e115c01e80a11b4a00542ed80a3037a00342b3804d01de060c03f80c7191600042728099024a03ac01f8b72803f321c0de812b1d11004e6b68529002a00346d28029003e028c2af8567190e08240e481a9002e15f40168013000213945fc4013800e1fac40a882b00261fba016c0a3005a000c0aa8001053600ae27283ce805336946438d6d041200340e4802d0052005c00a852903d2000c05180011ea613941e78f23191a01ac090817510e2219443b82e11101008e05880c6802f005405180151ada3694735800d002e008c07280e900fe17c406384e30002026450f4023990e06f41ba8273011a0c6200bcd6d1b4a00542948017112a227444782e11125005e0068d6d1b4a00542948017003f23e4480890d05c223b200bc017190e35b400680cf036603dc00385c10aee17cc0998c85083a1cf4350829904fa250c4948daf127d005e6d2800d002a35b42948007002e25bc470895d1116255439785c10581005e6d280f7001a00546b68529190e06cc00385e7002e15dc109801f11f2240448688ed09ea162c39783c318d1007e2bb80f7190e06cc2e0827f0d4d005e0038887113a223c44985c104fe0a64322872e801b0054643801f001a111c15781f50be2138c0518a6e801b00546b68da51cd6266c00b800d0046321c0df8d6d04120dd40158457017605c40db803d013a0322015c373003e322400b8c87037e00cc04e823500de08da011cc87037e0dd42be81eb06321554143842d01de03d2006c01f1912005c00a857d07c2028c006802b03a2008a015c5f109c628f2006cd6d0772007c20c80d1002a028c1f083d1002e321c2ae800d087e0b3a006c561190e06fc6448093011e057401584e3031e186c006402b80de2f02011c06f00c5007e64381bf1ada08241ba857d003e3a2422d842d009a340c1f980d50079007e64381bf020601340f440179b4a00546b68e6b050617cc64381bf06ea15f403f818d009a047c0b98137003e0aa40f4843f0bc201cc30d861d0602055c00b401f990e06fc6d280151ada3224735807f02e60dd408f804d031a0a0c2be805d05f2020c0ab83f30006111c0518081054d005600a85f3044e00542f9842906ea3ccc0b1818500b201fc05582891aee011c30d8072802b00542148375190e1254799850300aa025c2f884e9000e000410088090ffa2984420401588520dd4643801503ea3cca00ac3750afa01e46438c8b08ba321c6b6820906ea10d424a8f3306e6041415682af0046298c5348a6b14aa02fc01d8135073e01240f6400780da00ac01c8069002a013c03986990096007c00080571b7e0c8c3a78e050c7213c400384050b1e05da00fc03900d201b400a804f0d32012c039805f17fa01ec10a401580620054034802b0072014400f805f025e014a00fc00109c202bc044801e806301a403680390096014c028821b0ded00ae01c8053097601b200fc27100ee30e200ac05700b6007c00a805f0062013c0348053007202bc76b802b0dfe18ec61b80508063007c00a805f00b6183c01c84cf00e6001c03480010b1e300200fc0530096016c06383cb0071005602d806d098a00540288335003e013c0188037017a187c5e6403780b6043c00f804f02d601b426285f103e22d4a018c16b003e013c05984e51b45007e01c805b09ba01a40a48181067219ec2a28368802b012c1958068801b00c45d18271002a003400f4031802a00341a8801f8c4e12dc462801f10e20c945e8401f80b623144e180d71a26208c057900312b9005600a8d150e4600dc04d801f001a00c404380670702314c611848903aa24b2018cd151e6e0e4c1c8803100ea1b240f0808a802b345400683ad090e00dc00f806100ce0e0462480152021019e494831f183d018682e8dcf0bbd00de68a89a90136189c25b8061016a277c01b90911b6215bc4c08d6d13e1018668a800d014a026c312855f0aa217c42ed806707762f144d48ed5041a378c6638271197e127c68e806118b22602052c0a50172021e2f0801f001a18942b085511a2a17c43918203010e03045d1825106f503062ee85e1041e1b2466382710b522ff465f8dc3038e111415982488173026c31384b71a2a02d601b8db31371029600f800d1a2a3cdc1c983911cd600c42f28ecb0d92022a04dc00d00424162043cb611891007e68a88d1117a232400a8d9d05c1003631384e1001a007c043822910b1021e31384e11c3a2f4200fc62709c217c412d8070801b189c006847309c218942b080b50bc100362f8801f001a0bb40b18070801b345400f800d0c4a158418085b9051617842408f4f197a3ccc038c06517f9007e31384e10c4a158468a8e1505f2))) (q (q (ReplayFast.packedGroup 5 0x16003823d0056007419d801b01460014016800b0bf61cdc6808013028a09d40c6801b000e1fc44118d251029002e00e833b000e002c6d68015001a0432005c0070016226a016c00910350016003833b0036002400080af031a00144d7898911762242002c41d0036001c13a8145094a33ac3a085fb00160012015c01b0146001c11e8009018e1d1c38284f1005202544ab802510e500a63e9814b0b3a01042524025801a25b200ec23d00360adc003801d1082274c00080731b622f14011856f0b7a17f44b9830300f9007611e801b056e001c0af823d00360adc003802f0039008e00489bd130a00344fa402180120084478401b803621dc49f802b12c6008c19d80250e8618ec46480291b5a00c2014c01b0051008e4f2893f0046270c2e988c920a61d2431b802480570b74015401b93ae0094011893f0e6e318c71389e502d617c40f887430c76270c262810f20661f1416482610035008e49f8009000e26cc214802b005a21dc0c689010b820b2c0118f990e8500b60158009136610a40c683948057009439b870d1ae100a61ca8876804700244d980071a7e17dc4ee85750045009600489b3000e34fc6fc89dd004700344be402191ce00344854017800e15bc700800d13d1002e0068dec8013001c0048e230e6e34040058023127d002e0038e230e6e1c34680800b05ba16fc7cf80091ae234f445e400b800e00242df800b12c617e44aa90790e6d002e0128021028a005c00385bf0bf21d0c31d87371a020cec014802b06060634005841d005a24fc4648031986e2252016c00700120d7c64189928057000400380090b7e17e439b8d01105610841af88148053001c2df85f90e6e340439e833b0bce28a466f8deb05f6317c25b84e1008609ec014893f1386107c3234029801210841af86d31326174c4944017802e21dc00b8435000e002421088510e6e34041af8864804b01cc21a8070804710841af89288043001c00485bf004610840108029004a108400380090b7e17e430987370d2a340470b835f096e02a400385bf0bce0cec45e869b135224a4613831f11ee23b43f18c3c8053001c0118017086a214439b8d01014e385a012c5f90e6e34041af8954804710d44b188c900ca001c2df85f90e6e318c01189e519e224fa011c01710ee0cec8088bcc802f00240b584c9002d008621a8064802f001c00485bf0bf21d0431c816b09de13c42028017004201cc5fe8177017a0d02010c435002e01948494017802e10d40328bcc802f05ac6fb4009800e16fc4188017001221ec1c38021000227bc01a8da912cd002600b8831086a05ac4eb8065081a036c0ae8dad120e) (ReplayFast.packedGroup 4 0xa004c0010036002419080d8800b0024000801b000e255c1a389b4800300140058001001a138400d8007001e23343c288bd0f120f0c25d8011115a22c43a380d705020c5c36b8d131baa34340a78151016e15042a3821906fe36bc1ff8403084a102c329400f800a002c000800d0036001c008800f1236250c49483610976228c68980d6802310a4270903d031a1654056400f801600040068007001e259c4aa8011002715d42b7802512a10046003801b000a002c25d87470dae1b0c18f8001001a13842fd873f216202dc1bf8e0d049e0d3a007c0070036003c061400d801226d400480070036262445f84bb0b2622440088957001a206a008c009015e206a000c01b0012001c00089b5137a12f46fa4001800a00040098429031a006c0038073002a004431885b10886021200ac007002a28344b340158036001c25e863d0b11004e214818d0036001c4b9894f001e2102006c3c30976052c0208f9c8003002c00088410026000400640138036001c29e853f0aea15bc00b8021004612f46ef87470e6e1d2468081530c21003600d81b9000d002e00584c910f5002e09280070036002c42c80290fcd002e00280070036035c31d800910d210a40c6884d082a2122002c00510e221ec003801b001221a46d8885d001a21fc2b7857f10c9)) (q (ReplayFast.packedGroup 2 0xe000816b0036001c0928009000605240058017019617ec4e4873709a219e40c0400b8002006c0018149000e05ac0928009097e1d1c06b87050cee13bc0b28167090e03dc048800b0642425a005c001003605240b580bd16de0a9c00c4003800e006c000816b024a20c419084bf01a6007c84b87f10606) (ReplayFast.packedGroup 1 0x1c00180c30002006c0a480070006001400480270026001a004c0010036001c00180c50bf61cdc680813112a9000e001800102d601cc162804517f9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23498 : (runProg 6 (evenMask 217) (s23498,get4 s23498 0) p23498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h56 h64 h78 h80 h87 h91 h96 h103 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23498 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4815 u78 78) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z5986,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2001,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2001,Z2001⟩,Z3199⟩,⟨⟨(R u65 Z202 65),(R (R Z5047 u56 56) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z6638 u46 46),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2239 u123 123),Z3491⟩,⟨⟨Z464,(R (R (R Z5393 u56 56) u109 109) u120 120),Z464,Z464⟩,⟨Z1499,(R Z6998 u30 30),Z1499,Z1499⟩,Z2576,Z3756⟩,⟨⟨(R Z728 u16 16),(R (R Z5698 u56 56) u120 120),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1782,(R (R Z7402 u16 16) u80 80),Z1782,Z1782⟩,(R u117 Z2787 117),(R (R Z4196 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4869 u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z6294 u16 16) u80 80),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),Z7615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3257⟩,⟨⟨Z270,(R (R Z5188 u56 56) u120 120),Z270,Z270⟩,⟨Z1317,(R (R Z6733 u16 16) u80 80),Z1317,Z1317⟩,Z2310,Z3566⟩,⟨⟨Z541,(R (R (R Z5450 u56 56) u91 91) u120 120),Z541,Z541⟩,⟨(R u32 Z1559 32),(R (R Z7077 u16 16) u80 80),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R Z2660 u123 123),Z3806⟩,⟨⟨(R Z756 u80 80),(R (R (R (R Z5734 u56 56) u103 103) u112 112) u120 120),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u4 Z1834 4),(R (R Z7431 u16 16) u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2920 57),(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4900 u56 56) u78 78) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1123,Z1123⟩,⟨Z2164,(R Z7743 u30 30),Z2164,Z2164⟩,Z3352⟩,⟨⟨(R u4 Z335 4),(R (R Z5277 u87 87) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,(R Z6841 u30 30),Z1358,Z1358⟩,Z2406,Z3614⟩,⟨⟨(R u68 Z592 68),(R (R Z5487 u91 91) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z7185,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2725 53),Z3878⟩,⟨⟨Z901,(R (R Z5789 u109 109) u112 112),Z901,Z901⟩,⟨(R u53 Z1879 53),(R (R (R Z7450 u16 16) u30 30) u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2953 57),(R (R (R Z4636 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5004 u103 103) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,Z6469,Z1182,Z1182⟩,Z2196,Z3417⟩,⟨⟨(R u1 Z398 1),(R (R Z5336 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R (R Z6938 u16 16) u80 80),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2446,Z3707⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5559 u109 109) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1706,(R Z7264 u64 64),Z1706,Z1706⟩,(R u117 Z2745 117),(R (R (R Z4034 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z967 u91 91),(R Z5831 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1965,(R (R (R Z7470 u16 16) u46 46) u80 80),Z1965,Z1965⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z4720 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z6066,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2035,(R Z7522 u30 30),Z2035,Z2035⟩,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5098 u56 56) u91 91) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z6654,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2243,Z3503⟩,⟨⟨(R Z488 u78 78),(R Z5402 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1544,(R Z7021 u64 64),Z1544,Z1544⟩,Z2602,Z3762⟩,⟨⟨Z744,(R (R (R Z5713 u56 56) u103 103) u120 120),Z744,Z744⟩,⟨Z1805,(R (R (R Z7413 u16 16) u30 30) u80 80),Z1805,Z1805⟩,(R u53 Z2817 53),(R (R (R Z4239 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4877 u78 78) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z6309 u16 16) u30 30) u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2112 121),Z7641,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5214 u87 87) u91 91) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1325,(R Z6754 u30 30),Z1325,Z1325⟩,(R Z2320 u46 46),Z3574⟩,⟨⟨Z546,(R (R (R (R Z5460 u56 56) u91 91) u103 103) u120 120),Z546,Z546⟩,⟨(R u32 Z1563 32),Z7087,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2666,Z3835⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5743 u56 56) u103 103) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R (R Z7437 u16 16) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2927 57),Z4510⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4933 u56 56) u87 87) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1127,Z6358,Z1127,Z1127⟩,⟨Z2171,(R Z7781 u64 64),Z2171,Z2171⟩,Z3359⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z5288 u56 56) u87 87) u109 109) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,Z6895,Z1394,Z1394⟩,Z2410,Z3620⟩,⟨⟨Z603,(R (R (R Z5495 u56 56) u91 91) u120 120),Z603,Z603⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R (R (R Z7192 u16 16) u30 30) u80 80),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,(R u53 Z2731 53),Z3882⟩,⟨⟨Z911,(R (R (R Z5798 u56 56) u112 112) u120 120),Z911,Z911⟩,⟨Z1924,(R (R Z7455 u16 16) u80 80),Z1924,Z1924⟩,(R u57 Z3010 57),(R (R (R Z4660 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5017 u56 56) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1193 32),(R Z6540 u30 30),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2215,Z3425⟩,⟨⟨(R u65 Z422 65),Z5361,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1474,(R (R Z6943 u16 16) u80 80),Z1474,Z1474⟩,(R (R (R Z2451 u103 103) u109 109) u112 112),Z3721⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5570 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1736,(R (R Z7298 u16 16) u80 80),Z1736,Z1736⟩,(R u117 Z2751 117),Z4068⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5839 u56 56) u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,(R (R (R Z7475 u16 16) u46 46) u80 80),Z1970,Z1970⟩,(R u57 (R u53 Z3116 53) 57),(R Z4750 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4851 u78 78) u103 103) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),Z6198,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2056 u56 56),Z7575,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3232 u64 64)⟩,⟨⟨Z228,(R (R Z5153 u56 56) u120 120),Z228,Z228⟩,⟨Z1302,Z6678,Z1302,Z1302⟩,(R Z2267 u60 60),Z3531⟩,⟨⟨Z514,(R (R Z5413 u56 56) u120 120),Z514,Z514⟩,⟨(R Z1551 u78 78),(R Z7052 u64 64),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R Z2611 u122 122),Z3778⟩,⟨⟨Z748,(R Z5720 u103 103),Z748,Z748⟩,⟨(R Z1816 u103 103),(R (R (R Z7419 u16 16) u46 46) u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2821 53),(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4885 u56 56) u78 78) u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R Z6322 u16 16) u80 80),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z7656 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3322⟩,⟨⟨Z302,(R (R (R Z5231 u56 56) u87 87) u120 120),Z302,Z302⟩,⟨(R Z1336 u122 122),(R (R Z6784 u16 16) u80 80),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R (R (R Z2397 u78 78) u109 109) u112 112),Z3586⟩,⟨⟨(R u4 Z560 4),(R (R Z5473 u91 91) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,(R Z7124 u46 46),Z1568,Z1568⟩,(R u124 Z2694 124),Z3861⟩,⟨⟨Z859,(R (R Z5761 u109 109) u112 112),Z859,Z859⟩,⟨(R u68 Z1857 68),(R (R Z7441 u16 16) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2940 121),(R (R Z4574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4952 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z6394,Z1134,Z1134⟩,⟨Z2180,(R Z7822 u64 64),Z2180,Z2180⟩,Z3382⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5303 u56 56) u87 87) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1405 32),(R Z6907 u30 30),(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2414,Z3647⟩,⟨⟨Z619,(R (R Z5528 u56 56) u120 120),Z619,Z619⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R (R Z7198 u16 16) u46 46) u80 80),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,(R u117 Z2737 117),Z3886⟩,⟨⟨Z916,(R (R Z5812 u56 56) u120 120),Z916,Z916⟩,⟨Z1952,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1952,Z1952⟩,(R u57 Z3014 57),(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5025 u56 56) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R Z6566 u30 30) u64 64),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,Z2220,Z3446⟩,⟨⟨(R u65 Z430 65),(R (R Z5378 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z6961 u30 30),Z1484,Z1484⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3729⟩,⟨⟨Z718,(R (R Z5582 u56 56) u120 120),Z718,Z718⟩,⟨Z1749,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1749,Z1749⟩,(R u53 Z2759 53),Z4118⟩,⟨⟨(R u4 Z982 4),(R (R Z5853 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,(R (R (R Z7479 u16 16) u46 46) u80 80),Z1974,Z1974⟩,(R u121 (R u117 Z3142 117) 121),(R (R (R Z4795 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4859 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),Z6226,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z7586,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3237⟩,⟨⟨Z251,(R Z5177 u112 112),Z251,Z251⟩,⟨(R Z1313 u30 30),(R Z6706 u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u124 Z2278 124),Z3547⟩,⟨⟨Z523,(R (R Z5424 u91 91) u112 112),Z523,Z523⟩,⟨(R u32 Z1555 32),(R (R (R Z7072 u16 16) u30 30) u80 80),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2639,Z3789⟩,⟨⟨(R Z752 u80 80),(R (R (R (R Z5728 u56 56) u103 103) u109 109) u120 120),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u4 Z1827 4),(R (R Z7425 u16 16) u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2914 57),(R (R (R Z4354 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4893 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R (R (R Z6336 u16 16) u46 46) u80 80),Z1115,Z1115⟩,⟨(R Z2157 u46 46),(R Z7682 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3337⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R (R Z5260 u87 87) u103 103) u109 109),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R Z1340 u122 122),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2402,Z3594⟩,⟨⟨(R u68 Z580 68),(R Z5479 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1572,(R (R Z7136 u30 30) u64 64),Z1572,Z1572⟩,(R u124 Z2707 124),Z3874⟩,⟨⟨Z891,(R (R Z5779 u56 56) u120 120),Z891,Z891⟩,⟨(R u68 Z1863 68),(R (R (R Z7446 u16 16) u30 30) u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2944 121),Z4620⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4975 u56 56) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1143,Z6442,Z1143,Z1143⟩,⟨(R Z2187 u122 122),(R (R Z7839 u46 46) u64 64),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3390⟩,⟨⟨(R Z384 u80 80),(R (R Z5319 u91 91) u109 109),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u124 Z1436 124),(R (R Z6934 u16 16) u80 80),(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2418,Z3684⟩,⟨⟨(R Z646 u78 78),Z5550,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1694 65),(R Z7226 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2741 117),(R (R Z3984 u78 78) u87 87)⟩,⟨⟨Z940,(R (R Z5821 u109 109) u112 112),Z940,Z940⟩,⟨Z1959,(R (R Z7466 u16 16) u80 80),Z1959,Z1959⟩,(R u124 Z3097 124),Z4706⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5035 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6622,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2230,Z3460⟩,⟨⟨Z446,(R (R Z5386 u56 56) u120 120),Z446,Z446⟩,⟨Z1495,Z6979,Z1495,Z1495⟩,(R u121 (R u117 Z2544 117) 121),Z3737⟩,⟨⟨Z722,(R (R Z5668 u56 56) u120 120),Z722,Z722⟩,⟨Z1762,(R (R Z7361 u30 30) u64 64),Z1762,Z1762⟩,(R u53 Z2763 53),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u4 Z989 4),(R (R Z5865 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R (R (R Z7483 u16 16) u46 46) u80 80),Z1984,Z1984⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4804 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4816 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R Z6042 u16 16) u80 80),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2003,(R Z7502 u30 30),Z2003,Z2003⟩,Z3200⟩,⟨⟨(R u65 Z206 65),(R (R Z5052 u56 56) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),Z6642,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2240 u123 123),Z3495⟩,⟨⟨Z476,(R Z5395 u109 109),Z476,Z476⟩,⟨Z1531,Z7006,Z1531,Z1531⟩,Z2581,Z3758⟩,⟨⟨(R Z729 u16 16),(R (R Z5703 u56 56) u120 120),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1787,(R (R (R Z7407 u16 16) u46 46) u80 80),Z1787,Z1787⟩,(R u117 Z2788 117),(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4872 u56 56) u78 78) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R Z6298 u16 16) u80 80),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),(R Z7617 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3258 u123 123)⟩,⟨⟨(R Z275 u78 78),(R (R Z5189 u56 56) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1319,Z6734,Z1319,Z1319⟩,(R Z2316 u46 46),Z3568⟩,⟨⟨(R Z543 u91 91),(R (R Z5455 u91 91) u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1560 32),(R (R (R Z7078 u16 16) u46 46) u80 80),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R Z2661 u123 123),Z3823⟩,⟨⟨Z811,(R (R Z5736 u103 103) u112 112),Z811,Z811⟩,⟨(R u4 Z1836 4),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2921 57),(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4917 u56 56) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1124,Z1124⟩,⟨Z2166,(R Z7745 u30 30),Z2166,Z2166⟩,Z3353⟩,⟨⟨(R u4 Z340 4),(R (R Z5278 u87 87) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1363,(R Z6842 u30 30),Z1363,Z1363⟩,Z2407,Z3615⟩,⟨⟨(R Z595 u80 80),(R (R (R (R Z5490 u56 56) u91 91) u112 112) u120 120),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z7189 u16 16) u80 80),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,(R u53 Z2726 53),Z3879⟩,⟨⟨Z903,(R (R (R Z5792 u56 56) u109 109) u120 120),Z903,Z903⟩,⟨(R u53 Z1885 53),(R (R (R Z7451 u16 16) u30 30) u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2954 57),(R (R (R Z4657 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5005 u103 103) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1184 32),(R Z6496 u30 30),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2198,Z3418⟩,⟨⟨(R u65 Z415 65),Z5339,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),(R (R Z6940 u16 16) u80 80),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R (R Z2448 u103 103) u109 109) u112 112),Z3710⟩,⟨⟨Z657,(R (R (R Z5562 u56 56) u109 109) u120 120),Z657,Z657⟩,⟨Z1712,(R (R Z7295 u16 16) u80 80),Z1712,Z1712⟩,(R u117 Z2747 117),(R (R (R Z4035 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R (R Z5833 u56 56) u109 109) u120 120),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1966,(R (R Z7471 u16 16) u80 80),Z1966,Z1966⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z4743 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4825 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z6090,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2039,Z7533,Z2039,Z2039⟩,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z218 65),(R (R Z5111 u56 56) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),Z6662,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2249,Z3505⟩,⟨⟨(R Z491 u78 78),(R (R Z5404 u56 56) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7026 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R Z2607 u122 122),Z3763⟩,⟨⟨Z745,(R Z5716 u103 103),Z745,Z745⟩,⟨(R Z1813 u103 103),(R (R Z7414 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2818 53),(R (R (R Z4240 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4879 u56 56) u78 78) u109 109) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z6310 u16 16) u30 30) u80 80),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2117 121),(R Z7643 u30 30),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u124 Z3291 124)⟩,⟨⟨Z281,(R (R (R Z5215 u87 87) u91 91) u112 112),Z281,Z281⟩,⟨Z1326,(R (R Z6781 u16 16) u80 80),Z1326,Z1326⟩,Z2321,Z3575⟩,⟨⟨(R u4 Z548 4),(R (R Z5466 u91 91) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,(R Z7091 u46 46),Z1564,Z1564⟩,Z2670,Z3837⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5748 u56 56) u103 103) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R (R Z7438 u16 16) u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2928 57),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4936 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,Z6374,Z1128,Z1128⟩,⟨Z2173,(R Z7790 u64 64),Z2173,Z2173⟩,Z3373⟩,⟨⟨(R u4 Z353 4),(R (R Z5291 u87 87) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1395 32),(R Z6900 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2411,Z3633⟩,⟨⟨Z609,(R (R (R Z5499 u56 56) u91 91) u120 120),Z609,Z609⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z7193 u16 16) u80 80),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u53 Z2732 53),Z3883⟩,⟨⟨Z913,(R Z5800 u112 112),Z913,Z913⟩,⟨Z1931,(R (R Z7456 u16 16) u80 80),Z1931,Z1931⟩,(R u57 Z3011 57),(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5020,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1196 32),(R Z6552 u30 30),(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2216,Z3427⟩,⟨⟨(R u65 Z424 65),(R (R Z5366 u103 103) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R (R Z6944 u16 16) u80 80),Z1476,Z1476⟩,Z2459,Z3725⟩,⟨⟨Z705,(R Z5571 u112 112),Z705,Z705⟩,⟨Z1738,(R (R Z7301 u16 16) u80 80),Z1738,Z1738⟩,(R u117 Z2752 117),(R Z4092 u109 109)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5843 u56 56) u112 112) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R (R Z7476 u16 16) u80 80),Z1971,Z1971⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4764 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),Z6206,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z7576,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,(R Z3233 u64 64)⟩,⟨⟨Z248,(R (R Z5161 u56 56) u120 120),Z248,Z248⟩,⟨(R Z1310 u30 30),Z6682,(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R Z2268 u60 60),Z3534⟩,⟨⟨Z515,(R (R Z5414 u56 56) u120 120),Z515,Z515⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z7053 u16 16) u80 80),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2623,Z3780⟩,⟨⟨Z749,(R (R (R Z5721 u56 56) u103 103) u120 120),Z749,Z749⟩,⟨(R Z1817 u103 103),(R (R Z7421 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2822 53),(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4888 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R (R Z6326 u16 16) u80 80),Z1110,Z1110⟩,⟨(R Z2131 u109 109),Z7657,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3323⟩,⟨⟨Z303,(R Z5234 u87 87),Z303,Z303⟩,⟨(R Z1337 u122 122),(R (R Z6787 u16 16) u80 80),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3589⟩,⟨⟨(R u4 Z561 4),(R (R Z5474 u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1569,Z7125,Z1569,Z1569⟩,(R u124 Z2700 124),Z3866⟩,⟨⟨Z864,(R (R (R Z5764 u56 56) u109 109) u120 120),Z864,Z864⟩,⟨(R u68 Z1859 68),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2941 121),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4962 u56 56) u91 91) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R Z6398 u64 64),Z1135,Z1135⟩,⟨(R Z2183 u122 122),(R Z7826 u64 64),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3384⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5308 u56 56) u87 87) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1406 32),Z6910,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2415,Z3651⟩,⟨⟨Z620,(R (R Z5535 u103 103) u112 112),Z620,Z620⟩,⟨Z1659,(R (R Z7199 u16 16) u80 80),Z1659,Z1659⟩,(R u117 Z2738 117),(R Z3974 u78 78)⟩,⟨⟨Z917,(R (R Z5813 u56 56) u120 120),Z917,Z917⟩,⟨Z1954,(R (R Z7462 u16 16) u80 80),Z1954,Z1954⟩,(R u57 Z3015 57),(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5028,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z6568 u30 30) u64 64),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,Z2222,Z3451⟩,⟨⟨(R u65 Z431 65),Z5381,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z6968,Z1485,Z1485⟩,(R u57 (R u53 Z2512 53) 57),Z3732⟩,⟨⟨Z719,(R (R Z5583 u56 56) u120 120),Z719,Z719⟩,⟨Z1750,Z7329,Z1750,Z1750⟩,(R u53 Z2760 53),Z4120⟩,⟨⟨(R u4 Z984 4),Z5856,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,(R (R Z7480 u16 16) u80 80),Z1975,Z1975⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4799 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4864 u56 56) u78 78) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R (R Z6234 u16 16) u80 80),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7594 u30 30),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3245⟩,⟨⟨Z257,(R (R Z5179 u56 56) u120 120),Z257,Z257⟩,⟨(R Z1314 u30 30),(R Z6710 u64 64),(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R u124 Z2282 124),Z3550⟩,⟨⟨Z526,(R (R (R Z5427 u56 56) u91 91) u120 120),Z526,Z526⟩,⟨(R u32 Z1556 32),(R (R Z7073 u16 16) u80 80),(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2645,Z3799⟩,⟨⟨(R Z753 u80 80),(R (R Z5731 u103 103) u109 109),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u4 Z1828 4),(R (R Z7428 u16 16) u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2916 57),(R (R (R Z4356 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4894 u56 56) u78 78) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R (R Z6338 u16 16) u80 80),Z1116,Z1116⟩,⟨(R Z2159 u46 46),(R Z7688 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3339⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R (R Z5261 u87 87) u103 103) u112 112),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨Z1346,Z6794,Z1346,Z1346⟩,Z2403,Z3595⟩,⟨⟨(R u68 Z581 68),(R Z5480 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1595,(R Z7157 u64 64),Z1595,Z1595⟩,(R Z2715 u120 120),Z3875⟩,⟨⟨Z895,(R (R Z5784 u56 56) u120 120),Z895,Z895⟩,⟨(R u68 Z1864 68),(R (R (R Z7447 u16 16) u30 30) u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R Z4633 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4978,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R Z6446 u64 64),Z1146,Z1146⟩,⟨(R Z2188 u122 122),(R Z7841 u64 64),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3412⟩,⟨⟨Z387,(R (R (R Z5323 u56 56) u91 91) u120 120),Z387,Z387⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z6935 u16 16) u80 80),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2419,Z3691⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5552 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1698 65),(R Z7228 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2742 117),(R Z3994 u78 78)⟩,⟨⟨Z941,(R (R Z5822 u109 109) u112 112),Z941,Z941⟩,⟨Z1961,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1961,Z1961⟩,(R u124 Z3098 124),Z4708⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5038 u56 56) u112 112) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1235,(R Z6626 u64 64),Z1235,Z1235⟩,Z2233,Z3462⟩,⟨⟨Z452,Z5388,Z452,Z452⟩,⟨Z1496,(R Z6981 u64 64),Z1496,Z1496⟩,(R u121 (R u117 Z2550 117) 121),Z3738⟩,⟨⟨Z723,(R (R Z5676 u56 56) u120 120),Z723,Z723⟩,⟨Z1763,(R (R Z7398 u16 16) u80 80),Z1763,Z1763⟩,(R u117 Z2784 117),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R u4 Z990 4),Z5868,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1986,(R (R (R Z7484 u16 16) u46 46) u80 80),Z1986,Z1986⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4818 u78 78) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z6050,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,Z7504,Z2030,Z2030⟩,Z3204⟩,⟨⟨(R u65 Z207 65),(R (R Z5053 u56 56) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),Z6646,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2241 u123 123),Z3500⟩,⟨⟨Z482,(R Z5396 u109 109),Z482,Z482⟩,⟨Z1533,(R Z7008 u64 64),Z1533,Z1533⟩,Z2582,Z3759⟩,⟨⟨Z742,(R (R Z5704 u56 56) u120 120),Z742,Z742⟩,⟨Z1788,(R (R Z7408 u16 16) u80 80),Z1788,Z1788⟩,(R u117 Z2789 117),(R (R (R Z4237 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4875 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z6302 u16 16) u80 80),Z1076,Z1076⟩,⟨(R u57 Z2100 57),(R Z7626 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5204 u56 56) u87 87) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1320,(R Z6738 u30 30),Z1320,Z1320⟩,(R Z2318 u46 46),Z3569⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5456 u91 91) u103 103) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1561 32),(R (R Z7079 u16 16) u80 80),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R Z2663 u123 123),Z3830⟩,⟨⟨(R u1 Z814 1),(R (R Z5737 u103 103) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R (R (R Z7434 u16 16) u30 30) u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2922 57),(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4922 u87 87) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,Z6350,Z1125,Z1125⟩,⟨Z2167,(R Z7760 u30 30),Z2167,Z2167⟩,Z3355⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5281 u56 56) u87 87) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1364,(R Z6846 u30 30),Z1364,Z1364⟩,Z2408,Z3616⟩,⟨⟨Z599,(R (R Z5492 u91 91) u112 112),Z599,Z599⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z7190 u16 16) u80 80),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,(R u53 Z2728 53),Z3880⟩,⟨⟨Z905,(R Z5795 u109 109),Z905,Z905⟩,⟨(R u117 Z1903 117),(R (R (R (R Z7452 u16 16) u30 30) u64 64) u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2955 57),(R (R (R Z4658 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5008 u56 56) u103 103) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1187 32),Z6498,(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2207,Z3422⟩,⟨⟨(R u65 Z418 65),(R Z5355 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R (R Z6941 u16 16) u80 80),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R (R Z2449 u103 103) u109 109) u112 112),Z3713⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5565 u109 109),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1729,(R (R Z7296 u16 16) u80 80),Z1729,Z1729⟩,(R u117 Z2748 117),(R (R (R Z4036 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R (R Z5834 u56 56) u109 109) u120 120),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1968,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1968,Z1968⟩,(R u124 (R Z3103 u123 123) 124),(R (R Z4744 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R (R Z6110 u16 16) u80 80),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2052,Z7567,Z2052,Z2052⟩,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z219 65),(R (R Z5134 u56 56) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1282 u91 91),Z6666,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2255,Z3527⟩,⟨⟨(R Z492 u78 78),(R (R Z5408 u56 56) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7035 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R Z2608 u122 122),Z3775⟩,⟨⟨Z746,(R (R Z5717 u103 103) u109 109),Z746,Z746⟩,⟨(R Z1814 u103 103),(R (R Z7416 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2819 53),(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4882 u78 78) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R (R Z6314 u16 16) u80 80),Z1104,Z1104⟩,⟨(R u121 Z2119 121),(R Z7649 u30 30),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z291,(R (R (R (R Z5218 u56 56) u87 87) u91 91) u120 120),Z291,Z291⟩,⟨Z1328,(R (R Z6782 u16 16) u80 80),Z1328,Z1328⟩,Z2391,Z3577⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5469 u56 56) u91 91) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,(R Z7106 u64 64),Z1566,Z1566⟩,(R (R Z2691 u56 56) u60 60),Z3841⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5749 u56 56) u103 103) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R (R Z7439 u16 16) u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2929 57),(R (R (R Z4538 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4948 u56 56) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1130,Z6377,Z1130,Z1130⟩,⟨Z2175,(R Z7791 u46 46),Z2175,Z2175⟩,Z3375⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z5294 u56 56) u87 87) u112 112) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1399 32),(R (R Z6902 u16 16) u80 80),(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2412,Z3635⟩,⟨⟨Z615,(R (R (R Z5504 u56 56) u91 91) u120 120),Z615,Z615⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z7194 u16 16) u80 80),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,(R u53 Z2735 53),Z3884⟩,⟨⟨Z914,(R Z5801 u112 112),Z914,Z914⟩,⟨Z1937,(R (R (R Z7457 u16 16) u46 46) u80 80),Z1937,Z1937⟩,(R u57 Z3012 57),Z4690⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5021 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1205 u56 56),(R (R Z6554 u30 30) u46 46),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2217,Z3428⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5369 u56 56) u103 103) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1479,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1479,Z1479⟩,(R (R Z2475 u46 46) u64 64),Z3726⟩,⟨⟨Z716,(R (R Z5573 u56 56) u120 120),Z716,Z716⟩,⟨Z1743,(R (R (R Z7303 u16 16) u46 46) u80 80),Z1743,Z1743⟩,Z2753,(R (R Z4106 u56 56) u120 120)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5848 u56 56) u112 112) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R (R Z7477 u16 16) u80 80),Z1972,Z1972⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4769 u78 78) u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4855 u56 56) u78 78) u103 103) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1036 53),Z6214,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7577 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R Z3234 u64 64)⟩,⟨⟨Z249,(R (R (R Z5168 u56 56) u109 109) u120 120),Z249,Z249⟩,⟨(R Z1311 u30 30),(R Z6694 u46 46),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u124 Z2271 124),Z3538⟩,⟨⟨Z517,(R Z5421 u91 91),Z517,Z517⟩,⟨Z1553,(R (R Z7070 u16 16) u80 80),Z1553,Z1553⟩,Z2634,Z3784⟩,⟨⟨Z750,(R Z5724 u103 103),Z750,Z750⟩,⟨(R u4 Z1822 4),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2843 117),Z4305⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4889 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R (R Z6330 u16 16) u80 80),Z1113,Z1113⟩,⟨Z2136,(R Z7659 u64 64),Z2136,Z2136⟩,Z3327⟩,⟨⟨Z306,(R (R (R Z5254 u56 56) u87 87) u120 120),Z306,Z306⟩,⟨(R Z1338 u122 122),(R (R (R Z6789 u16 16) u46 46) u80 80),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2400 u78 78) u112 112),Z3591⟩,⟨⟨(R u4 Z566 4),(R Z5476 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1570,(R Z7128 u30 30),Z1570,Z1570⟩,(R u124 Z2701 124),Z3868⟩,⟨⟨Z882,(R (R (R Z5770 u56 56) u112 112) u120 120),Z882,Z882⟩,⟨(R u68 Z1860 68),(R (R (R Z7444 u16 16) u30 30) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2942 121),(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4965 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1136,(R Z6412 u30 30),Z1136,Z1136⟩,⟨(R Z2185 u122 122),(R Z7831 u64 64),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3385⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5309 u56 56) u87 87) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1418 u60 60),(R (R Z6917 u16 16) u80 80),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2416,Z3675⟩,⟨⟨Z637,(R (R (R Z5538 u56 56) u103 103) u120 120),Z637,Z637⟩,⟨(R u1 Z1663 1),(R (R Z7200 u16 16) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2739 117),(R Z3978 u78 78)⟩,⟨⟨Z935,(R (R Z5818 u109 109) u112 112),Z935,Z935⟩,⟨Z1955,(R (R (R Z7464 u16 16) u46 46) u80 80),Z1955,Z1955⟩,(R u124 Z3095 124),(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5029 u109 109) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z6606,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,Z2224,Z3456⟩,⟨⟨Z436,(R Z5382 u109 109),Z436,Z436⟩,⟨Z1487,(R Z6970 u64 64),Z1487,Z1487⟩,(R u57 (R u53 Z2518 53) 57),Z3733⟩,⟨⟨Z720,(R (R Z5656 u103 103) u112 112),Z720,Z720⟩,⟨Z1755,(R Z7349 u46 46),Z1755,Z1755⟩,(R u53 Z2761 53),(R Z4122 u87 87)⟩,⟨⟨(R u4 Z986 4),(R (R Z5859 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R (R Z7481 u16 16) u80 80),Z1976,Z1976⟩,(R (R Z3179 u46 46) u64 64),(R (R (R Z4802 u78 78) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4867 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),Z6250,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,Z7602,Z2083,Z2083⟩,Z3246⟩,⟨⟨Z258,(R (R Z5183 u56 56) u120 120),Z258,Z258⟩,⟨Z1315,(R (R Z6716 u16 16) u80 80),Z1315,Z1315⟩,(R u124 Z2284 124),Z3563⟩,⟨⟨Z532,(R Z5430 u91 91),Z532,Z532⟩,⟨(R u32 Z1557 32),(R (R Z7074 u16 16) u80 80),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2649,Z3801⟩,⟨⟨(R Z754 u80 80),(R (R Z5732 u103 103) u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u4 Z1831 4),(R (R Z7429 u16 16) u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2917 57),(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4897 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1117,(R (R Z6340 u16 16) u80 80),Z1117,Z1117⟩,⟨(R Z2161 u46 46),(R (R Z7737 u30 30) u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3341⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R (R (R Z5264 u56 56) u87 87) u103 103) u120 120),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1347,(R Z6808 u30 30),Z1347,Z1347⟩,Z2404,Z3596⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z7166 u64 64),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,(R u53 Z2721 53),Z3876⟩,⟨⟨Z897,(R (R Z5785 u56 56) u120 120),Z897,Z897⟩,⟨Z1871,(R (R (R Z7448 u16 16) u30 30) u80 80),Z1871,Z1871⟩,(R u57 Z2951 57),(R (R (R Z4634 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4998 u56 56) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,Z6450,Z1151,Z1151⟩,Z2189,Z3413⟩,⟨⟨(R u1 Z389 1),(R Z5325 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R (R (R Z6936 u16 16) u30 30) u80 80),Z1447,Z1447⟩,Z2420,Z3692⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5555 u56 56) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u65 Z1700 65),(R Z7238 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2743 117),(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5824 u56 56) u109 109) u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1963,(R (R Z7468 u16 16) u80 80),Z1963,Z1963⟩,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5041 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),Z6630,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2236 u123 123),Z3467⟩,⟨⟨Z459,Z5389,Z459,Z459⟩,⟨Z1497,Z6986,Z1497,Z1497⟩,(R u121 (R u117 Z2551 117) 121),Z3739⟩,⟨⟨Z724,(R (R (R Z5683 u56 56) u109 109) u120 120),Z724,Z724⟩,⟨Z1764,(R (R Z7399 u16 16) u80 80),Z1764,Z1764⟩,(R u117 Z2785 117),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u68 Z999 68),(R (R Z5871 u56 56) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1995,(R (R (R (R Z7485 u16 16) u46 46) u64 64) u80 80),Z1995,Z1995⟩,(R (R Z3183 u30 30) u46 46),(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4819 u78 78) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z6058,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2032,(R Z7511 u64 64),Z2032,Z2032⟩,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z208 65),(R (R Z5084 u56 56) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R Z6650 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2242,Z3501⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5399 u56 56) u112 112) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1535,(R Z7018 u46 46),Z1535,Z1535⟩,Z2585,Z3760⟩,⟨⟨Z743,(R (R Z5710 u103 103) u112 112),Z743,Z743⟩,⟨Z1799,(R (R Z7411 u16 16) u80 80),Z1799,Z1799⟩,Z2806,(R (R (R Z4238 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R (R Z6306 u16 16) u80 80),Z1088,Z1088⟩,⟨(R u57 Z2102 57),(R Z7633 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z279 u78 78),(R Z5207 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1322,Z6740,Z1322,Z1322⟩,(R Z2319 u46 46),Z3570⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5457 u91 91) u103 103) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1562 32),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R Z2665 u123 123),Z3833⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5739 u56 56) u103 103) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R (R Z7435 u16 16) u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2926 57),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4923 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1126,Z6354,Z1126,Z1126⟩,⟨Z2169,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2169,Z2169⟩,Z3357⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5285 u87 87) u109 109) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1367,(R (R Z6847 u30 30) u64 64),Z1367,Z1367⟩,Z2409,Z3619⟩,⟨⟨Z602,(R (R Z5493 u91 91) u112 112),Z602,Z602⟩,⟨(R u32 Z1611 32),(R (R Z7191 u16 16) u80 80),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2729 53),Z3881⟩,⟨⟨Z908,(R Z5797 u112 112),Z908,Z908⟩,⟨(R u117 Z1907 117),(R (R Z7454 u16 16) u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2956 57),(R (R (R Z4659 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5011 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1190 32),Z6522,(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2210,Z3424⟩,⟨⟨(R u65 Z421 65),(R (R Z5359 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1473,(R (R (R Z6942 u16 16) u46 46) u80 80),Z1473,Z1473⟩,(R (R Z2450 u109 109) u112 112),Z3719⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z5568 u56 56) u112 112) u120 120),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1734,(R (R (R Z7297 u16 16) u30 30) u80 80),Z1734,Z1734⟩,(R u117 Z2749 117),(R Z4046 u78 78)⟩,⟨⟨Z970,(R Z5837 u109 109),Z970,Z970⟩,⟨Z1969,(R (R Z7474 u16 16) u80 80),Z1969,Z1969⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4747 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4849 u78 78) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R (R Z6174 u16 16) u80 80),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2053 u56 56),(R Z7568 u30 30),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3211⟩,⟨⟨Z225,(R (R (R Z5144 u56 56) u103 103) u120 120),Z225,Z225⟩,⟨Z1288,Z6677,Z1288,Z1288⟩,(R Z2266 u60 60),Z3530⟩,⟨⟨Z512,Z5411,Z512,Z512⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z7038 u16 16) u80 80),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2609,Z3776⟩,⟨⟨Z747,(R (R Z5718 u103 103) u112 112),Z747,Z747⟩,⟨Z1815,(R (R Z7418 u16 16) u80 80),Z1815,Z1815⟩,(R u53 Z2820 53),(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4883 u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z6318 u16 16) u80 80),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3319⟩,⟨⟨Z301,(R (R Z5221 u87 87) u91 91),Z301,Z301⟩,⟨Z1331,(R (R (R Z6783 u16 16) u30 30) u80 80),Z1331,Z1331⟩,(R (R (R Z2396 u78 78) u109 109) u112 112),Z3585⟩,⟨⟨(R u4 Z555 4),(R Z5472 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1567,(R Z7114 u46 46),Z1567,Z1567⟩,(R (R Z2692 u56 56) u60 60),Z3854⟩,⟨⟨(R u65 Z854 65),(R (R Z5757 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R (R (R Z7440 u16 16) u46 46) u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2939 121),(R (R (R Z4540 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4951,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1132,(R Z6386 u46 46),Z1132,Z1132⟩,⟨Z2177,Z7801,Z2177,Z2177⟩,Z3376⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5299 u56 56) u87 87) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1400 32),Z6904,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2413,Z3641⟩,⟨⟨Z618,(R (R (R Z5505 u56 56) u91 91) u120 120),Z618,Z618⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z7197 u16 16) u80 80),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,(R u53 Z2736 53),Z3885⟩,⟨⟨Z915,(R (R Z5807 u56 56) u120 120),Z915,Z915⟩,⟨(R Z1945 u46 46),(R (R Z7458 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3013 57),Z4692⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5022 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z6560 u30 30),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2219,Z3430⟩,⟨⟨(R u65 Z428 65),(R Z5375 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,Z6953,Z1481,Z1481⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3727⟩,⟨⟨Z717,(R (R Z5577 u56 56) u120 120),Z717,Z717⟩,⟨Z1744,(R (R Z7304 u16 16) u80 80),Z1744,Z1744⟩,(R u53 Z2758 53),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5849 u56 56) u112 112) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1973,Z1973⟩,(R u121 (R u117 Z3136 117) 121),(R (R (R (R Z4780 u56 56) u78 78) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4858 u78 78) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),Z6222,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z7578 u30 30),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,(R Z3235 u64 64)⟩,⟨⟨Z250,(R (R (R Z5174 u56 56) u112 112) u120 120),Z250,Z250⟩,⟨Z1312,(R (R Z6698 u46 46) u64 64),Z1312,Z1312⟩,(R u124 Z2276 124),Z3540⟩,⟨⟨Z518,(R (R Z5423 u91 91) u109 109),Z518,Z518⟩,⟨(R u32 Z1554 32),(R (R Z7071 u16 16) u80 80),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2635,Z3786⟩,⟨⟨Z751,(R (R (R Z5725 u103 103) u109 109) u112 112),Z751,Z751⟩,⟨(R u4 Z1825 4),(R (R (R Z7424 u16 16) u30 30) u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R (R Z2857 u87 87) u103 103) u120 120),Z4307⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4890 u56 56) u78 78) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R (R Z6334 u16 16) u46 46) u80 80),Z1114,Z1114⟩,⟨Z2151,(R Z7666 u64 64),Z2151,Z2151⟩,Z3331⟩,⟨⟨(R Z329 u103 103),(R (R Z5259 u87 87) u103 103),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1339 u122 122),(R (R Z6790 u16 16) u80 80),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2401,Z3593⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5477 u56 56) u91 91) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1571,(R Z7134 u30 30),Z1571,Z1571⟩,(R u124 Z2706 124),Z3873⟩,⟨⟨Z885,(R Z5773 u112 112),Z885,Z885⟩,⟨(R u68 Z1862 68),(R (R (R Z7445 u16 16) u30 30) u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2943 121),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4972 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1137,Z6414,Z1137,Z1137⟩,⟨(R Z2186 u122 122),(R Z7837 u46 46),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3386⟩,⟨⟨(R u68 Z379 68),(R Z5318 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1435 124),(R (R Z6933 u16 16) u80 80),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2417,Z3682⟩,⟨⟨Z639,(R (R Z5547 u56 56) u120 120),Z639,Z639⟩,⟨(R u65 Z1689 65),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2740 117),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨Z938,(R (R (R (R Z5819 u56 56) u109 109) u112 112) u120 120),Z938,Z938⟩,⟨Z1957,(R (R Z7465 u16 16) u80 80),Z1957,Z1957⟩,(R u124 Z3096 124),(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5032 u56 56) u109 109) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z6614 u46 46),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,Z2226,Z3458⟩,⟨⟨Z440,(R Z5383 u112 112),Z440,Z440⟩,⟨Z1490,Z6976,Z1490,Z1490⟩,(R u121 (R u117 Z2538 117) 121),Z3735⟩,⟨⟨Z721,(R (R (R Z5659 u56 56) u103 103) u120 120),Z721,Z721⟩,⟨Z1761,Z7350,Z1761,Z1761⟩,(R u53 Z2762 53),Z4134⟩,⟨⟨(R u4 Z987 4),(R (R Z5864 u56 56) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1982,Z1982⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4803 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4868 u78 78) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z6284,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2086 57),(R Z7604 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3247⟩,⟨⟨Z264,Z5186,Z264,Z264⟩,⟨Z1316,(R Z6721 u30 30),Z1316,Z1316⟩,(R Z2290 u112 112),Z3564⟩,⟨⟨(R Z540 u91 91),(R Z5445 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1558 32),(R (R Z7075 u16 16) u80 80),(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2658,Z3803⟩,⟨⟨(R Z755 u80 80),(R (R Z5733 u103 103) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u4 Z1833 4),(R (R (R Z7430 u16 16) u46 46) u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2918 57),(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4899 u56 56) u78 78) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R (R Z6342 u16 16) u80 80),Z1119,Z1119⟩,⟨Z2163,(R Z7738 u30 30),Z2163,Z2163⟩,Z3351⟩,⟨⟨Z334,(R (R (R Z5273 u56 56) u87 87) u120 120),Z334,Z334⟩,⟨Z1349,Z6836,Z1349,Z1349⟩,Z2405,Z3613⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z5484 u56 56) u91 91) u109 109) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R Z7173 u16 16) u80 80),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,(R u53 Z2724 53),Z3877⟩,⟨⟨Z899,Z5788,Z899,Z899⟩,⟨(R u53 Z1874 53),(R (R (R (R Z7449 u16 16) u30 30) u46 46) u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2952 57),(R (R (R Z4635 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5003 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,Z6458,Z1155,Z1155⟩,Z2194,Z3415⟩,⟨⟨(R u1 Z392 1),(R Z5332 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R (R Z6937 u16 16) u80 80),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2421,Z3696⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5558,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),(R Z7249 u30 30),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2744 117),(R (R (R Z4033 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5828 u56 56) u109 109) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1964,(R (R Z7469 u16 16) u80 80),Z1964,Z1964⟩,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z5043 u56 56) u120 120),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1242 57),Z6634,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2238 u123 123),Z3489⟩,⟨⟨Z462,(R (R Z5390 u109 109) u112 112),Z462,Z462⟩,⟨Z1498,(R Z6996 u30 30),Z1498,Z1498⟩,Z2560,Z3741⟩,⟨⟨Z725,(R (R (R Z5689 u56 56) u112 112) u120 120),Z725,Z725⟩,⟨Z1765,(R (R (R Z7401 u16 16) u30 30) u80 80),Z1765,Z1765⟩,(R u117 Z2786 117),Z4186⟩,⟨⟨(R u68 Z1002 68),(R (R Z5970 u16 16) u80 80),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1998,(R (R Z7486 u16 16) u80 80),Z1998,Z1998⟩,Z3198,(R (R Z4812 u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23498 ok23498)
