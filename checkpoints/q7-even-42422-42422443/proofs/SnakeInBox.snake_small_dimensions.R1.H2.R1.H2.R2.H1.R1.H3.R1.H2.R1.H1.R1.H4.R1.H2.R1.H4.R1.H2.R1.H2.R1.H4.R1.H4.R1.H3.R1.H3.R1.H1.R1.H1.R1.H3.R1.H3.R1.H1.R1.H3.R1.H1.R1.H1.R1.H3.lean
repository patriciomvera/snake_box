import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32252 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543830572) (lf 90117) (lf 90117)) (node (lf 92370185240710) (lf 9371981904228622581790) (lf 92370185240710) (lf 92370185240710)) (node (lf 8486466154191170060422) (lf 124809335144496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 8191147093527231856678) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 113258623778862) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 837768493180338228) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107603027) (lf 6493929530858903093260) (lf 6107603027) (lf 6107603027)) (node (lf 141304224653501) (lf 140752253812792) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182981044251920580612) (lf 11543167020) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 117654187360342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 1153018271159943182) (lf 14564384981) (lf 14564384981)) (lf 3195163)) (node (node (lf 6375596059) (lf 139651802185806) (lf 6375596059) (lf 6375596059)) (node (lf 4228243487) (lf 1022435872601735188) (lf 4228243487) (lf 4228243487)) (node (lf 125909249589412) (lf 6936768487716607623190) (lf 125909249589412) (lf 125909249589412)) (lf 3227993))) (node (node (node (lf 1204363) (lf 14227767301) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 1135001672419295276) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1022424880169648188) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 7010591507102250238000) (lf 958563) (lf 958563))) (node (node (lf 1206988890464952324) (lf 1035926879402246196) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 7583703057) (lf 102262098051126) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530437) (lf 7010591487311040937996) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304358887615) (lf 1153030369009254462) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84023517546404981246148614) (lf 14227767342) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 139646433362010) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034767) (lf 999877189581914126) (lf 53332690034767) (lf 53332690034767)) (lf 3391789)) (node (node (lf 122606218076303) (lf 786522) (lf 122606218076303) (lf 122606218076303)) (node (lf 139650796044446) (lf 124804636934166) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454227497) (lf 8191237156723686408214) (lf 62129454227497) (lf 62129454227497)) (lf 3391845))) (node (node (node (lf 122887) (lf 16912449541) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 1144013269854748718) (lf 12550758563) (lf 12550758563)) (node (lf 1613965) (lf 140754334236734) (lf 1613965) (lf 1613965)) (node (lf 137454121795762) (lf 990896383437815856) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 927820697673220230) (lf 117656670568534) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 954865383100809274) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 140752253452300) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 1153043564893814872) (lf 3514795) (lf 3514795))) (node (node (lf 204821) (lf 125356405981236) (lf 204821) (lf 204821)) (node (lf 9224227824150619963546) (lf 1022398488668962828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232641437727) (lf 990888684977258516) (lf 52232641437727) (lf 52232641437727)) (lf 3359035)) (node (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1022408385884373028) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 6936804518712649908250) (lf 1958125) (lf 1958125)) (lf 3408241))) (node (node (node (lf 1253511) (lf 86870479028254) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 117655261069358) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 124809066119256) (lf 16040845519) (lf 16040845519)) (node (lf 17181638840) (lf 999895881279586352) (lf 17181638840) (lf 17181638840))) (node (node (lf 1204243) (lf 10603577374) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 9371909873022863589454) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976533143) (lf 8191029986742780477454) (lf 122609976533143) (lf 122609976533143)) (lf 3244303)) (node (node (lf 10404224882845061103626) (lf 113262180548666) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139100906021037) (lf 140754333827084) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 999920073488187412) (lf 811075) (lf 811075)) (lf 3211591)) (node (node (lf 125905692565667) (lf 927828392173748254) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 1022420480646676518) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194661) (lf 1153018272636338212) (lf 7584194661) (lf 7584194661)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 1105966) (lf 155659) (lf 155659)) (node (lf 126455045701766) (lf 954857684640055340) (lf 126455045701766) (lf 126455045701766)) (node (lf 4899528773) (lf 140754334122032) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 7010591501604692099110) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 117653515911175) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 927840486801653812) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916739) (lf 1153011673955860492) (lf 14295916739) (lf 14295916739)) (node (lf 1153060609606910140) (lf 855787290273235004) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 117110136283283) (lf 117659287601196) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655849) (lf 1144031961552781398) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 990895281644470286) (lf 14564368537) (lf 14564368537)) (lf 3211553)) (node (node (lf 4228112399) (lf 125358553464916) (lf 4228112399) (lf 4228112399)) (node (lf 34638576148511) (lf 140754333892628) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563847118798918) (lf 8191147084731138834454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835))) (node (node (node (lf 1597587) (lf 1089626) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 8486457131592242069548) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 1022435875286089788) (lf 6107521091) (lf 6107521091)) (node (lf 974931) (lf 1153022671488221232) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 8926265398) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879645328) (lf 117655261069366) (lf 11879645328) (lf 11879645328)) (node (lf 121510599237829) (lf 990895281510252556) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153061709118554302) (lf 999920076306759742) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 118208171548823) (lf 15301640238) (lf 118208171548823) (lf 118208171548823)) (node (lf 105016045559987) (lf 138546787516512) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701911) (lf 7010438369321756573716) (lf 69825498701911) (lf 69825498701911)) (lf 3408175)) (node (node (lf 122608365592727) (lf 16912449626) (lf 122608365592727) (lf 122608365592727)) (node (lf 516157) (lf 1022408385213284378) (lf 516157) (lf 516157)) (node (lf 893027) (lf 120956346236950) (lf 893027) (lf 893027)) (lf 3408231))) (node (node (node (lf 1171591) (lf 17046683653) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 138546787041326) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832672909) (lf 1022439174357893188) (lf 14832672909) (lf 14832672909)) (node (lf 7852564565) (lf 7305793455477668479024) (lf 7852564565) (lf 7852564565))) (node (node (lf 1140973581) (lf 1035953267547095140) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 102262098362426) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 6493920524759159963662) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 140752387375198) (lf 3211529) (lf 3211529))) (node (node (lf 729113) (lf 139650057355316) (lf 729113) (lf 729113)) (node (lf 4094124085) (lf 1022408384273760268) (lf 4094124085) (lf 4094124085)) (node (lf 122609976598687) (lf 7010591491709087449108) (lf 122609976598687) (lf 122609976598687)) (lf 3506491)) (node (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022420480512458788) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 8191210137324945391642) (lf 1941675) (lf 1941675)) (lf 3506545))) (node (node (node (lf 1253509) (lf 1134993976442454046) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 138546787385390) (lf 130304812916909) (lf 130304812916909)) (node (lf 113813078204559) (lf 17181728988) (lf 113813078204559) (lf 113813078204559)) (node (lf 1040507) (lf 990895284463042616) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 113260301500446) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 113257214640206) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917878962077846) (lf 6789095451536813932558) (lf 999917878962077846) (lf 999917878962077846)) (lf 3195157)) (node (node (lf 102815008776339) (lf 12483035194) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198964) (lf 1022424877082640398) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 140747421319188) (lf 1859779) (lf 1859779)) (lf 3342663)) (node (node (lf 125906229502117) (lf 9371909846634584522782) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1022435873809694758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 7010609514903689986084) (lf 7315693613) (lf 7315693613)) (lf 3506557)))) (node (node (node (node (lf 548899) (lf 12080701492) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 94565516558380) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1022424879901212728) (lf 7047028805) (lf 7047028805)) (node (lf 16040911055) (lf 990896382766727206) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 126450682675207) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1026919678603984948) (lf 1450033) (lf 1450033)) (node (lf 963886882651390098) (lf 6936768482219049484300) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 69826975096895) (lf 1153030368875036732) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7822230218758660702340) (lf 126455380754476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 1144031961552912470) (lf 12416622745) (lf 12416622745)) (node (lf 12765696389844703002650) (lf 8191210130727875624974) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227941)) (node (node (lf 34636696870935) (lf 139652204838996) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705567) (lf 1022418280549646358) (lf 69823216705567) (lf 69823216705567)) (node (lf 130857387704518) (lf 990893083158052886) (lf 130857387704518) (lf 130857387704518)) (lf 3539291))) (node (node (node (lf 172037) (lf 15301910628) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 1035922479812231212) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 103361073143868) (lf 1663115) (lf 1663115)) (node (lf 679987) (lf 7969840213335401267248) (lf 679987) (lf 679987))) (node (node (lf 81604190059559036492267526) (lf 138547391594550) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959857203) (lf 1035953265466703926) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573217476) (lf 1153029266142167052) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17249067261) (lf 999920076709412932) (lf 17249067261) (lf 17249067261))) (node (node (lf 963853893275631750) (lf 17046683694) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648923) (lf 1135032458745348196) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701855) (lf 1153006176934510612) (lf 69825498701855) (lf 69825498701855)) (lf 3424565)) (node (node (lf 999903581552459926) (lf 917600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499769) (lf 1022421579353014298) (lf 499769) (lf 499769)) (node (lf 1007727) (lf 140747555536918) (lf 1007727) (lf 1007727)) (lf 3211625))) (node (node (node (lf 139271) (lf 774706006252159006) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651620) (lf 102262098051118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920488879339946054) (lf 124809335324742) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523800663) (lf 891809490222497840) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1135032459349426276) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1135009369001164858) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 6493929531958414721038) (lf 122610110882003) (lf 122610110882003)) (lf 3326217)) (node (node (lf 14563877015) (lf 14362001462) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 1022420478901846028) (lf 68723570860085) (lf 68723570860085)) (node (lf 122609909481630) (lf 7010609506107596963860) (lf 122609909481630) (lf 122609909481630)) (lf 3522881)) (node (node (lf 1351717) (lf 1144001175226794014) (lf 1351717) (lf 1351717)) (node (lf 11953940565910847266820) (lf 1022435873675477028) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1958059) (lf 999883786651680794) (lf 1958059) (lf 1958059)) (lf 3424627))) (node (node (node (lf 1384593) (lf 94566925910060) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 126451354222638) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 17181925480) (lf 131405532684431) (lf 131405532684431)) (node (lf 2089211) (lf 8191210153817619808312) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 10603986974) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571348) (lf 1135020364117442638) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332287348809) (lf 1153006176531857422) (lf 53332287348809) (lf 53332287348809)) (lf 3326229)) (node (node (lf 102265185853586) (lf 138550948364346) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564735) (lf 140754333843470) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 990876590483390486) (lf 57731139018789) (lf 57731139018789)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 1144001175227154462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 140752723427366) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676909) (lf 8191210142822503530532) (lf 15906676909) (lf 15906676909)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 12483338298) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 9297969755648862617644) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 124806918635576) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510992432) (lf 8191327237512327004198) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624369291) (lf 139647037456430) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 1135006070466281524) (lf 7583703087) (lf 7583703087)) (node (lf 12544182333624451366932) (lf 8191147079233580695564) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902398014) (lf 140752253845564) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47832446984211) (lf 12080021550) (lf 47832446984211) (lf 47832446984211)) (node (lf 33539064487963) (lf 139646433230938) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353237) (lf 1153030365788028942) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 87421577519247) (lf 126458199326806) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216607263) (lf 1022425977131155478) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243941) (lf 1153024868766679062) (lf 62129454243941) (lf 62129454243941)) (lf 3408225))) (node (node (node (lf 1220741) (lf 15435874311) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 1144008871808729132) (lf 3959775243) (lf 3959775243)) (node (lf 1810635) (lf 1022424880303865918) (lf 1810635) (lf 1810635)) (node (lf 2056371) (lf 1153024870511509552) (lf 2056371) (lf 2056371))) (node (node (lf 113810124972175) (lf 102263641997370) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959840803) (lf 1144040757645852726) (lf 3959840803) (lf 3959840803)) (node (lf 990910679573102740) (lf 990910674673270796) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260675) (lf 1153043563685855302) (lf 3260675) (lf 3260675))) (node (node (lf 1677910037) (lf 116560312827956) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 1144052852273938544) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 6789194534027151147028) (lf 69825364451407) (lf 69825364451407)) (lf 3424567)) (node (node (lf 794655) (lf 15301738596) (lf 794655) (lf 794655)) (node (lf 1597507) (lf 124809334964250) (lf 1597507) (lf 1597507)) (node (lf 811051) (lf 7969786158045244817434) (lf 811051) (lf 811051)) (lf 3391851))) (node (node (node (lf 598041) (lf 86870478733342) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 113257214492718) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197967) (lf 140754334302278) (lf 13893197967) (lf 13893197967)) (node (lf 7986667575) (lf 1153040263674527792) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 138547525812336) (lf 1187983) (lf 1187983)) (node (lf 93091568007182266614972436) (lf 954876378217087054) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881943) (lf 7231799294908138962958) (lf 122610110881943) (lf 122610110881943)) (lf 3260685)) (node (node (lf 1269787) (lf 15435874358) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 1022435872064864268) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818520) (lf 1153025968144105492) (lf 193520556818520) (lf 193520556818520)) (lf 3227973)) (node (node (lf 88255274414891845003001860) (lf 86868935229470) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 140752723410980) (lf 15369576645) (lf 15369576645)) (node (lf 2056363) (lf 6936768495413189017636) (lf 2056363) (lf 2056363)) (lf 3449251))) (node (node (node (lf 1646761) (lf 1135001673023848492) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 954862082686631988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695889) (lf 6493920523659648335884) (lf 1695889) (lf 1695889)) (node (lf 14020088513050675347516) (lf 1153030368606601272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161240211) (lf 138549069316126) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 1026937270790029396) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438565912) (lf 6936768483318561112078) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3277079)) (node (node (lf 1302559) (lf 13825212494) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 846758100450377748) (lf 8523341883) (lf 8523341883)) (node (lf 107598382910851810972958756) (lf 6789140491931134230550) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3473751)) (node (node (lf 30239724199971) (lf 1134993975838244894) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 1130506872374657072) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 140752253648932) (lf 1957999) (lf 1957999)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 376837) (lf 155653) (lf 155653)) (node (lf 1035920284480454790) (lf 1134993975838375966) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 124806381764656) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735143) (lf 792724800862027814) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812062219) (lf 116557158711342) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 837768494254080052) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1153003977374351372) (lf 6107619411) (lf 6107619411)) (node (lf 141304224522429) (lf 1153043562746331192) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980840614172431630340) (lf 102266124582956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 117655261102166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 7010591488410552565774) (lf 14564384969) (lf 14564384969)) (lf 3244315)) (node (node (lf 2080563215) (lf 117661971955796) (lf 2080563215) (lf 2080563215)) (node (lf 8523341871) (lf 124809334915092) (lf 8523341871) (lf 8523341871)) (node (lf 1062975421309026468) (lf 7010555464011580047382) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277145))) (node (node (node (lf 1335435) (lf 14228168788) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 837764096207568940) (lf 11879653543) (lf 11879653543)) (node (lf 5302214723) (lf 891816086956720188) (lf 5302214723) (lf 5302214723)) (node (lf 958547) (lf 990893084902883376) (lf 958547) (lf 958547))) (node (node (lf 9731940491) (lf 98964972896308) (lf 9731940491) (lf 9731940491)) (node (lf 97318323159184) (lf 1144016568389681206) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307530389) (lf 990893082486964236) (lf 119311307530389) (lf 119311307530389)) (node (lf 141304358756543) (lf 990910678028714046) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 84023517546408279848181766) (lf 14362001454) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178124558541550600218) (lf 125351842578528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701915) (lf 1153043559927758862) (lf 69825498701915) (lf 69825498701915)) (lf 3440941)) (node (node (lf 122608365592731) (lf 15301640282) (lf 122608365592731) (lf 122608365592731)) (node (lf 139650796044446) (lf 140752723296278) (lf 139650796044446) (lf 139650796044446)) (node (lf 13282128667113555558440) (lf 1153030366324899862) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424613))) (node (node (node (lf 188423) (lf 16912523388) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 116553870131246) (lf 12550758539) (lf 12550758539)) (node (lf 1941725) (lf 1022425980218163268) (lf 1941725) (lf 1941725)) (node (lf 8389566565) (lf 8191210149419573297200) (lf 8389566565) (lf 8389566565))) (node (node (lf 927828394321764486) (lf 8926396506) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550824099) (lf 963872582355566650) (lf 12550824099) (lf 12550824099)) (node (lf 65426915254343) (lf 1153043559793541132) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 122060555485278) (lf 3547567) (lf 3547567))) (node (node (lf 3825410069) (lf 126455917625396) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 1022399588180606988) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418591) (lf 8191147083631627206676) (lf 69825364418591) (lf 69825364418591)) (lf 3391803)) (node (node (lf 11208532131) (lf 139653412798566) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1022413883442593828) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 7010609509406131847194) (lf 1941731) (lf 1941731)) (lf 3441009))) (node (node (node (lf 1384583) (lf 86870344859678) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 1135024762163740718) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972559) (lf 140752723837016) (lf 14966972559) (lf 14966972559)) (node (lf 1769656) (lf 1153043562209460272) (lf 1769656) (lf 1769656))) (node (node (lf 1543675923) (lf 98966650126366) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 113256140849230) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917878962176198) (lf 675618016410648590) (lf 999917878962176198) (lf 999917878962176198)) (lf 3260687)) (node (node (lf 10404368998033136959498) (lf 116560715481146) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 139100905971885) (lf 1022418280012775438) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 120956212019220) (lf 811043) (lf 811043)) (lf 3227975)) (node (node (lf 99517413531813) (lf 954849989938020382) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 1022421580158320678) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389533805) (lf 7010591500505180471332) (lf 8389533805) (lf 8389533805)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 12080021509) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 94564040163372) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 846777891659677752) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 8191183122324250886182) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 8926216238) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 954862084565925940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 990883186882166796) (lf 14295916691) (lf 14295916691)) (node (lf 1153060609606779068) (lf 1153025970828460092) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 117110136316053) (lf 11543461932) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 1026938370301657174) (lf 3825639465) (lf 3825639465)) (node (lf 977398781112287384) (lf 8191201123528620867598) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244321)) (node (node (lf 6375596047) (lf 126458065109076) (lf 6375596047) (lf 6375596047)) (node (lf 69823216705591) (lf 1022401787874983958) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 792716004769005590) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987))) (node (node (node (lf 1597603) (lf 1106010) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 954857686519414828) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 120958896332860) (lf 6107521035) (lf 6107521035)) (node (lf 974899) (lf 7010609521500759752752) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 125353251864630) (lf 1171471) (lf 1171471)) (node (lf 97318323159184) (lf 7516930102) (lf 97318323159184) (lf 97318323159184)) (node (lf 121510599237781) (lf 8191201122429109239820) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153061709118423230) (lf 140752253861950) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 118208171532435) (lf 15435874350) (lf 118208171532435) (lf 118208171532435)) (node (lf 105016045559979) (lf 139646433362016) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001951) (lf 7969669061156398088212) (lf 53332690001951) (lf 53332690001951)) (lf 3440943)) (node (node (lf 122608365592719) (lf 17046683738) (lf 122608365592719) (lf 122608365592719)) (node (lf 516153) (lf 1022413882771505178) (lf 516153) (lf 516153)) (node (lf 893003) (lf 140752253534230) (lf 893003) (lf 893003)) (lf 3424615))) (node (node (node (lf 1237127) (lf 17046741118) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 139646432886830) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970471896088716) (lf 124807723941956) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852564533) (lf 882802290967740464) (lf 7852564533) (lf 7852564533))) (node (node (lf 139279) (lf 1035953267681312868) (lf 139279) (lf 139279)) (node (lf 33538661834773) (lf 1135009369001033786) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 7010429358823966933006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913)) (node (node (lf 5973155865) (lf 12482723894) (lf 5973155865) (lf 5973155865)) (node (lf 4094124077) (lf 1022413881831981068) (lf 4094124077) (lf 4094124077)) (node (lf 140202699579551) (lf 990893083023835156) (lf 140202699579551) (lf 140202699579551)) (lf 3522875)) (node (node (lf 12013854883) (lf 774706000413687838) (lf 12013854883) (lf 12013854883)) (node (lf 11953868501719538221060) (lf 1022421580024102948) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958115) (lf 1153030366593335322) (lf 1958115) (lf 1958115)) (lf 3539313))) (node (node (node (lf 1384581) (lf 1134993976576671774) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 125351842578478) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439694991) (lf 17181925596) (lf 122609439694991) (lf 122609439694991)) (node (lf 1007707) (lf 8191201146618365050936) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 116558836432926) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1135020364117311566) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917328870719638) (lf 7010456380421731205134) (lf 999917328870719638) (lf 999917328870719638)) (lf 3227925)) (node (node (lf 102815008776331) (lf 125356808634426) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198956) (lf 1022435872199081998) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 6493947550754970746902) (lf 1859747) (lf 1859747)) (lf 3359055)) (node (node (lf 6641602578041397330052) (lf 86867861782558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 124809335062566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 990895283120865316) (lf 8389500973) (lf 8389500973)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1089590) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1135001672419229740) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1022425979412856888) (lf 7047159881) (lf 7047159881)) (node (lf 17114718415) (lf 8191210143922015158310) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 8926396462) (lf 11476787339) (lf 11476787339)) (node (lf 3288719405) (lf 9298185932829023305780) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 7231916387398939181068) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 8191327249606954909756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087049461892) (lf 11543642156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716906541208) (lf 125351037239386) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844702937114) (lf 1153025967741452302) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260709)) (node (node (lf 34636696870927) (lf 14362034262) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638307647519) (lf 846759199962005526) (lf 34638307647519) (lf 34638307647519)) (node (lf 130857387704486) (lf 8191183113528157863958) (lf 130857387704486) (lf 130857387704486)) (lf 3244383))) (node (node (node (lf 303109) (lf 15301640199) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 9298194935630231552044) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 124807187071036) (lf 13893198019) (lf 13893198019)) (node (lf 111830139851395718072385586) (lf 990895283926171696) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370651179753903570950) (lf 954865384510095418) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959873587) (lf 125351842578486) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217428) (lf 990900779068473356) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17249059068) (lf 140752253911108) (lf 17249059068) (lf 17249059068))) (node (node (lf 963857191877664902) (lf 12080037940) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916399583387) (lf 1144039658134306916) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938767) (lf 7010501419716539875348) (lf 52232909938767) (lf 52232909938767)) (lf 3473717)) (node (node (lf 999903581552459918) (lf 16912449632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499761) (lf 1022424877887946778) (lf 499761) (lf 499761)) (node (lf 909387) (lf 6789194537325686030362) (lf 909387) (lf 909387)) (lf 3260777))) (node (node (node (lf 204817) (lf 86870344450078) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 1144016568389681198) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879339945998) (lf 1022439174492110918) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523800631) (lf 1153030368069730352) (lf 8523800631) (lf 8523800631))) (node (node (lf 401425) (lf 1144039658604183652) (lf 401425) (lf 401425)) (node (lf 33538661720085) (lf 1144016568390123578) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 6789077437138304417806) (lf 119311441748167) (lf 119311441748167)) (lf 3178765)) (node (node (lf 12416393365) (lf 737334) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 1022421578413490188) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943757470) (lf 846758100785922068) (lf 139652943757470) (lf 139652943757470)) (lf 3547567)) (node (node (lf 55528894341157) (lf 8412526032412612132894) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802051) (lf 124809335046180) (lf 14295802051) (lf 14295802051)) (node (lf 1859787) (lf 1153043560733065242) (lf 1859787) (lf 1859787)) (lf 3473779))) (node (node (node (lf 1646737) (lf 837764097616855084) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 1135033558256893998) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491791) (lf 6493893502061884063756) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056379) (lf 855785091249979448) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 125354929586206) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 1144027563506401358) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287332425) (lf 7305658328797149446158) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 102265185853578) (lf 139650460008506) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228341815) (lf 1022407285298987028) (lf 4228341815) (lf 4228341815)) (node (lf 64328208785445) (lf 8191048005539336503318) (lf 64328208785445) (lf 64328208785445)) (lf 3490127)) (node (node (lf 8412526040113757855876) (lf 1026907583170740254) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 1022418282294476848) (lf 127008023060679) (lf 127008023060679)) (node (lf 2072813) (lf 1153030367264423972) (lf 2072813) (lf 2072813)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 12482723847) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 9371756731943835041836) (lf 3825606697) (lf 3825606697)) (node (lf 1646789) (lf 855787289937690684) (lf 1646789) (lf 1646789)) (node (lf 1657386792662171696) (lf 120957419978790) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7453250302387237781643) (lf 98965106638900) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 1144013269855240244) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308436063486623764) (lf 792710507210866700) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544365527102) (lf 1153043563014766652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47832447049751) (lf 442414) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576115739) (lf 1035953265466703962) (lf 34638576115739) (lf 34638576115739)) (node (lf 16913244372) (lf 8191327224318187470862) (lf 16913244372) (lf 16913244372)) (lf 3227943)) (node (node (lf 105014032031895) (lf 14362214486) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551866527) (lf 1022435872735952918) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273498665) (lf 990896381692985366) (lf 57731273498665) (lf 57731273498665)) (lf 3473761))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 1026919677798285358) (lf 11611234467) (lf 11611234467)) (node (lf 1663117) (lf 1022425979815510078) (lf 1663117) (lf 1663117)) (node (lf 1859795) (lf 7231979457584931782704) (lf 1859795) (lf 1859795))) (node (node (lf 113810124955787) (lf 1135009369605242938) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959840787) (lf 138546787516470) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1153040261258608652) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 140750776762438) (lf 3326211) (lf 3326211))) (node (node (lf 204823) (lf 117659824472116) (lf 204823) (lf 204823)) (node (lf 102816351084699) (lf 138001326563388) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909873183) (lf 6936768486617095995412) (lf 52232909873183) (lf 52232909873183)) (lf 3473719)) (node (node (lf 794649) (lf 138553766936676) (lf 794649) (lf 794649)) (node (lf 4765294659) (lf 1022439171539320858) (lf 4765294659) (lf 4765294659)) (node (lf 1007659) (lf 990888685379911706) (lf 1007659) (lf 1007659)) (lf 3457387))) (node (node (node (lf 598057) (lf 837756401035460638) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 116555749425198) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 124809335472216) (lf 14966972615) (lf 14966972615)) (node (lf 17248755897) (lf 999920075367235632) (lf 17248755897) (lf 17248755897))) (node (node (lf 11879456909) (lf 139646903238768) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 963883575995449422) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 7305586271203111387150) (lf 119311441649815) (lf 119311441649815)) (lf 3293453)) (node (node (lf 50031738740763) (lf 917558) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 124809334849548) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 1153029266679037972) (lf 1859683) (lf 1859683)) (lf 3260741)) (node (node (lf 95119098552483) (lf 1134993975837900830) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369674949) (lf 1022413883576811558) (lf 15369674949) (lf 15369674949)) (node (lf 1663147) (lf 7010555471708161441828) (lf 1663147) (lf 1663147)) (lf 3187075))) (node (node (node (lf 7379454317793767374980) (lf 98964972404782) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 963869282075590708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13826064528) (lf 6936642381429482881036) (lf 13826064528) (lf 13826064528)) (node (lf 1711436586065756220) (lf 8191327247407931654200) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7748434236364146507923) (lf 139648580960286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1035944470044786772) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 7010555459613533536270) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293463)) (node (node (lf 2080595991) (lf 125358150811726) (lf 2080595991) (lf 2080595991)) (node (lf 4228309039) (lf 1022420479438716948) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076771388835266596) (lf 6936714444521079078934) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490135)) (node (node (lf 56628540203047) (lf 1144001175227203614) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 1022421580829409328) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 6789194543922755797030) (lf 7584211047) (lf 7584211047)) (lf 10604290078))))) (node (node (node (node (node (lf 90119) (lf 1089582) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 1144001175227334686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489704943750) (lf 140749300326448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927759) (lf 1153018272770555942) (lf 7449927759) (lf 7449927759))) (node (node (lf 2885902347) (lf 117653515911173) (lf 2885902347) (lf 2885902347)) (node (lf 26941189316623) (lf 9297996781644673400884) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586627) (lf 6493947545257412608012) (lf 6107586627) (lf 6107586627)) (node (lf 139104127525053) (lf 7231979464182001549372) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10182981059645083369476) (lf 113261241024556) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 1144031961552732246) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 990893082621181966) (lf 14564384921) (lf 14564384921)) (lf 3277083)) (node (node (lf 4228112407) (lf 14227816532) (lf 4228112407) (lf 4228112407)) (node (lf 8523341855) (lf 124804502716436) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 7231916392896497319958) (lf 1892455) (lf 1892455)) (lf 3342681))) (node (node (node (lf 1597579) (lf 14227767303) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 9297996777246626889772) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 1022425979681292348) (lf 6107553867) (lf 6107553867)) (node (lf 958515) (lf 8191183127821809025072) (lf 958515) (lf 958515))) (node (node (lf 11610988683) (lf 102263507337270) (lf 11610988683) (lf 11610988683)) (node (lf 11879678120) (lf 113257214492726) (lf 11879678120) (lf 11879678120)) (node (lf 121510330785941) (lf 1153022669072302092) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773386943) (lf 8191327250706466537534) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87421443301523) (lf 737326) (lf 87421443301523) (lf 87421443301523)) (node (lf 94905178115550791936065562) (lf 1135032458745249888) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034719) (lf 140747018665998) (lf 53332690034719) (lf 53332690034719)) (lf 3457325)) (node (node (lf 105014031999119) (lf 15435874394) (lf 105014031999119) (lf 105014031999119)) (node (lf 17047216286) (lf 140754333909014) (lf 17047216286) (lf 17047216286)) (node (lf 13282160193960214593576) (lf 8191327228716233981974) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457381))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 126450682740782) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1810573) (lf 1022435875822960708) (lf 1810573) (lf 1810573)) (node (lf 8389566549) (lf 855780693203468336) (lf 8389566549) (lf 8389566549))) (node (node (lf 927828394254614662) (lf 8926396512) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550824083) (lf 102262098313274) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 140746884448268) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 140752388325470) (lf 3383707) (lf 3383707))) (node (node (lf 5972893717) (lf 12080513076) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 1022401787203895308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658228184424395685918) (lf 1153018271562596372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440955)) (node (node (lf 11476967587) (lf 16912449648) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1022418281489170468) (lf 14161633475) (lf 14161633475)) (node (lf 2056429) (lf 990895282449776666) (lf 2056429) (lf 2056429)) (lf 3457393))) (node (node (node (lf 1646727) (lf 1026907585519583262) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 6443188270) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714383) (lf 124809469722718) (lf 16040714383) (lf 16040714383)) (node (lf 17181638840) (lf 140749300367408) (lf 17181638840) (lf 17181638840))) (node (node (lf 1812111379) (lf 10603642910) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 113257214591054) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917878962176150) (lf 1153003977508569102) (lf 999917878962176150) (lf 999917878962176150)) (lf 3326223)) (node (node (lf 10404369013426501148690) (lf 117660227125306) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916332548268) (lf 846754801915494414) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876195) (lf 140752253517844) (lf 1876195) (lf 1876195)) (lf 3260743)) (node (node (lf 125905692598437) (lf 963857187716382750) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687948871) (lf 1022424878693253158) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194605) (lf 990893084097576996) (lf 7584194605) (lf 7584194605)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 12080685108) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 94564442816556) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1022420481854636088) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 828753597881057318) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 8926265390) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 98963563429940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 1153012773467504652) (lf 14430134467) (lf 14430134467)) (node (lf 1139548160517701820) (lf 1153029269363392572) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 810731505810817156) (lf 11543511084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 1035945569556414550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232909905947) (lf 1153024868229808142) (lf 52232909905947) (lf 52232909905947)) (lf 3277089)) (node (node (lf 6375858207) (lf 14227996756) (lf 6375858207) (lf 6375858207)) (node (lf 34638576082975) (lf 1022407285433204758) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 1153018271696814102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 1089632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099802173604) (lf 94565516918828) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695947) (lf 124809335242812) (lf 1695947) (lf 1695947)) (node (lf 811091) (lf 7231970450385677025328) (lf 811091) (lf 811091))) (node (node (lf 25840603766799) (lf 8926396470) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 7516979254) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1153024868095590412) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445881521099197104318) (lf 1153043563148984382) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 711652314142883974) (lf 917550) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105016045559963) (lf 1035953266137808996) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701903) (lf 8191029990041315360788) (lf 69825498701903) (lf 69825498701903)) (lf 3457327)) (node (node (lf 855771350710796430) (lf 15301640288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516145) (lf 846761398985261082) (lf 516145) (lf 516145)) (node (lf 892971) (lf 999881587628425238) (lf 892971) (lf 892971)) (lf 3457383))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 954865381221548078) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 140752723673156) (lf 1695823) (lf 1695823)) (node (lf 7852433461) (lf 1153029268558086192) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288473615) (lf 125353251962980) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 8486529196882861523002) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 8191020979543525720078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681)) (node (node (lf 10268893333) (lf 13825065014) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 1022418279878557708) (lf 8389107771) (lf 8389107771)) (node (lf 140202699514015) (lf 828743702276407316) (lf 140202699514015) (lf 140202699514015)) (lf 3350935)) (node (node (lf 12013887651) (lf 774706004842872862) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 1022424878559035428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056431) (lf 999920073890840602) (lf 2056431) (lf 2056431)) (lf 3359091))) (node (node (node (lf 1646725) (lf 94566925844524) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 1135032458745249838) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491847) (lf 124809468772446) (lf 131406606491847) (lf 131406606491847)) (node (lf 1007675) (lf 846777891995222072) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 1144027563506270286) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 990876589946519566) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 837756402512576650) (lf 126456320278586) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1135011022429913260) (lf 124809334865934) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 6789095455934860443670) (lf 1876069) (lf 1876069)) (lf 3408207)) (node (node (lf 8412490009117514285188) (lf 86868935524382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 1022439172344627238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16980484325) (lf 846766896878944292) (lf 16980484325) (lf 16980484325)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 1105974) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1144008871808188460) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 1022435875017654328) (lf 13490512069) (lf 13490512069)) (node (lf 139654017630414) (lf 1153025969352065062) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 13624270987) (lf 138547391594542) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 9371972909123995729972) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 7305703363693911605260) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902529118) (lf 1153040264479834172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954862087250813060) (lf 138550008840236) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1531963) (lf 7516979290) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 8191237152325639897102) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309861)) (node (node (lf 52228882882575) (lf 14362083414) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216672815) (lf 1022420479572934678) (lf 69823216672815) (lf 69823216672815)) (node (lf 127008761233574) (lf 990895282181341206) (lf 127008761233574) (lf 127008761233574)) (lf 3318163))) (node (node (node (lf 565253) (lf 15301927012) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 9371981911925203976236) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 140752723607612) (lf 13893197963) (lf 13893197963)) (node (lf 2056419) (lf 8191201142220318539824) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590043142) (lf 1026922978548154426) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3691405347) (lf 1144039658134208566) (lf 3691405347) (lf 3691405347)) (node (lf 972894631594852500) (lf 8191246158425383026700) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162371) (lf 140750642544708) (lf 3162371) (lf 3162371))) (node (node (lf 963857191810515078) (lf 102266661453876) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911276715) (lf 1135033558256975974) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 7231862348601457147924) (lf 69825364451415) (lf 69825364451415)) (lf 3359031)) (node (node (lf 999903581552427150) (lf 17046683744) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 466993) (lf 1022425977399590938) (lf 466993) (lf 466993)) (node (lf 909355) (lf 6936768489915630878746) (lf 909355) (lf 909355)) (lf 3309929))) (node (node (node (lf 335889) (lf 86870478667806) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 963883575726948398) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 124807858159686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986798679) (lf 990910677089189936) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731956877) (lf 1135033558861054054) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299797) (lf 9372080998813587701818) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748119) (lf 6936651389728249266190) (lf 119311441748119) (lf 119311441748119)) (lf 3195149)) (node (node (lf 14563877013) (lf 786486) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 1022424876948422668) (lf 4094074925) (lf 4094074925)) (node (lf 139652943691934) (lf 1153024868632461332) (lf 139652943691934) (lf 139652943691934)) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 1026907583170396190) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 1022439172210409508) (lf 15369543875) (lf 15369543875)) (node (lf 1859755) (lf 140747823972378) (lf 1859755) (lf 1859755)) (lf 3539315))) (node (node (node (lf 1384601) (lf 1026915281966759980) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 138546787516462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 1152999579327774732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072701) (lf 1153025970560024632) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 126454441230366) (lf 14161207443) (lf 14161207443)) (node (lf 846776247694688404) (lf 116555749474388) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691792317210438565960) (lf 990883187016384526) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211543)) (node (node (lf 102264984453258) (lf 116562057658446) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341807) (lf 1022408384810631188) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 693636812966674454) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424597)) (node (node (lf 1368103) (lf 1035914782559698974) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 846773493613166640) (lf 118211393151171) (lf 118211393151171)) (node (lf 16980484269) (lf 999920074561929252) (lf 16980484269) (lf 16980484269)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 954857684640120876) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 1022421581634715708) (lf 14564270277) (lf 14564270277)) (node (lf 1657386792527921200) (lf 140752253665318) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9887652990688889487364) (lf 1026919680013271092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703085) (lf 9372080995515052818484) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486509076) (lf 1153018271025725452) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 115457101795695841518534718) (lf 140750105673788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84022336846697872777953286) (lf 12482723886) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 126451354222682) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1153040261392826382) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 122606218076311) (lf 138552827412566) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819316894) (lf 124809334931478) (lf 12819316894) (lf 12819316894)) (node (lf 62129454243913) (lf 8191210135125922136086) (lf 62129454243913) (lf 62129454243913)) (lf 3490145))) (node (node (node (lf 1613957) (lf 1089648) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 98963563118638) (lf 12550774955) (lf 12550774955)) (node (lf 1810629) (lf 124807321288766) (lf 1810629) (lf 1810629)) (node (lf 1859763) (lf 7305766433879904206896) (lf 1859763) (lf 1859763))) (node (node (lf 711647915559436422) (lf 1026937272199315540) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550840499) (lf 139646433361974) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 999920072951316492) (lf 48934106587207) (lf 48934106587207)) (node (lf 3416479) (lf 999920078051590232) (lf 3416479) (lf 3416479))) (node (node (lf 3825410071) (lf 12080332852) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 15234719848) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451359) (lf 7010555462912068419604) (lf 69825364451359) (lf 69825364451359)) (lf 3522871)) (node (node (lf 794641) (lf 139653278580836) (lf 794641) (lf 794641)) (node (lf 13356277955) (lf 1130525562596212762) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 8191147086930162090010) (lf 614443) (lf 614443)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 927828393717252126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 117653784674350) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 999917871176597592) (lf 16040714439) (lf 16040714439)) (node (lf 2097368) (lf 120958091067440) (lf 2097368) (lf 2097368))) (node (node (lf 1187981) (lf 1144052852743716988) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 963883576398102606) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 7969669057857863204878) (lf 122609976631447) (lf 122609976631447)) (lf 3162383)) (node (node (lf 50031738707987) (lf 16912449590) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399665325) (lf 1022439170599796748) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 1153030366190682132) (lf 827491) (lf 827491)) (lf 3342661)) (node (node (lf 99517145063587) (lf 837756399626174494) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670170696942895236) (lf 1022418281623388198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023323630321834) (lf 990888686051000356) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3219847))) (node (node (node (lf 1138699) (lf 8925921326) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 98963563135028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690684) (lf 999920075904106552) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1220629) (lf 11543101484) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1135023662652325972) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 990888684574605326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326231)) (node (node (lf 2080595983) (lf 13825343566) (lf 2080595983) (lf 2080595983)) (node (lf 4228309023) (lf 1022424877485293588) (lf 4228309023) (lf 4228309023)) (node (lf 129757741859012) (lf 7305658333195195957270) (lf 129757741859012) (lf 129757741859012)) (lf 3178841)) (node (node (lf 88858040197222780681601030) (lf 8486529181489698734110) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 1022424879364341808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523751535) (lf 6936768496512700645414) (lf 8523751535) (lf 8523751535)) (lf 10604306462))))) (node (node (node (node (node (lf 548871) (lf 376839) (lf 548871) (lf 548871)) (node (lf 126455112851590) (lf 9372080983420424912926) (lf 126455112851590) (lf 126455112851590)) (node (lf 1646665) (lf 140752723509296) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 6936804525309719674918) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033385995) (lf 117656670355502) (lf 5033385995) (lf 5033385995)) (node (lf 34637904994319) (lf 9371783757939645825076) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 1153006176397639692) (lf 14430150867) (lf 14430150867)) (node (lf 1153060609606910172) (lf 8191210156016643063868) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10182981059645284720644) (lf 116559775957036) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 117655261151318) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 8191183109130111352846) (lf 14564368585) (lf 14564368585)) (lf 3178785)) (node (node (lf 6375596055) (lf 14227865684) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 140752723279892) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 990888685111476246) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 927836088755142700) (lf 11879653541) (lf 11879653541)) (node (lf 5302214667) (lf 972880880249536572) (lf 5302214667) (lf 5302214667)) (node (lf 974947) (lf 828759095439196208) (lf 974947) (lf 974947))) (node (node (lf 11611021453) (lf 117656670355510) (lf 11611021453) (lf 11611021453)) (node (lf 11879678096) (lf 116555749425206) (lf 11879678096) (lf 11879678096)) (node (lf 117112149942421) (lf 7010609501709550452748) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061709118554334) (lf 1153040264614051902) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 118207768879251) (lf 786478) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 1135033558256894048) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001999) (lf 6789077440436839301140) (lf 53332690001999) (lf 53332690001999)) (lf 3522861)) (node (node (lf 122606218043535) (lf 917594) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228358201) (lf 1022407285701640218) (lf 4228358201) (lf 4228358201)) (node (lf 909421) (lf 999920073622405142) (lf 909421) (lf 909421)) (lf 3359079))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 7516635182) (lf 1417261) (lf 1417261)) (node (lf 1941645) (lf 124809335308356) (lf 1941645) (lf 1941645)) (node (lf 8389566517) (lf 1153025970023153712) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 138547391594592) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 1135009369000984634) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641470535) (lf 5534689832924518449166) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178761) (lf 17181671528) (lf 3178761) (lf 3178761))) (node (node (lf 466969) (lf 138550545711156) (lf 466969) (lf 466969)) (node (lf 1548349) (lf 1022407284762116108) (lf 1548349) (lf 1548349)) (node (lf 140202699579599) (lf 6936804515414115024916) (lf 140202699579599) (lf 140202699579599)) (lf 3473723)) (node (node (lf 12013838499) (lf 17046683760) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 846766896543399972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941707) (lf 1153024869035114522) (lf 1941707) (lf 1941707)) (lf 3482023))) (node (node (node (lf 1187973) (lf 86870344990750) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 7516930094) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439695047) (lf 15235514472) (lf 122609439695047) (lf 122609439695047)) (node (lf 1024123) (lf 7010609525898806263864) (lf 1024123) (lf 1024123))) (node (node (lf 1812127763) (lf 102265185058846) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 1144027563506221134) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 6493947546356924235790) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178773)) (node (node (lf 10404369013426501148682) (lf 12482986042) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1135011022429913260) (lf 1022420479036063758) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 1153043560330412052) (lf 1892579) (lf 1892579)) (lf 3293511)) (node (node (lf 125906229469349) (lf 963857188119035934) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 1022425978204897318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 828752498369429540) (lf 8389501029) (lf 8389501029)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 12080021511) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 1026915279751725100) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1022421581366280248) (lf 5973286981) (lf 5973286981)) (node (lf 17114718439) (lf 1153024869840420902) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 125353251864622) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1135006070466150452) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 6789194529629104635916) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 990900782289698876) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 125355869110316) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416622761) (lf 1135024762163953750) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844703002698) (lf 990896381156114446) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195173)) (node (node (lf 17044242358287) (lf 138552693194836) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705583) (lf 1022408384944848918) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 6936804516513626652694) (lf 131407143297191) (lf 131407143297191)) (lf 3490139))) (node (node (node (lf 106501) (lf 1106016) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1026915280557473836) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 999902478013808700) (lf 1663171) (lf 1663171)) (node (lf 811059) (lf 7305757426680649449520) (lf 811059) (lf 811059))) (node (node (lf 43433863667727) (lf 9060614198) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691421747) (lf 138546787385398) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1153025967607234572) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555359906676926) (lf 1153030369411907652) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7895918115861830975622) (lf 16912449582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399648939) (lf 9371981942711529554020) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332689936415) (lf 1153003977911222292) (lf 53332689936415) (lf 53332689936415)) (lf 3522863)) (node (node (lf 999886538786652302) (lf 15435874400) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094107697) (lf 1022420479841370138) (lf 4094107697) (lf 4094107697)) (node (lf 909411) (lf 1153043560464629782) (lf 909411) (lf 909411)) (lf 3539303))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 1026922976333217838) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 1022435875957178438) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800679) (lf 990900781484392496) (lf 8523800679) (lf 8523800679))) (node (node (lf 139277) (lf 125351842578439) (lf 139277) (lf 139277)) (node (lf 33538930286613) (lf 1026922977138868282) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 5682272792713718054926) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293449)) (node (node (lf 12416393367) (lf 14227767350) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 846753702403866636) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943757518) (lf 1153022669609173012) (lf 139652943757518) (lf 139652943757518)) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 86868935163934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 1022425978070679588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958091) (lf 140752253567002) (lf 1958091) (lf 1958091)) (lf 3391859))) (node (node (node (lf 1253521) (lf 94567060062252) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 1144039658134208558) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439662223) (lf 17181728872) (lf 122609439662223) (lf 122609439662223)) (node (lf 2072827) (lf 1153024871048380472) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 10603937822) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571364) (lf 1035941171509903438) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332287348821) (lf 8191048001141289992206) (lf 53332287348821) (lf 53332287348821)) (lf 3293461)) (node (node (lf 86871821664394) (lf 12483166266) (lf 86871821664394) (lf 86871821664394)) (node (lf 138551150149804) (lf 140752723230734) (lf 138551150149804) (lf 138551150149804)) (node (lf 64328477483045) (lf 7010456384819777716246) (lf 64328477483045) (lf 64328477483045)) (lf 3440975)) (node (node (lf 8412526037914533249156) (lf 1134993975838195742) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 124805710676006) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 1153024869706203172) (lf 1941733) (lf 1941733)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 12482723845) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 6862999537914772619308) (lf 3825541157) (lf 3825541157)) (node (lf 1646791) (lf 124809335210040) (lf 1646791) (lf 1646791)) (node (lf 1657386792662171752) (lf 1153030367398641702) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476885643) (lf 139646903238702) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 9298194940028278063156) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308436063486623812) (lf 990888684440387596) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544902529086) (lf 120958896373820) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 138546787385434) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1153029266276384782) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162407)) (node (node (lf 52231030431767) (lf 125358687682646) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216672799) (lf 1022424877619511318) (lf 69823216672799) (lf 69823216672799)) (node (lf 1071983720075411622) (lf 8191201127926667378710) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375457))) (node (node (node (lf 1155205) (lf 15436128358) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 1135001672419770412) (lf 3959775267) (lf 3959775267)) (node (lf 1663173) (lf 140754334220348) (lf 1663173) (lf 1663173)) (node (lf 2056403) (lf 846773493948710960) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044522893318) (lf 102263507779642) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3691405331) (lf 126451354222646) (lf 3691405331) (lf 3691405331)) (node (lf 990909030104334484) (lf 1153030365653811212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 140752253927494) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 113261777895476) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 9372081023002843512934) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938719) (lf 1153011674492731412) (lf 52232909938719) (lf 52232909938719)) (lf 3408183)) (node (node (lf 253969) (lf 126459138850916) (lf 253969) (lf 253969)) (node (lf 1441185969646010416) (lf 1022435873004388378) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 811083) (lf 7010555466210603302938) (lf 811083) (lf 811083)) (lf 3359083))) (node (node (node (lf 598033) (lf 86870344515614) (lf 598033) (lf 598033)) (node (lf 103915728511147) (lf 113255738097710) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 140752723689542) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 8191327243009885143088) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456911) (lf 138547391594608) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 954876377143345230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 7010438366023221690382) (lf 122610110881991) (lf 122610110881991)) (lf 3244301)) (node (node (lf 14564139161) (lf 15301640246) (lf 14564139161) (lf 14564139161)) (node (lf 8389107765) (lf 1022425976460066828) (lf 8389107765) (lf 8389107765)) (node (lf 6510338137) (lf 8191210134026410508308) (lf 6510338137) (lf 6510338137)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 1035914782559354910) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295834821) (lf 124805576458276) (lf 14295834821) (lf 14295834821)) (node (lf 2056395) (lf 6789194542823244169252) (lf 2056395) (lf 2056395)) (lf 3252619))) (node (node (node (lf 1646745) (lf 94566926385196) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 139646433361966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695945) (lf 6051198665889813790732) (lf 1695945) (lf 1695945)) (node (lf 1711436586065756268) (lf 990900782021263416) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013756563) (lf 10604118046) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163456660) (lf 116555749523540) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103971162662587912732344344) (lf 8191102044336818536462) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227927)) (node (node (lf 837756402512576650) (lf 13825163342) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 1022418280415428628) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 1153006177068728342) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424599)) (node (node (lf 30239724216359) (lf 86868935573534) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486173379) (lf 1022420481317765168) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941677) (lf 120957285761060) (lf 1941677) (lf 1941677)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 13825531982) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 94565516623916) (lf 7046897705) (lf 7046897705)) (node (lf 1777865) (lf 882808887701962812) (lf 1777865) (lf 1777865)) (node (lf 974965) (lf 6936804530807277813808) (lf 974965) (lf 974965))) (node (node (lf 1206973497100812292) (lf 1026919680147488820) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583703081) (lf 102261024309302) (lf 7583703081) (lf 7583703081)) (node (lf 121510599237843) (lf 6936804511016068513804) (lf 121510599237843) (lf 121510599237843)) (node (lf 141304358887647) (lf 8191246185913173721150) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 84023517438318590189256710) (lf 13825065006) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 138546787516506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034775) (lf 140752253468686) (lf 53332690034775) (lf 53332690034775)) (lf 3375405)) (node (node (lf 105014032031887) (lf 139652339056726) (lf 105014032031887) (lf 105014032031887)) (node (lf 17047216314) (lf 1022439171270885398) (lf 17047216314) (lf 17047216314)) (node (lf 62129454227529) (lf 1153025968278323222) (lf 62129454227529) (lf 62129454227529)) (lf 3514795))) (node (node (node (lf 1105927) (lf 1106032) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 1135006070465789998) (lf 11611234443) (lf 11611234443)) (node (lf 1941701) (lf 140752723623998) (lf 1941701) (lf 1941701)) (node (lf 1728691) (lf 7969849220534656024624) (lf 1728691) (lf 1728691))) (node (node (lf 7600770206283894702214) (lf 116557158940756) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170915) (lf 927843785336537146) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 120955675148300) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 140752254074968) (lf 3482023) (lf 3482023))) (node (node (lf 5972893719) (lf 12080382004) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 1022395190134030348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 7305703368091958116372) (lf 69825364418639) (lf 69825364418639)) (lf 3309881)) (node (node (lf 1297089471254298640) (lf 15435956326) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 14161584323) (lf 124804905369626) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 1153018271965249562) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375473))) (node (node (node (lf 1187975) (lf 963857190736281630) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 117654187327534) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893165199) (lf 1022439175700070488) (lf 13893165199) (lf 13893165199)) (node (lf 2097336) (lf 140752253747248) (lf 2097336) (lf 2097336))) (node (node (lf 1450129) (lf 94568603549726) (lf 1450129) (lf 1450129)) (node (lf 101716973740181) (lf 963883577471844430) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 990874390923231246) (lf 118211661586583) (lf 118211661586583)) (lf 3211535)) (node (node (lf 50031738707979) (lf 17046683702) (lf 50031738707979) (lf 50031738707979)) (node (lf 139100906021045) (lf 124803965845516) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 8191327227616722354196) (lf 843875) (lf 843875)) (lf 3162439)) (node (node (lf 99517413499043) (lf 8486430102297896402974) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 846767996055027750) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 792723701350400036) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 1006739467) (lf 102263507337262) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 1135006070465806388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1153002877862707212) (lf 5839167571) (lf 5839167571)) (node (lf 14020088513050675347516) (lf 120958627938360) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10182836929063844724740) (lf 98967589650476) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 1144030862041284692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210304249880) (lf 8191147080333092323342) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162395)) (node (node (lf 4228112411) (lf 138552290541646) (lf 4228112411) (lf 4228112411)) (node (lf 8523341879) (lf 1022425976996937748) (lf 8523341879) (lf 8523341879)) (node (lf 129757741858980) (lf 6789194535126662774806) (lf 129757741858980) (lf 129757741858980)) (lf 3211609)) (node (node (lf 88859811084653856798556166) (lf 1035914783230836766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 1022435874480783408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 990888686185218086) (lf 7584211023) (lf 7584211023)) (lf 11543814188))))))
set_option maxRecDepth 524288 in
private def p32252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d02809c7eb0ea20eda3d2c1d30f491c8e0e987228f4b17a42ae864b06aa0abc183857705ae1e943e387328f4708cc1a58fbe8e47192c2ae85e9052608c41aa857704a21e8c3ec8722a0130a4c8045011855e0c1c17f500f9e921d1a781cf030c6540361068bee95c7017457180a0a0173bf43a7500984620a2a3c3c7870fde1e5c2ac47ab8f561f643b750078a02138a802c7c70f491b2e3eb86cb00b93f8e02e8fe303a9400e32185e70aba0bcc17881d1068e15dc33c90018f461f643f24fff829e01ea7fec4d709b606d27fdcfef09f93fb63be86f38fb61bca3e7c7e30f9e18ca576c1bf1fda1bda374c7dd0dd12b8e7f586c895c3038c08f4add95ba147c290852315c12b7656e8aed0a662c2256ec5350a722b7229fcae30a7e2c02573cb050a4e2b9a56dc5290a5a2b6a78ec6711e391b560a8812c82cf059c36a4ff9880211d27fbc2b1056629fa7fac3010fe61ce63ec87389fe7192c3e8c7d90fa218ca3c0c7d70f013fc638386dd8fb61b727f7c7811fdb1f5c3854feb8fba1b527f4c41f0cb93f9e36a87dd0de93f9602e81d71fc71c3c3644fe189fe1b3602e86cd0f051c463eb87109fbf036403d4ed19da20eda7eec15700f505ce280851a82e305cc01081709fb73b5c32285ab0ced3f66191874b0a2d3f5e10a81d49fab17ac1ac867c9fa70b141618f889ddb19ac159815b1dda14443a5c74b0ea61e427e8c6710c1e1aa27e7c66d07163e8a7dbc6591f6d3f36119823703a91a6e335852306f21a6a3bbc7d90eed3f2e3cf87729f93037c03d4f578ea61d2a3d6c7c70f5916fe2df8f570e8d3d4e336838b1ea53f1e149828c8fdb1fb43a086978cd21a5c315831e9f8b3bf43ef4fbf8cda0dcc7a94f098cda0ddc0ad8fbf064216f47844fc38906147c2874fc18cda056c29285129f7f0ddc76a4fbd8bca3daa7ddc7e30f311dae3ef87ef0ed51cb62af872c9f73193c30186949f6f046c1814fb58b32186237fc7db0dfd3ece366805c8e7f1e5439f4fb189061332362c6c50e3d3ebe2fe86948f771eec2df4fad8cce194434c46bd8d7a1f827aac66b0fda1fc436286bd0fbe1e247aa85ab0cf93eae31f84b29f531fbc3c34fa78cd21a6a7d2c6090d353e8e32986988f3b199c3f687f10d8a1af43ef87891f451b06360879c9f47144c28885ab0c4619da7d0c0f102693e7e27784cc9f2717ac7c9869489131224245802c854f19cc1cd86ae854b0a9c03882a49f3b182c3348653072a1a5a7cdc435086600b27ccc6690c9e180c34b458d8abe16327cbc5670c220fec2cb4f95885a3dc27c9c72f0cf93e46110857e8407159c2b582028f6f1b143db85be8f1f1b043c74f8f8a7219a47c686770fbe1b143c387ed1ddd3e3629c84250c1219a430f86230d2a3be42874f8b8fc61e227c4c431085e00b277ccef90f113e1e014816e9f0b19047c1c099078a03e40164f8186c217d413b4f7f853a18627becf610fe53dee2b4856b00593de60b4816b00593dde30c8f758fc21f8c3e04f739d9e1efa7b8c5f71e593dbe2fe8f6d8cd21a5a7b5c29d0c353da62b285ed0afd3d9e0e582088e5f3d2c3f646c38d861cba7a3c66904623d1a7b2c3af05fd3d8e3958f618fb21eaa7afc23505153d76118829505151ee63dc85be8e5b0f942c646bf8bf21a5c3f687f50d8a1afc3df872d051616b430d4f5b81b60aa27a3c38305261a747a3828a9eb316fc3c68f578f8e1eea7aac66b0a1e188c33d4f5385660c7a140c5ad0b7a186c14084529ea308d415983268d2b19a434a4f4f846a0a641454f4d8f0e3d2e3f787de9e931f1c3964f478e5a1f1c3fa46cd8f7a1b327a2c3bd07fd3d0e01d8221038607ba7a0c04d0446080279fc6e902cf1f74384416582ce00240b24f3d81de03b43204f3b857a0cf279cc63f09c53cde26886409e6b03e425084909e6700e40a9807a8b1f159c2c785dc9e63070c0f643c1809e0f0421683fc9e5f088c11082769e5b19cc11e85dc9e571844794c42d0bb93c9e026822500f53c96075810c9e4703ac0a9810c9e43105c22d847a9e3f099c1554f11806e3c4278ec67307413c6e2b38f198ce2190278bc26d01513c5617a83129e270b9c1894f1181d60bac0864f0f8bee09da0b6c32d02d902a601b80a88e1f1f74387400b84423c3a000c00b000207542f481d89e1f01340e182049e1b0034002800100ba0f9c363875f8fb61d7a33fc6c50fbe19fa785c6670e821d2436286c10fbe1e3c28885130c4616ac33f4f098c621452783c6690ca60e5c34e4f059e0a19fc3ef86c50e821f3418f85b90c653c162d485ad0c660c7c781c7d10fb21d12780c0e902253bfe037850a9dfb1fbc3a04efb8cd20acc32983271dc21a5a775ceeb0ab13be635e87f09def0fd4016457b8aba192c2f4857a9deb0af417a4ef389de15622bec5650af93bc637b87d70dc13bbe3348609084a1a54314850e8ea31b0c3a84eed82b60c9a775cecf0f2d3ba633e85ad063d3b9e0f48ee58aca0f6c2c14ee38c8e17ac1ad86789dbb0c843128edc9dc31fc43a1c7e30e853b7e158831e8af7074c2bd4edd864616b433c4edb8cd21e1c3c486c50d7a1f7c3f886770b4e1a5276cc15b046a144431883268f731f8c3dc4ed78cd612042874ed58cd6056c1914ed38526182c1c183b70d2e3b463a78ecf8fde1fb2766c6c10fed3b2e03780750555) (ReplayFast.packedGroup 6 0x421e32687d0a10319147778edb0a1e1fc484050858f321e5c35e8ecf0cee169c34a50839d9e143c840c5b30d2941fe01182c6a0fb17b4343865d095215f283dc78f0a2141de2c885950b823e4483b8200a0f31cbc33c5077838615fa83ac3bd07f941ce33c8fc5064141c60c18d1ea0df1974836c60f08321642835c487096141a60a98312a0cf3e2c287506587961d3402e50638fe23e2c80f5061883219721ecc5ef07b215f282fc5ed0af9417604880bca0b70d7c1ce505981e2415e0a7812ca0ab17441a0505384560c4a828c2130d95413e0a9810ca09b0244062504b9e7a0432758ceb11cc541260f482eea08f17ac33c4eef9f161af477750458be61a1a81ac091017d400e27686649ff317bc1ed857c9fb73d3433b4fd981b2030a7ebc5f30d113f562f985190d0d3f3628c83dc9f8706146724fa5884a143a7d1c0f102593e4e11a83269ebb184c353476f8ede1ddc2654f5181ae030a7a5c2310f693d1e1de84008d7f19a435f4ae3805e2b8a79ac66720053c7e3368fd8850318341404f138cce3e4a76cc38d1db13c163338f049dd3199c774424d8466093204ac04901293b0e2b28ec29df7006c7fc4eed87123bb2777c6671fb53b763338edc9da719a47694edf8c163d1a570c5391ddd1fbe1c58efa8fc719b476f47dd80862b823edc6691e951f660198fcc8faf19ac7e147d580663f5a3e9c6671fa91f360a783128f8f18047ae47c5870e3d423dec6691f451eee2688f348f6708a478947a781b63c7a191c66d064515d62ae857481ff00c407f45898abe16220ebc03303ad076601981d883ab00cc0ea43cd806a0f321e5c03507950f3e01a83ce813b00bc04e409f805e027a050c02f014104860218120823f010c08f41238086048a08ec0430239040e01881028163010405840b3808202ca05bc041016d02d602080b483ff01140ff41fd808a07f2083c031020d0f4601a83d0820b00c40824101806204021f4c04707d10fae02383ea87cf011c1f343ed808e0fb234cc6690d31162e2af858a8e431f8c39047a18fc61e82367c7ef0d9d1e7e3f787a68e6b1fbc39a46b98f7a1ae23adc7bd0eb51c4e3de87128db31ef436c47658f7a1eca371c7bd0dc51d8e3de87648eb31f5c3ac471b8fae1c6a37bc7d70ded1bae3eb86ea8ea71f5c3b1473d8ea61cf2393c7530e4d1dee3cf877a8f6b1f1c3dd47758f8e1f12398c7d90e611d763ec87748e9b1d343ae47858e9a1e123b4c74d0ed11e563ca87b48e3b1e5438e47158f2a1c5235bc7dd0d6d1d5e3ee87568e031f7438046b58fb61ad238bc7db0e2d18ce3ea86328da31f4c31946cf8f9a18ca02ec6d100b91b26367805c8d8f1b2402e46bb8d8e0172009c6bb00251ae635c80128d6f1adc00947898a7a0e440ad83210c6219a419185bd0c5616d434e87f10fc61e2428b4fa18cd23e9218fc66d063d0c9e3368326864319b419043258cda0c9233bc6670ced19f6333867c8d3b19a434e45138cd6144a28bc66b0a2d143e335850e8a2319ac28845158cd614522bbc55d0aed15e62ae85788dab012c36a4f67809a3d9a7c8c5651f213d160278f449f0308f47c04f3b80963e82798c6731e753c961108f309e4700e47914f1780723c92788c1531e213c060458f16840301341004205809a0812104c04d041110060278400880b013c20243ff809e0ffa1fec04f07f9100e02784028d5719c435546a98ce21aa2356c6710d591a9e33886a68d5f19c43574207809a081a0f6c03b03d90d1633983448d1719bc34541cf8ad6073a1e3c569078d044e01c8112821f00e4087410d80720432060c0490181031602480c48b2f159c2cb4ee380723c02097c04b025d04c60258130826b012c09a4133809604ca061c049018502f602480bc817f012405f411180720442096c04b0259045601c81148aff15942bf45818aca16022cac5670b29164e2b385928b23159c2c841eb807607aa0f9c03b03e507be01d81ee83e300ec0f843dd807a0f7219ec67306790cfe339833e868319cc1a043438ce60d0a76ac6671dc5160e2b285828d1b19bc34646898cde1a22343c66f0d0d32260249034958f199c563401f8076007a101c04d040509361a9815b1e163b52124c24d0492322235ac6b50025025605e8093012a1772821d04305320a74509504394ea0a4c51b5041880215a41e18640a07f190407d9038a07b175412182410c8240ee246848f005940e62ea85d301363dea81bcdfd1c3e0bec6c04ecd9cde0ed471c47738cd21824229869d1d9a1dca81ac0d908b2025405f4ac78cd619b456350338aca15fc32f822920592c5e2f481d304a127be58b85310a4627ba58bcb170a7a27e2761c56b0baa07bc13c4eb1876a3a0a6facec31bea15c475850318a0219827fcc025086a3fe2817c487096940b632e865f2057055c189401f80c6007c0f75029803600740b7502791f206e44d9467f8cce19fa812c55f0c0e195c8124fbb846a3a261c78e888fc33eec3f0502583f6162a744c60b0e83199c74446c58d8a1d02811cf630515408632185e70cf3199c33c47338e661c963e38724a03f109476b501d807200ec77a501b8cb23c1280cc2351f7d19ee333867a9dbf08d476f501784ae17727a5c4830a6a1442744c6790fdb3d2c3f64e859d0a3a223b8c7c70ee13a162b88e84a02b14d434a467f8cfe)) (q (ReplayFast.packedGroup 6 0x191c1a88678a3ab3dcc34a51d3923224a4853891d06a623f2526ca4d23a30d3433e51cf8be24342798c6731e6147363228676a39703d436a5141804e0084093914083fb0a240fe41d585a207528e4c14f238f04c407ac0f501e619028e2c08901aa02f2372c3e70ed21b928e1c49501c6040a8e0c2bf062546fe1618241068546f620483bb020246941e551bb8b0e07fa8dcc5f10afd46de067802f0282041c37686d91f660016002809e9e530f742f78f28a36705e405e5113819e00bc02180e31fd31b1c68bc6e90201318e17581108dfb1da437e4aa38c1e1aba52bc38306ea0dec55148919fd2295c0de81bb03723d7435385c10ba211ec8cc8e6305320a7c14e83b3076a224252bcd1718c60a647ae8a5698c7444c631844d1a2e422c201847b01be03648d8ce53089e3402889c07300f20aa42ab8cbb883e3962631ccbb0aae318c20f91b098c739646319112a3633d748d7c0dd08f5444e33882a5233209643099192997706f465d91b09a3b01d48894cbba36606e42ab8cbb22da46bc68e4cbb997646be06f841f235d46d630985dca367035c154822b0cbd46c664e81b90aae396420f916d1a0203648d7cf5d08f546b61a481608ccb0aa41158664a35708ac15451a984262b8a8d2c74d0de1295e8d2851f0a4e295a8d2ca5d0a4229527f2c0330b3a16647f2519b80f201c423d4d17a3360ed41d981bb03723d7414e82a1053e0a6414886a70ba217044488fe908f52246845806f01ba22448d2807f194a32b447e87b304f1224606e80d918ea028468f86d7087a1d6468b8d2508222b8c0038891234f16641e651a581ba010405886e10dbe3fac0508cc1087a32c401a86cb082233128cdcf5d0976422c8cc8e630aae396420f847b00e2031c06c80dd1a0232740dc81bb00fe027c36b86d30dee1b7405980b1089e394c1ff84db00563634102919b0245468e25591a19e7a043a7bbc5e31eed467e20686caa33b01fc8b580b2a3370a648cc8e05008a07dc2ab8e59083e11ec06380d901ba340464e81bb00fe00bc04f8e5f0dae10f43658e4d082239928ccc0df08f601e415451978bc6191c1ab8678a32b17d434651938876111c2ee5191842e00cc021813d1f65463e0a280e3098a04828c6c4a10c81461e09c80e3032a04048c380b2a317117c060518981ee022c1988174a30f1bac370518581ee19028c1c0e3020146060e381eea2ff0b9408646db8442080202dc05900ae016c0ea87150dde1b6c8bec0ff001202728bdc4db026145e62f7857ea2ef12ec285517581d6043a8b9c0e5020145ae8b5809ca2e3116c27083fca2df1c54377516d80fe02cc04f916b9fd61b7a8b4c5f10bba09742bf516781fe449c08f51659fd6027a8b1c0f302614586255810ea2bf039c0b1811f0dee1c0a8aec08901aa02fa34bcecf1dfa1a5a313c6270c5e456e7b691599dc20c7a77bd03b2282138c0958ef6a2af089c0f74f779eee19da892cf9b2249455611481ec8f3b148c3ce4a85830604ec8a480e70dc21bdc08f4a19950a0d2c50c515386aa0d2451251518a5214d4589514f8b4e3db28a6cf030fc518ae315831ea297039c08e5149810602ca69ac031006a00cc69a5147989e2fa42c38c60a28b1c5436445a58d921e542d251438cae3c12126c5250499450681d84e49e8f10547a3513f8382075289ec26303d944ee1a4835512050a8e06b82a2942f0d641a68357142d44e615e9137874a0cfa89ac5eb0cf944ce33982bd068644c62ea8640a25f055408a512d847a0d02895c47f093544a607f91278dd21bd2892c6110bb9448e045816ea24302440b7511f8c161a72887c37d221d447610c8fb2a23719148235119813a445e36c86eca22b0ac41a48320a22701bc154510d9f664432888cfed09f5443e08d8659220d44363c184faa21717d41b08688a21303c40975107860e0abc18050c3870208c48614edd82b60ddc1a68edca20b0e74354510383722ca2880c5f50d1143fe276865ca1ef1e443c78f570fee43da87cc64d21f22a2a87ec61107f6164287dc1d30c9615da87cc649152143de1c88fa70d3216d43158326a1eb0d443f150f38c163e9a878c60b01560a32877c6450cf543b62d68678a1d7056c19250e983a60b5a517c5e70bd628ba873c4810a2143960f482f49e630af481e8f30a1c70cc432050e1837226c286fc6770e5e1a6286ec27d0892160a86dd03d068543662f7857ca1af16dc28750d5811200b285ec2b321792c3632b86591619434e0a6812ca1a307a42bf50cf83f60a2a7becf7d204943362af86570fa11e763ce86989e9718347a550cb84860d02864c3890566056c19385bd1f81431e0f48582a18b191c33d50c3815e183414650c18d9e1f7a85fc62d0f6938560fd8e149f3f11fc7cf50bd855e2a0a85dc5db04f542e61598320a16f3c2c19050b582a204ca859c225040d42c62e086a893b327640dc8aac9f0b1a847c28f2ca15f0a4c1db50ad890e12ca855c2bd05e1369619681709a3736940c18d1aa15309bc2ee50a783d242962f88582a14716ac33b50a186be1a3284fc34b04660c8a84ec23d0679426e15e8640a1331e3c3fb8698a12f1fc435e8676a12b179c3218676a12708f479850918482423e1218488a11b0234054508189024202845c60f0d4d42262f583590cf13b6e76d850f0b5616cc33b872f0d29) (ReplayFast.packedGroup 6 0x31c0f7865d245e495c69a81bb17b231bc62685650ace10442b88219137226dc419805d1fca1d3400883cca4af15942b484a907b9494e2fa8363153e491c34185650ad6197491781bd0376494c03c840720c210740f78d3518de315c6268bd9008e0eec10c85710d8e49563ab83cca4a7197c32e902d0baa018c0358445247949462b3856909ae1002927c743063d2046406881100f54936402880900f548c601c9230a4932f5c5c282d11831491e2fa8687153e0d8c9238c670aca15a491992490cb6316c922924b17061254623841b07b9492e0a98114a48b15942b39245131949263319241182e44bc1308b8305a22f4a923c1bb037a06e42b38569048e491c32d85070a0214249208c1718ce10041338261043e48cc6288b5b17a60c1c1688047081a00bc5c18fb3021a1be407080e9023a2e72923c493037606f431d85670ad212c42598c5b083611045ad80a10dae1e0463386630826413c27d80e909762e7420084c518a10f4602e874d07a149164c58599131148ce2b28567128a250c2cc8940987f1fc43a18320953f48cc54f8683187d490e5e285711821490660b83b5180148d64d78599136130fe6339235187e26c291ac565135930fe2b38599135d2a7e54f9235187d48f60ab807b045648f291fc1fb12a930fe1bc8c3ea47b08a413c523b86c20e7a91cc22903dd48de0a08213222514fe3478add0a7d2a7e1b09235187e0dfc54f523586c21a3c1cf523386c225a41b183470b96156c2b28567135e26b449f89b50c961ac435486a706e214744d09233222a1d243c7851109023f544c3523386e20ac4336815b11e2152c4aa8927132a195c3f184831e0548c6075808b1ef548be255912ea45b1e447ab8320a457037c23d4b6f80862dbc67246cd8d9a13da5b8c4fb0ec61e0a5b7cb7116de011c68c865d0cbe136c8e4522983960b1a913cf43242a48962f8857ca2f705448bd522381d20432910c3bd07b9487e3ad8782a43b137c320521b8e121ba407f5219844a081290bc0e9029a04c290ac1c303d5484e7a18592a4230b0c120833ca41f17dc13e520d8906145a905c6531ed948263718704a3d7121c3204a0f941e24b2864c483240d283e49291eb2192283c4988613123e148449351eba19214745078931054e23842928926a19347ac23e8a0f1262400c864891f0bfe482449786b1221623f42f2829d0c361f047c58fa4a413178c903c677240b3d347d250c9924e283c49890c92407184c2a682a69eff1dd47bf47878f0e3e928fec6bd232d47e68448f751efd47ae8fc892f0bc647ac491892523fa480c2db8927090619ac801851f0cee1f7c7d4851102b244cc48c891b055e19643675203a3f224bc2f1892523d6248c2419003124e147c33b8f4d0a1d47f61a38a0f126247e449785e3124a47ac49184830cd6400c33986790fca1f7c7d489270a3e143c28885b702b247f43e882ad0c8217549018344a3f324948f58923090619ac5078931200619cc90291fd221623f4152829d180e301432082ad057a1f3c48c87c106aa38e419491f90bf21aa2902ca0f0d6224c28f5ca0f126247ac2a59200a3d7283c498892523d6480e1cd920191c206e449351eba0061abc35591eb0c261ac448f8927125e109429085e30cee1f9c3f487710d8211442ac83df09da138a8ffc027040147f632c891aa3f7053c09951eb8bf21aba8eec06f025947661fd84e2a02b194480a4a0f924e47742fe91d90d2a1fd43ba87f11f161af4507892f23f21fcc3349003100a202433985f323ea248449284810a1e14442db81590fa20ab48f584ef21b6248a8fcc36123ef3ef447e51f58a321a32795c5671e5547ce7ab87f91ed947c61bf8f6ca3df16642fd8f7ea3db422447e51eb8fee1b04493855923b2249a8f4cf6d0b6a0c7a8f2c29d04a13dfe2f28f7e863b16e418e87cea007400c49351e38ee21142801d003125e191432191e3124143467d2878f0fd219f2801c5f3200543260dc88e0a007434449886b1200641f6448892ca007434449886b10d0e1a2448d9003123e188c28e8925084a143c3c88f5720fa24641af836323ca247283ed0d112621ac4326864b124241f44945003a1a224c435886131eba15342a386a90a3a23844918371124a046c80187450f1614648648921123a19341af8918a007189430f86230e721ddc18084cd060a400a805d00b076d47963d188fca3b708cc18f50d1a1a21fc430f892d0bfa476a868d0d123ca2482868d0d11249479e11988fca1a33e2c31185230a1e16ac2d98645125e17cc32689190c9224a430f8695125a1fd43ba90d11ed623f28f2c6bd0e8647a449785190be61a341a3862523ce24741bc831f046623f41b191e4a3d3283c49651e78a3217cc346835f23cb246432591e39ff224a28efc37f1235476e34a91d98a462492847c63f237e423c1a14ee78bee3b9a8e9d1df0fe9431e15e8ef505de054c0874a4d8f421f0251dcecf1ed9283e51d85e3239a283c5264a4f84fe09ec0ef823f0059283e51d85e30cfa19dc3218647218e283c1ed91d2941f293c1a98a0ea18f246486383db1251431e2fb90c7125128ee2f191d923b619dc32186471ff228ea8f0c5990ae9477e3ba8618a3b7178c8ed867ca3bb194c48d51db868e0af41ac891b11fa194c1bf823d068605643ce8924a3b3178c8e68920a3af))) (q (q (ReplayFast.packedGroup 6 0x1064070902b089a0ff425d92c722ca1bd2815c0b3230e1b8424986f700e612ec3ee40c5a62a38dc69d8031260a0384023840d083e03146c080f102a236d496d80c701b2467c7f48cf90dc2124c97b9149089e4afc71a40c59a76107c98a80e1003a005c0138bf717f2031481580c7019e4c3c065807b1922047467c81570dea387c37480ff05920b446ec844703d60974956926ea057031469d8e37081a011c98a8031260a40aa062c1790042061c97b8e3519f2118c062502b8d761bcc070811d008e4c1471b840d262a34ec0188fb30dda038407f82c9060e40ac70f531982f606fa98bc49322ed4c5669d813925f14c0e2548e3289ff36d407bc0f901ee4c5213fd30309fd09d613a85c904fd4be697c8d80a62b2fdc5fc8640a62736d48c2c0f923094c4622f847aa61f045c00e8017004e031c03d8157040240da986c4451c654c2e37e83ea9de33bc408e530997ee2fe40778640a60f1bc43c284faa60b009c98252ab87d64aac1e75305841638dc10982011bf94bee97d8e30a437486c0df53038aae38d4980c41725ff116c1fe52fd83d648940f752fb8cb638e297ccbf717f203d297bc18302fa36040788db4a5eb08246fe52f3883a142a978c081013d4bbe2a392a8a5db04ec0bd8aed023d49fe39f86faa4db04e4936927ea5d701fc06480b2a5d303d40975247819e032c648924719f14b9e20c83fca5cb03c409852e3889a117c71783bb09920f9a970c0e9034a04ba96fc0e902611ab630986aca2c303ac8b0519f808e467a96ec2bd1e6d4b6e00b801d00f54b660e382c6802b005400d807aa5af0b7432052c1833a4b028becfeb22f94b56037807105b60c4a969c0f5252d4b463e787a90b194b3e20f845b09ae0ff2966c04707764192965c2dd03dd4b2608882df0c814b1e0c39262a58b18442c95173828245ca961c0f902e9023e1748f22811b023404785dca583136495852bf883e054426c850aa57b062c05952bb851202c290ac22124294ae60c791489fd300c47f452b792d625041a889ba87d30eec2c383e8a56b067c82e52b384d20a92958c15122114abe06a80a8a55b116423285dca5571d5c3b052a98c261aba953c34906ea1f8a952c37904661a5a951c5471eb94a86329837f060e3b447b6447186c64652234c46908e2177294fc19d22114a76262811ea537039416880fe9fdf06fc7f784f6a52f054426c812ea52700cc09f8043082644728b0c15522c13bfe23783fc80e701cc77f5291841a07040ec528d890e140425a526da24e040279fc1bf1e7e0402935c41508de41d2922c2050046030291ec08301613d6e47d88e7071e2382653cf5b07620eac6534f5b993e0ea46504839981e0eac60e4833a51a038400e85f510661a2435885d524ea1a3431d85670ad6091c28c8f5b24d603c4949865b170249b41149239040a0b241888445087a48f413d84e701be01ec20384770a9e4a6c9489245252e20e45ba858716fd4a6e2a785650ace26d491a853f18d94a562628ba0a4db1754222827ca4d7038400e863b0baa18f407d92950baa49d412392930cb6053c1158b81088a10f406f827d251201ec93682c9080e49ac94b8b751682011410980cf15c54a5e5c080ff0dda1b6494b9299819e028294bcb55250e2d62949c63d05e211149444f5b8bea20cc3468519251a007434485d524ea18f47ad865b245e055417781e3088a107c7e4827a981f0ec41d48c0e9eb717543318f5b24954a3e1319278a51b17d4419868d0a324a3c94685f510661a34344928f252e18f4178865b25254a5e2ea92750aca4a2400f80a51ef54a4e2ea928f0cc608a4222929304f549ae5df926b17094a56222827aa527037c15448398ace26640de84ef10714a46630855718d94a3e2ea927504ee09f40528f7b178b018c5e2528d8226043c17581550cc54a2e0488f7aa4d7050412380e501fe1bb436c927d24d6098c5af4f5b861e0bac13b8f5b04f948d691a89ac950b032c54252898baa4a228e9d23323a630623c3c4810f0d2f1602f82a896e72dcc5e28c0d05a62dda944c27d24ee09ea943c63b0792125425a9244a50b12ac9395283859e050c07f5281827249fe071811ca3531dd43c6500da35240345eb4b81829205045c0526d8baa159c2b5926ca4eb00ec01b827ca463175431e85650ad609ec13b923124e949f6067927b8102027293cd279181a0ecc5f9527987620ed45fb52778aca15ac8ab527585e207ba939c14d01d2043a5b9d27316f60b345b95273859e0b445e451a98432084c5e04fe383823f8a41cc567228e2fa45ac88392351041e08386c6a2fb1ba48be41078dd2041a938c0d70551496e1759238a47b013c2ea85670ad2105c200844504fa09ec01d822901be48f492d807aa4df0224060526d9e5e08125edcbdb1806083c5f74bdb843a084c5ed526b98060ecc619525188324942934c6f9023d499e09d81411736488c5c04fed823e3fb427b5223829a488a0b3c167037d474e2b28567128a250c4a08949076a0eac2fd8f990bc2474a91cc5650ad648e2932c45f07fd498e09d811ea4c30e7c0d6525f808e010c5cc525d876a2ff292dc14f24b318ec2b3856909ce139422d83fea4a706e447b524783564576231915c9fcb147c69ac4830a212a7e2b285691faa0f72419d2470d062a7c1b185650ad6091c929807300e2) (ReplayFast.packedGroup 6 0x4d261a6823520423f147df5347869a19e43ef8efd06f2194c7df85b520f14cde3ef85b5266d3c7e29e815b1f4e1a642da85b30c523c7a7dac2991f69455e2fb920f22ae09ea9a2c023004e05ba9a1cb1725a31c9c3f55079a0f23db287ad1d71f8a43d28edc59920490d3e158834f23b54b362af92d0a50f13b494351258ace449277bc5491ded436e33990daa12f178c84b50dd8bde437205ac18901693cfe0a08f3e827b102496640f7827a03da964c15325914cee2b38640a463170c91850d18a4243428b4c56522d140f6339903ca083013c8204ed98cda3b627a9c6531ea54c661a4933aa43f102c90f52e38bc64b8a93fc5e324fd3bc60c78ef0a54b0d2c95252dd8ce64b72976c0e725d9450609d9318a22701a48a050d38276444a2ddc0e921a50c762dd831c8c4f16bc3134ec38b863b0a9a0c2b326814c8e3078590a41717f4905529b82864a6a1f4c41107d14a7609f929ca4cf0524933524581ae491241cc3051071470e0a08100a2db03248b651bb827e470a87cc2132375075610b81d484c7124c87c40db81b6098a970c46326451bbe21886eea59708a496552af829a4b8289fc20d227d4a262e1928898c7054c6315171882e45c289ec227227928be2f18a2e8fbb04e43ee526f844608123e2c66d0f891eee1df87ba8f4f08ac3d3491d941e2472910c089255d2dbe0208b6e882b1054910525781aa49ba8fac41d24ad47ce2f991f4a0eb105483a4f45882a3d12792c03b1e493d4e1c591f31ea54d06119838b063d4cfe1a482992675341e0c181871a0d4cf61ab82992026465a84bd09724154bee16092faa6770dd480592a6a6733d5c3f5867aa66f3bf418f533586c61a22999c5390a254cc677c869ca65f169c2d6915aa65b152c5514fdd84563f72131c22704c60aaa90fc13f077613141e7921f09f54cae8df8200a6531f3c39b82fea64f054c8d044f9a2f20f7227ac4f500b213e2992c41708b6100a991c1a71fb14c8603c807704024c7e0138130a63715f40f641d7842615c40e081d6a62b1524274503581b2118c0d09034a62700d43ac86cb000e0f2a986c0db0f614c2606b905ca60f01bc23d530582fa48f2981c1cd04894c0606c80c0a5ff026404b85dca5f70afc01646db83861b6a84dc67321354be606b8094a5c70a748448f759eea186a93fc2990c3149b62b485670c76138c923c41707fd02d606586e1070602d2778d2b901ce3bc28f0c6010519460e2f6868ca2cb172434650b98ff23e9a717c7f10e8642e267cc1e1039d2fe62b4856507b91fbe2f091e08f63022c054473f87162552377c0a5047e026a364c2350fdd0c360e98dd8824f038c93641258272460a081d18d0a15005e97c8bf717f2005c09c8f3d1a7503de186927f0239005e09284bb002e01e467c8e31005238dc0818ee50442376407b856d0ae238b498183dc81ef049425d91651c6e040c00b802900f23b94110812700ae03dc6da8dd90802161470f930517ee2fe42d187b10dd23cf494d8d3a824f2fdc5fc9313002e01e409284bb1c6e33e47188075024e104471693030a15049e00b802900f2049425d81031dca08846ec80330802161471b8043260a2fdc5fc8fb30d921bb43ca85a30ada15c471683dd1e7a049a081ce3722ca387c09284bb002e01e403a8cf91c624c140708bf717f238bc20684c91c6a4b8c1108dd91e7a34ec168850b0926040c37686ef23221cfc18682f9248e38aa971ce2f0b2a38dc6fe858722ca045c81b8958a2cb33e497d4ee587fa4b1420044ff80fe13fa67cc125098238d42628e2f0052005c03c84bb25fd1e162f78ee489ff032404f427f84ba17720b3c01103ad049627f80e102f6498c37c8763024a33e40b3805722ca09fc3c25165802e01c401080c084ff118c9718e3482cf010c09d80e102f6498c37c812519f2005c982931b1c5a00d47d984091c5e117c8cd41279a76124c8b94125819603840bd92630dea3fac041809f261a3242076c167013d031620c807a802f005c0769308802f34ec98080f11b6a09fc71b80c51c62104c98a8031260a04946488081260e106c00b91650d8d005e00e80170052011c0208e2f19f2117c06c83fd024e01ea983c27f260238dc0628e3108264c5469d930501c2007400b80291c5a12547f48047008238bc67c841708be036403d917122820ff2092cd3b260209fc71b80c51c62104c98a930501c2008400e801701ba110471684951fd2011c0208e2f19f2105c22f807b024a02fa13fc0c51c6234ec98f827f1c5e4c0471b80c51c62104c98a8d3b01c2032c067930719f2324425f8e3522bb069c8ae427f818e4c040628e311a764c7c13f8127082e4b6a98fc4950f0b4c6c716427fa60203c46da8d3b22e638dc0628e3108264c5401486f10f0a09fa98ec41708be0ff2980ce37018a38c498a8d3b01c200a46c0931b1c5a125498e84bb0982131471a93011c5d4c762099306a63710f4719530f8f0613f2983d30702014bde3b4805ca59f38ac17c8e1ea0573ecc38681be818b031471780212056462e06c918aa05734ec0628e2f0052106498a8e3700624c14070801d002e33e402092f7019640ac03d815102ae360470f850507fa11349678e2d08221aec7d986f30dda047418380fea59f11048b68c90a0572fe45fb80f51b020374648807f01964bdc01492cf1c6a)) (q (ReplayFast.packedGroup 6 0x1e229dac41127694e862f793a0a71b0d349c6511380c2444a301c64f0c054b2e0e392ca9f0b19cc7c246bf8c9e1afaa30c1411fd14dc61599371203116fe11a85bf2031479e11a91e6a8bf08ec907545d873a1aaa8bcc6db22f1516e0e48208a8b3183c36d8592a8af17b49e254558d8a0c7aa29cfc5203151462ff8616a2cf038c8b3544f846a0c7aa25d44b145951361a689c8a8974cd45464af795ea148c57b54499652148c58f5447a00219daa22cf8d12e9510e1a4893885af0d2416b544184760802a1fc349128d437e2fe86169fdb148c86f43d7827e3fb2085c4b109660f5c085543d8b9e112aa1dc66d0c1608d43da51d98a924762a0dc2b30cda148c240941aa8730e7c0d9542fa1fa2cd2319d42f0a7218ca085c10b00f550de1e484b6a66b17d499a4f1f88261b2a3c4c7891dc23c7aa1ac11b1ae53f3e2918fcea8670fec27554318a5a1562a17c6090a721a729a3c2b307164d1a12ac25504ca1772364c60b0d911b3e2b182b50d9d502e81d8f89281600b28a7d32f20f116a624085a8947703cc09a467f8cfe0c7a2d4d14f0b5216bc51d8676a2370acc88d54298b8250a2a16c1a1224150ae2f18676a853112c20d847a9e6708ac79950c18aba430484a542787ea0f1aa12c5fd0c122ba2a11c04b009206b2a10c2331ea54dc60fd87450e720bfa3bcd3710ef1507e0a78130a83b17f484b541b9f9e456c3f985af0fa1446e119835322363f1418f514f8cce1f3c3e887f10fca453aa0cc60b282f1f6c77c90149e630d7c79854158bfa40529fcd2ff02e9456e33586950fe64fe43f84acb871e182c11a915a93ef2b2c4fb54138fa21e2c28753af884a4ebaa08c6a90d56184c2a8540f8ba209eaa06c7e50eba126a8a7d14f0ced502e9bf90a387aa0f1a301c6030b193a261a982330bd63a224f3c53513cd14567c586bd214614527edcfdb203d446e1a9911a8fc70d443f154098bc21ed2922c2232489501e0e38640a80b25a4a01c34d1365500617086408f731d0c31787b8a19f08c414990cea6c305349b053ff87064fd287bcd83030633ea861d3ff12192c0614990c29597056c29e90f70a212a3e2a18b0095032a3c540835715954f969f289b2a7ff0d644d953fd83f616329fdc539203d4fe63e890d79f16435a2dcc6690b714d1e9979346a7bb19b43a193dca7ef14d484050998a6a42643ed53f58c163db251dca3b0fbd4fce4d991e9a12a26b2769c3551da518ce77c8fa48c4f1d1431345b98b7218cc3e88f570c4f1fcc8f445b98b72189a99cc0ab051d1f8e99c87e2951f0d341a48a8ea7e33a5474684951aa94fbe2f5835920f14fb674083b51cbd365e97f8d96a7d7152c35553e9854a397a9f3c745254d4f961ab893ea7c73a6c68681951b314efe9df8344a7c30ccc2ee53df846a4ce47df53dd8c5e1f3a9edc54b054d4f6621c85dca7af0ddc19153d58e96439a9e9c359215d283614e829914194f460d686a3035d44a6071813922514f3e2a692a88e9f4bfc9cd47358e6a1d3a9e6d3910895365614c8d94a7971dd43cd53c98a9a2a8a9e3c2990c02186a9e2c03d0076160a9a5c521203d42262f59089052608c49a587e6a15f0dec8574dc1876a37029e1c3571291406e1a6866706e60acc80d53c19dfa18ba9dfc23d06dd18be2dc862f063d4ef635a86d2a7770d141a082bd06dd4ee61bd891ca76f4e9c71153b58ae20f322c4c5990cae16229d9cf2b13854ec67e29088a75f18343da53ad83a209429d5cefd1f520d3478445db8bb609e285ed0bd21994ea61bd8aaa939b273414989ce8f8f0dec3e353a7875639023e3c1fb0f8d03b604080cf01d94e9607280fea25344a408e521b81ca050490d4f038cda0acc3d186591e054e8e2af86050f694e861ea857ca73f0084087539d819e110464b539ba30a05d29a5c72504a529365268616a0170d2c805834e9ec70d249a5458b85163d8c2c55399822e13aa9cbcf49051607d42c95395846a0a64805831ea6ab0afc9aa53938c1e164a9aac23b26a94e462e385db04f94e3e01d803704e94e361a58914a717062c67d4d97a30a05da6c9cabb0532292266ac3b11b26365c0c58cd49b27061c0c18d0a9a0f341c6c9818b19a54e260a99174a70f08f415e835d0685424e1ae9092a70b062c66853838abe195c0fd9328a703399c1d98e20a2cb0c1433143dd883a0f727c3d1650685365630086189a1334240c18d9494ef00947c34a3992920d5448b4a1594ee285451c411182aa04429bfc04f07f200b2186c35506194df606e87b0a1f717842cc91ef149a43ea3cfc79f0f7d29de14e829314ed0f161e286408a2b120428a537b809601240da4f3981be0aaa1e2c3c50921285614c8a148dab3ce436a84eaa6f33e4410253778bca094a9bac66b09021f3a9b9c075044a043c17953718f5a16329b7c37f2415419e80a84830a6a419c3f8536d8f6e1efa9b5c34b120d4da615e936901d63bd48aa82f0a6d30af486381ed00ea08a408782f0813302640b75367846a0acc0fd936585fe0a2c9b1cf490e75408e303829920454d86074812ea6bf47ec099814d05e14d763298ecf1dfa3db42da8fbea4ff180493f535b8bee112a9acc04f26454d5e1e19322a6ab077c0e75353a68a46fa811c1fb2046476a9a8c5fd06aa0a74950534f86aa0a4c9a6c231162d4d2e18383731ccd) (q (ReplayFast.packedGroup 6 0x272256acb8f1742161c5cc4a53909e18f451a85d514a60d0c56a8675298d2b5631e85d5146a294c1a18a6f05de2f8c56a883317f7540493c4a5394a62f8ea3388332899294e537863d298a1754529833d1ef20e9259bc5bb26cd2cbe2b389c2946b159c2b582092a360e7c5f181fb165e2cdc4198a3505260a945fd4b2f8ace15ac104951b073e2f8c2b281fb165e4d247e6551b8ace54942b3856b041229bc5ee83070c7a1754a978343068e15944e189bd1292181c1ae835f122e2724804951b0e5154be2b3856b041229bca978bdd17c60cb41d88be0aa5f159ca92c1fb13854d9e5ca82fb17c13f364b681fb14a50e1e32b8607070e4d9a54fc07700f20c4a537ca6f083654944198a9f0f4b257c2b29447122e25243d289bc953f29bc5fc95250aca15a48f98fcd153e18ec174865b096554b63598c68aa5710342058c6097e32fc463755298822104c62254ed82a653b2a93c5670ad648625f8cbf10b0e315a537c56b0aca29bc11481ed10665496359952398de511ea2389c6aa4308ac79c4a6f938e511c537550f98661a0c63353698cb612c2537ca6f18964da45eb863b0aca2644a9086b310661a0ca8784b705d22522a90ca6f18964da44c891f30d654da65eb85d50c7a15942b584932a4230cc35988332a1e519c4a4897326d20d0aa90c4932a3e2e1424a865b18c1547e174924a97b331bc626857117b129bea8f85670ad608ac102856518de31345ec8bf10ae22cbc55a81fb14dd547e2b28c6f189a2f64603857116660a645374f7982d205ac7bd4a4b83460d0a4e8ca4b06fa274244cc5d50c7a15ac2b48897149622641b98a531ef20d12a8ec917069625caa80c5650ad65402a8dc6bd204154667f59298975707b4173827a96cf2e9c5d5824b168912d61e484b496c72d8c1d88b66aa2f09e41b5508986b24222a8ac5670ad2136c2005513978215c45f25511895a5422809d0132041543e48b81d3137954360d39296a88f15942b389c30b3226f22bad4470ae918762b385e10c2e18742fd829d1469542e2fd86431eed542620e8bf8aa0f1acc32f550581d240e2a81c5650ad60984a80c22703d953fe5e98571188d53f600491c2a9f71134061528b81e24a2a6f5c2cf05a237aaa7cc41f08f53f7e20f8fdea9ef178c7c754f59cbe0eb475553bfa77e0cfaa79c293053a224aa78c0c1035953be280865ca9db0ba418954eb8c2610b423a54e99f7225b2a73c7f10d7a4252a72c59912d9538e20c917b09b600a41fe4fc79f8e14a429a8b149f8f2c1c2918b028f5f08c47e347a98ca60dfc80847798096013c27546038c9e07ec7ce83950fea1fcc3d687390ef2180a39ec3b3075a3a2a062c04f01891b0e30682b306e619640fd872d0f521ebc3a186c30e7a40647b2cf651ebd538679083c6a6c710b41e99426851f3edc9b1828ea53f053c94f434f86f20d3aa6fc2af0c9a0c1c99454cd8c0e53323a0c60b0e8153760be8d108c4f1cc431354db882e1002a6cc6250cf11cb632a872ca86711fc32885b8a6e3195c9b850878902421a2cbc56707f61844a1986410b2e03d491443af875e0a2a99cd33908e9535e21a80bb08e950262ae9408a9ab0dd472354558bca51548f253c18cda19e43f387df27824e62a69c7eb20410c8e11a8322a2b30de43a0c74129a618948ac54d39eda187c3a054d18716482aa67c5e30cf118ae3c787f70f223d5c1bc862aa99b0e1c80c81fb201e0a2aa65c2c304820d12a64cd9903063432396c6050e594e26340857ea67b120c29a86511db54cce2129332a1cb0dec99e504986ba4e1c15e90e520923b9c9c45337811600b28a7c6310c52188c1a68379265e453c99b8678a98f51344b954c5807600e41794ae795ba2b9aa61c2ef264e0bd24e5c29d13954dce1109372a2f3183c8bc85929f8b3f14a274f0f847a0d74787420d808a0832a60c15b21d618c428853cd8bee4f32a5fc6310a2d52e62ae94b8a97b39342b88de0a9770f7c9915331872a5072521c37f0706290a841cfa921053be69a58ef9266152e62f48f4a93b70dfc4ed54b7870a0dfc472439987320e544724f7f9efe1fd2a5ac37f0f7943ce1c190f2a9671cbc7d3512b8bce47321c6c4ef22550c8e1c683228c573e9c34c85b50c554e6611a93ae9d0b3a146f4477986060f7c9cc44cf8ef2133aa0dc65328354fde32893f6a96317f47d354afa39a52b63f08ef2a9570acc86654a98bc20d3481094a78fce52963ba93c6a9470fdc2c854a18ca64d1a76ccfa91dfa3b62a4fc5e323994cc630485390d291f6e29a93310fb55236212948ca93b1f9c3ba927ea9371ac495154998bfa150c3288694a92f1064200549588c21772a49d117024952460488176a91f348c0c18daea91b1824833548b8a9a52263588f5ca90f15347ae54858a52520e3288faea903178c2ac87e10ced51fe2919080a8fb0abc32687cea3e3194c8f8547b868e47caa3cc4870a021392a3bc307267951d631186769fc71ac444844558ee21152106c20d1fc551ce03f80b0a8e3099c986546f81ea04b2a36c4d50c8151ae72c8d45092a39328cac361232939d61d68e74a8d31ae438281608d9b120c2998fa487af1dd43a3400387ae000c36654678696245aa32c0e31fd11e261a68788a7634ec43d154638906406a876cf69242a164a3c4c7430d7a43b47df43918722) (ReplayFast.packedGroup 6 0x4da4a8f47198956146a2b7c4ab2a3d13d6074950c815b311c624800916fa02b42b7916109e915be2b7844516a915be5d980ad189200245be80810ade107c0aa84ab0a1612ec0c08c4d0cb630440a3800916fa12ac942851b172e1ac48af8523001515be0568c4909eb155c6224197809215ba056c0ad0c7631240cb871909c649b422f8b690ef200245be803909ca03a47bd807d089a12ec2498c45088a2d5406484f50dc24af227ac78109e91c6662282a3188612fc4ca42a38ace15a4a6d4197815a31240048b7d0c7649cc5cb84e5153a2652056c00916fa12ac2228b5502aa107c28584bb22c22ecc06792ed250a2e5a02dc56b0ad200dc99b4009801203f431e805b05e6290444c405b8012304492e805b176603940048c11028602b407f86ed0e2603f45208bcd0ace15ac93782a517ca091c89f40ad80b62ecc0048c11015a050c07e80310c7618f431a85650ace15ac2b482d1059e2f34610803b148207bc00f81f11e8609b45fe80791896091c5f28b5501a2011493d86d70d96467c5298c4324ca40fa02dc0091822050c07e805b01a6033c0658bfd16aa2da4520803728e2012481a928b16e631245cb8a9d030e459a02dc0091822050c01885670ad60ec41da8c2117fa540ca38926f179a2d545f282d103820a94123805b041902b610f8c4a801f091c1524009815a3fac38c8bfd01a6277c0a082a30e1e1ba41d683b31872308419680090f623c041238833179a0da416487d5001e03fa004c2a30e322ff41d98c21075a30e419680d3028202b43748feb0baa170c5aa8197013a45f400482c9146a09e41b249df81ba03645aa8b69032e01fc04e4719854602b437485650ad61c645aa8037011644f4a388bcd18420b4c0a080ff01c2038c7bd804b172d1c6606780ad1fd60284123952085472ecc1518b55015a3fac93e8247032e54845fe42a3976603944e880ad0dd2050407f82c924722f3415187190432312a151c5670ad2101c02b8c4b14a610345cb82a318861be41ff86e3089a117c95c8b6893a301144e847199766039405686e9028203fc1649239179a0b4c61087190f4e2ff238cc141176600c406986cb0dc21c645b49305050a2746a938be48e3300c40a080d30d961c2c5d9803701fa18ec31e856b0ad20124044802d01f645746248181037e155c622865b18990f8e341836a832f15942b58247049645545e6412181ca286a056d527032e2f945378b9702722ae401880450dea0a8c36380c701c602b40908b5501a246ac5fe40ad818e1bd43b0841f082e31146218c4b253a13142c38179015a0fb4a7d8b68832f065c5aa86f514de0a8c5cb8be50e321d84090841f082e31146218c4b098a004687c858700220faa090cbe514de2e5c09c8ab90062011437a82a30d8e038c31e86350ace048462292592082310c8c783e3253904865f28a6f172e04e455c8031008a1bd415186c701fa18ec0ab81210976142c22284b68243038c09c87dd02420f8e17e8c391536034c5fe42a3972e159c2b484071896103462183ff0802116c22f84bb18922da40ca87dc832f2f945378b9702722ae402280310c7a18d42b382a3032e01dc0ab8c45019e1b1c205925913a10a8e36f80c701b20a8c5b4419797ca29bc5cb81391572038c02286f50062065c5fe8abd16d20f8c61c82fd250205e40c8905d17650f8e55e8b6901a21b1c20386f50c7a18d42b38ab5023e12ec54e90411892310c0d583e307c2118c4ef4ab5956a061c6244abd81a21b7ca398195156a31220cbca6f172e1b7c0cb8b6901920a8e0c19472832f29bc5cb80e302721bd40cb8c3915360a8c08f81ab153a31220cbcbe514de2e5c37a82fd250206440cb8bb3206a3122151c22b06260a8c1ce92b5270d29be5f28a6f17fa083c02280311896294c0a080d30d8d29be626822b17ca01140188a6f1896196c1098c45028a1b1c06382a89573084c6254ab5956a060c5b44ab582f640d45d94a9d8976159c2b484c109923114a4b8c429537060c5b480d7256a05ec5d94a87808a084c3634a6f9896294e2039529081a54546214a418c7a540c17892769473099c1524a35a4b648e45be82c91437050407f49d1a082310a44cd25d182120e660c8bd7059a30ca1d3cc0f10723032005c3a700160dec0058371113227421d3d5230d66286c0058a6f18320e9ca878c6e9437159c55c856514362ad2005c00b12bd286e2cc8abc8017002ca9147a58ace15ac937400b80161aca30ec643276115be01c856b0ad20244075802c87af0cb41b440b1846619fa005c00b01620d7c4198565122e511c4e38973137a18741eb87a2816320cc3d2400b946a2cbc51c8c1d0162002c5c7883314de18f42b2856f17f60bba2b7ca8714362a543d1874715361dd48f7400b946a28e460e80b1106629bc00587a4816329bc60680b1060e29bc520800b8c7a17541a18c0d14a6159ca6282ef05e23de40058b3681632e3c2b78b9514de303452985650ace15ac1d08179033606945d7927916c6020c93780cb17c202c4370871117c62a5454e8a8724ee190c5e493b1227d2f8e31e85650ad6531417782f1227a54122b7cb8f14de30342ea863d0aca170c2b3856b05f62f84102800b1e5e0bbc5e48c3314362a5454e8a870ade4ec25c7ca6f060e3032529c04b009a4d9a51cca53171e20cc51c4b8fa786))))) (q (q (q (ReplayFast.packedGroup 6 0x2d142e585d50c7a15942b380508027033c0008b450216032c59f87a516922d7c0428b570b0e031c00485cb0baa18f42b2856702ca540c5a3857100262c6c028cb53068a05fc4b689fd034e1abc5378ab080270004067810b01962cfc3d28b49168e07040048b5f0ae22d04072808516ae161c1dd805100ae00d42b28567004201f418d8b5302fe004c35c89fd0ed21c140d383e907d6058c2998b5c863700245af8b470ae22d0431e8565034a4b8482b8b5d169a0bcc0c082d113a505965a287a516922d7c2ea863d16a20d0c0b2802106362d4c0d292e120ae2d7452082ef16e60604471431b8ace0c5c0bf896d11ce161c05d800f16ad05963d28b4916be01242b38b1b16a60c5c0bf881912da239c7bd858702560a8c5ab405580ae01543ca85a280a7014c02b8a868003032c000844516d9021622f800e800300042228049206a016c01b80891ef603840428b9d18ca061c4ef40858112031c06040018112031c00080c0801f159c2b4924680032d9c024803701123dec070810b0f4a15ac2b2913d00a2014c02b8055018e002401a85cb0ab61134231845f159a003c62a8ba117de2efc5eb8b3d0776226458d818103822e143578c3d00161a44349871d01fe1b9c376875f0dfe1ad438983e7010e02140009291098e14d43da857302ca0c6c368471d970a15ac2b2913d17ae0b4c92487a71865003e2b5810b0aca44f40448b67089a118c22f80c7001e1e9400485cb0baa18f42b38ba9174e2e2c5da83e903822c6c2c387670d5e0d145d8896d0e3a002c1c790f8801f02245b380c7148a2c6c00780bc9637069405e4a45888a2e72007c56b0216159489e8089009200dc7bd80e116ce1134231845f159a18f43d280530b96175435781b1068a002c44c8a4516fe2f9c5e7800f0e261bb407f929b05a6304c3d38c24801f002400781d6948b012401b80891ef6038408587a50ad6159489e805100a6015c00483c9077629145ba951316361b9c3af915107cd2c6e3d2856b0aca44f45e08049006e02247bd80e101fe4a6c1698bdd0f4e2f82522c0090776159c2c383e912da1d8458d8bcb071e0e2c5224b1b801200d42b28567038215c435b815f16352b3631e810b0f4a01440638009006a17542b2856717da2f545dd8b9f18a631b40e091b3077615c42c383e913fa2c6c3b081a50d6e0d140af8acc96cf022402480371ef603842228b66950f2a1c08f4b6b87760f9a5b3c0c7177205ec06089df822e014c02b8009089a118c22f89df18a2047c1dd8a878df21d8c1f3410b81a62df42228c0080132a1c004810b23ea490432d8c6896b7082c10e821f04322d9c5f94ab59fd61ba4a7e809e950f2e54004810b23ea54242498b6b16b6033c55a8c51150e2eac5dc4ab58012042c8fa8b9516b610742b38f45156a4944a8a844d16da31945ce819522d92a1e004810b23ea2e545ad80cf18ce2dac0a08031081a2edc5b684ff0dae3fac8cf8a87043e2faca938c16976f002408591f5172a319c5ad8b6b2a12124c01e80490f4a4a2c5f5923717392ece0678baba2e6445c9784b9b81ca05f479f4b97881a3eca5b5c009021654448fa8b8296cf17542b285c30ad62f0c5d5923896c7035c95a4b55aa4e2f6a085c009087a042a59bc17920ad2af63638feb25e12a6e0bc91fa93a3549c5aa471981ca3fa2085cb950ace15ac38c807101be0814085471993a21c645ca810b96b62f6c5ca8b7d021605242b28009083618ec5fc84b3007a159c2b5802f166e49647a38b6916aa1b1c5718feb048e027c27f807d01022a6c7bd810901d607c45b3471982162e542b285670f4a2dac025804f0e3220ec41a882715aa2af4262859b16c62d5a5b5c63b0012106c5fc84b31e66198a5b1c7a502160524004841b0c762fe42598567005e033c59b92591e8e2da45aa86c71fd6027c27f808116da065c5dc4b37819e00bc0a48009007a226403e809f1fd6319c5f58413150d042e31d800908362fe42598b9516b2033c5b18feb172e00bc630810b16d2451c5f48b37150d2d8e04f84ff01022dac0cb8bb6966f2d642ea85c30ace499c59b82e924b609f46148bd1049e2442085cb9516b22e5c5b48c61189e011c067802f0012106c31d8bf9096600f40268bb316d603640cb87a5176e2ffc040821d013e2d8c36b92231736042a5d9c0cf005e159c2b584ff0dae08145cdc20b044a2cdc8cf4b978012159c7a28ab508b611345b58c5f031645b25cac441001122660258898971f413c3314b7d81a6033c5a54b6396c61b1c7f5809f16b52da6a958c4f082631525b1c14902762e6a5aac047008a2f9a59bc149028e3052597cc250762304a56dc20b0406403255ecc61252a315255cc20904592ad622f8f44953b3f7432f4a9b80922db2537c38b0015294e09c9166946b04e4a324a1b86a619e24efcc6518a213245ce453f95b614fa2bac6430bce15d202dc04b01e2016a4e8d5270cc51e0e25d85508f031064a8a47198c76012c02784e689f7012486a40ad84f20dba004cc470f0211145aa80cf005e00245be8719188a052428d8493015a312c33184fb24b608645e644fb988a00245be85671896198c20989d102a63ecc3c184fb09764c9462184c525be2e5a3c0c781189922660748f7a8fab4e7c054478190661e041528bfc8f0300245be863b07660ed46108c110d06) (ReplayFast.packedGroup 6 0x1e9c446838110c51e9e54391970fbe3bf432381b910a61804953885b110e1e9a409ca8706ae224c4189319102622dc1c0920310cd20c654383071159204e8098b3e8d2f060c6c1469386d24e3a2d4c06700d60aa434b94f30b521a4c01b803b0fff38e464e824f1bc11a5e3498037007609d43ff45a98d6216a2349c6930d2e0d7c40c480d86e64dc2349c06900ce01ac036924d0d2e0d8c2d4880d0d26515c1ba8812904753cc14c886c902720144188813106e408c41e480d803201ac396c20127251c4e34385f506c91b4611a94cc8d37192c87446978b521ac4035902c8d2708d4119886c8217042c73682d31a9916a601c884a8ab707ec3964421884a3d649a540399116515c41880390ab608d41c1860b00ce01ac15485a9271e0d1c34b87bf084217849e345a98ab60c5401c842105320e0c033806b0552222ca2b860b0b521a3c01d803d073e376c71d869b0f7e1b4443a88a70d251b462f085711b291a6e2ad80390c163b3c9528ab08ab700e421082990706019c03582a91116182c2d4868f007600f42ad871310f61b44439839f114a376c71d8f9d0ae23dfa2adc03908420a64033806b0552222c305803b0ab64e3c7c08347104620322adc7ff00ce01ac034806d0ab60d54408455b884200e414c806700d60aa401d855b1bb21a6c0e98a868d37222c21094570b5222749a886928ab7222ca2b880d1062108401c829900ce01ac154888b007600f439181d310e252f2210c06700d60aa444594570072182c3348037007600f4466869b116e1c4c7c088a310ee0d5411885e90e46074ca7994bd1bb2156c34186810842112a34dc0390c1622cc45192a71eae1fe4461869b118922ce44580390c1621ec43b88ad114f0d2ca10488f8bc20e0c3058fb51ee63e62445c5a91085220e7fd81be90474a8445240399046220c2d48895112617f443d886d00720d7c44540398b522254411887b10da224c2fe8883007200ec77a888b90fa508443f487b80ce01ac1b1887a9107019c01c803b00d60d1c77a887f069621b443dc2a9271d208e449887b0b522254a2b888f00ce00ec03582a9104621b40e98355053a37846ec88718d063772411c06700d60aa42d488950bfa00dc01d85f51f024e3c13c887f068e08bc7a9887c82170b3408547858bc600dc01d827505223dd4a1545a990e21e1445985a9104621fc43e838b2839208e41188718f0a22cc4438883114e222c43848b38c8a190c27d88bc914f16a42fe92e291174cc42d448838b52221c3c285fd110621f443686450ca60dfc9f7488780ce00dc01d806b0bee08f4154827890471e142d4882311662294322933090470e3c3c288230b5217f4322909710251d061c787408f0b1e143ef8ecf110e22fc4464887914e1e143ef8ecf0b52221c44585231f5d229e3c287df1d9e16a4a428f9d114e00e401e928c8f0b00ec84a8785106122fe7ce88a8910f00e401e8651251a221a2d4cb43162e16a401c803b007a22fc45188770f0a17dc46685e7168e2d14328928d11812d1e449839511592d1632388930c1643d483c88b7068e08f493a4741846a1d025a1cb1700ce01ac43b82a90b5222fc01d8785119a190c4ef8893006e09d478783471f7622da58bc5a9007200ec5a188bf11261e1446686431d1222dc77a82bd068e53141498383162d2d0e2d4803b117e224c45182310f0a0d5c76a8293268623322d4c5a9115920a60fd87a88b532d0c414837f0ca61914034806700d601b42d482af10212d0e5a188190ca6191401c803b1dea0d1c33d87df1d9e4ffc4494b438c8a2b32397cfaf0e5e50aa5a0c44f22d92cfe27d88cc967b04c40da4b1b89b6142a58bc30520252b36329834d268d2ac643b936f10e12a1e034806700d601b44084a6f807600f4852457b9daa40042bd4a458fe21af43e94a35808628d238ec71d089527f62ae8ff293bf177c2f385e3278a23324e9c48321a11fee41687fa9193178c33e48b59f8216f4a6048ab8c7e12da44cc34d287d20b60dc882c90a3104486947b7a45a14423d3d2e310a11e9632285e31fb51bf62f186fc8f2b17dc13c471d885a11ea389c35f20391bf629394ae8da322d4a2b88ba8d2722aca2b88b08d23179c2f58874816317ac058457380fe03248b594728ab715743db871f162d13ee2f793c4898f0eec02e813d0ed2124c8bb83e682cf15c40b393b487d3036420b931083ab07548b7929a8327064c91e431b8cde19cc1b44317894619020dbd47f12cd0596329894a82170b446a94085803a043202bc0370ad615a427d40138c76004c273405180120f242b8951324860bec5c64013882e4962000c057018e002406780cb0216000459f87a516be2d240428b570776161c0098b4300a22d14073817b02ca0fac37e926282cb02145ab84c9098a2d745ac846329f10146004808516ae0eec0cb903516822d740c384c926161f72009c0cf0002042c5af80cb167e1e945a4808516ae161c02880492516004a028c0090aca159c01d81651191004e00080cf0216032c59f87a516922d7c0428b570b0e0124004863b0baa18f42b28567168a004c01c814d00a22d441a1896d062e2d4c0d292af25c2138c5ae8fdf0302089c4fe81658ae22d1a028c001019e042c0658b3f0f4a2d245af808516ae161c00485650ace540c5a3857100a206940db89fc80a3)) (q (ReplayFast.packedGroup 6 0x190425883c9001132ce8f1878c99171ac47eb4c6d9c5e5342632ca9f233611ec631c06f062531861628169067d317e30393fc98a73e4410047ef949a1fba628c37f0ca60d3415988b391664cbc627c7df23a1313632682b12865312e1ac823322b1312615889fc988f116c2a74c4585ce07aa621c23b19f130f60408160987308ac1148274984b0bbc610c2bf040130760719282914b09748c9435186a222922d7c5b30b5e504a60ac96b06a626ea0c7c0e7031e058a608c5650c81303e5f9852320f53036018814101a61aea600c155095a4bca5ffc0e7098221ca5fec39f03611a761c7911e8b6f194c5f9878f0a4619a4240850f0b6616dc34e947d0fe12fee26b854e97e71fdc5f6c52329623e9c3de860b148d2fa61ba8be897d708d41a6860105324e5c3a387e7289e1894a674be9869a4f025f2c34d17c9185e2ac93cb0c2d2f962f194a70cf92f8e06f83d908f52f866598c8b0b0e32fa5ebc5ab0a1d2f561a683791eda1fc43a186bd0cf618947744bd186ea4e525e6d2a50e3e22fa5e5c37f0c652f0679e8110977f19f47a686cc8323039c0c8816097770a1c46d476f85f644a2302c65507ca1814299842509061dbc228401980323f7a5dcc0191ef1031600c80c4976f0064a054bb180323cc25d5c01926fd2ea600c92fa974f00647ee4a4f8032293a5d0c01921212e7e00c908e973700648924b9580323bda5c6c01921b52e2e00c903a96fb00647c24b75803240f25b6c0191d852dae00c903e96cf006481c4b5f80323e0a5aec0191fa52d6600c8f9a96a700647c44489803212225a6c0191ef52d2600c8f26805b0064016407b803201ea5a3c67302e11f6e30587da968b32b41258dee968718eca1b80088f9f157432582af0f9d16d62d685b5296619da59fc019083e3f2258bc1891f852af628f90c8956b19ac8434ab1819e2ad20b3c21902cd2a760aa91a08dab18fc36a420d806608323edc6510fb52a1e335939894df19147ed48d18c862342463c5e1118d2316462800890af544442b4a1b8bd6286a28ac6450a2903fe09c80fe93bf039494140bf81b202fa46ec40916d500ee20c803a91b7032c98248d7891a509a46ac48d26c5234e064947291a3199c86048cd8b9e50a2463c5fb1f69231607e928691872fe479442d785620b5a3f1c6470fc5230633593ae917f17948f248bd81a64e7245dc3b5274d22de1bd902291670dfc9ae413d806a04f2458c5231db503fe07180fe832b065409c80e30992003493448ad915a3ab40c48d22915b06340c58d1291530eac73748a58d7a1d0c15891d70b5a0c7a451c361230522762f98f2a912f05f466f4895837220ba446c4871119224e243850109652236027804b0a02139a445c1552345221e07891dd20b911ce12d826f08d507560e081d488d711cc23585dc825f06a4097488186d60dbc19882f290ff020c06581810dce1ba436e86ff0e1245240b1852110c521f626c90b490f73d4423992f88f933f2c3e448798896106c43bc0d908f50c5e0aa8317234121d60178abc90e705ec08f486d81962e6a434c35706b223fa006c6e30ec602cc00683e690cf0eec20483ce90c7062c0df485b8882111425c40bf88be02fa42bc4ad02aa10742858f3d2592318c24684f890a7121c80347ab8f561142425c3b5075638f2421c0cf25e120f614382851c2120de67e8cf50506343a418c48b02dd208e2f28231052a094240cc025005205d2402c3b51ce91fee20783ca8f0b17dc11f80a504f11cb604881748e47006431f8779284e00b2349c14f28dd1a460cd90588b5300cc88e44fb85820bd224ec13f023d126624e8623093101b62d5867c80d73ea477e8f0880d3006454e40678032037c54e403d8032012c7ff403b89b645ec014840080730be494040378b82174413e4019900a00dc00c803d007200ec14c8067115a429c9a488cc80770dd401b834d046a277c01d867c807300e440c403b80321f7c3f58efd0ea20c7c1db82ad060a531201cc0390076212a033d4f3104621da01dc7fb00ce01b4901847a806f16a442140198b52006403580690e4600dc46b84fb11a2166439688d4806f2a1c27d86930d2200dc43b886d294e465a01bca870c8e00dc01d8893110217fc971403b950e00ec300864725c500ee34984fb00ce01ac1548a870b5200ec46694f306de0c32391ca870f0a20c434988770e462cfa418c785150e16a4416869310f21c8c27d88d08d27019c03582a90b52221c349482da93a465a3c2c037150e16a444a88931102191c2ff91f910da221c1b487848f4f0a549a64037806e01a601c88db0b52237444b8a87232e1f9c3ba927f0072236c2d488970532019c03582a9007600f435994bd09f6234a01bc069006e214c0dc888c80d301a414c87a6806f1e9c03485a9006e0a6444a40378a9a1e9c03482910c262a1c01b803b0bc60a9c357837110620a6443f882306ae465c3ef8efd1f7e08bc3ca48139a060a1470447a791261e9c1b893cf0702219a3d3c5a911ae224c0348a8729e621dc53788cd0bce43d445b9203105a219a034ca870b5201a4033806b05521e9c44a88d710260c4c458830706f638841cd933f1175204e3d385a910d206e446347a7950e0d5c40985e3232e1fac3a887a7076e0c1c4188857037222a2418c6130a9a0a9c43e90f511491e9e4098371279e) (ReplayFast.packedGroup 6 0xb94320420f9c0637ec10e820f1c1937ee7018dfb0426389a701c211043e086c7014f0983863d026f1c2cf05a6378a433d1a510cd014e1dd80529bd3432c0164ce18902303a66bd13b126a0d2c47f4bcd9ade060c6754b4582fe05f40bd8cd694ab05f40bd818119c106562278194925323c444888f68d87238c0dc893e813b524c04e457782f224242bb89111202240c36188fc8fff085c10d8de084931ffc1248b448f430b9c81643af95be0a6452a425d84ba11c41d7851913190ebe12e93351362256c35889c70ca60ebc4be8ef9134d0ebe7bd808704ba4cd44d8895b0d62271c7b587f30eee194c156892d046a182c56583af03f626fc87e86110b22266c1ef84ef08fe14a4265425d93621e8412e81e9010e19b44ad891311ee269c3d187471eae1fe47e789c7290e25f4496842529723da44dc47a184ba021c156891304660d2c7ea898d1bd2269a2bbc8df290e241212ec0871ef61ac44ad89130f42271a0f4c0871ef609740f4857712b6244c3d0c7a31eae1fe47b5457783d209740e880870aee1e843fa877504ba07a40e88087057e24a479281ed0d8a243c2f08f09120a4b145e689109e1311348cd4bcd8b32437a494c7a104ba1fc43a18f8b03d20b840e8808723061464362868f0c7218f431f92d705c2021c7bd82bd121a241c48584810a46143c2de8fbf07620a941cf93808f4307a412e81d1010e53442bbc5fd120208cc1a58bcc83d309747bd892912aa07a43f88bed12a507a6494895b1ef609744aa86390c7a18fc96b81e90c9e19444ac895121fa198c4a684ed0a5a2a3a0f4c7a103d224a44ab895b04ba3dec7b787f50fee1dd4360857692533dec12e81e908e20ab43298929137215747b587f10a32263478489a69ed7194c9fa892c92530974329808703d211c4a6887f50fe21fdc80287750d8215dc4d694d10fe23e2c3fa87750a3226244d184810a46143c2d593c7125115de12e84710c7218f431f92d7055a157428c857713423c244c345778bc207447b585771b2a24827b5c2ad0b32198c27694311ed63df436d92c49efb15744ba8f0912ed3dae2ae898b134a3c2632493749037148c4c9425d84ba257c40d8b058d624cd240dc25d12b607440438f7b055a2404119834b28a9097631c863d0c7e4b5c0e8808704ba206c358865e9037271c3628916902f19b411a881684bb4cd435889c7136a11c42fa8519132226ac160884f057e2d4c0f489bd0bc20b84043866d0c7a18e44988235116e2c144e186111e56164412a825d07ee293a40bc60126da4f1a362c23306961e8c36288be893316bc8ad4087857a3e144b8894b1ef618fc31e86391e121ac44b9896f1f0e1fd43ba80870cc64b5c7b4896b0bc24f1c48e4087857a3dec4a589691f0a25c478486b112e63e1c3f88f8b0fe61ce43ae87f50e4a25bc2fe8653102e206c15684ed1ed6258c4b38523090206e4873850f22b6021c2de84290c9225ac7b4905f239e07441e48903117e12641d880e505fe51a40fc891c9ed73c2415e8f8512e21ac44b9896f057a3dec4a58f870fea1dd42fe8f8512e247cc7fc836312d6240c2f48f6a9e130af47c289711faa3c2415e89671f0a25c44b18f7d0cc20b6c7eb4f7d92d23e0c28e84ed1efa1e1c4b04f7d9efa25a2784c2bd12ce3e144b89335120625a44a58f7b12e63dfc7c3852317e605e43fa878f1f36258c24093fb0a1e3f5c2de85ab0b660d1c48e82931e113e6e15e8f851faa25c27c8c96d0c0a25927c4c3d300590ebe3f987390fea3d241d782fe9f0f194c9fa891c9f0b0af448e896f0bc64f1c3e086bd0fa6527c84a890312c63b9c4b54f83912225ba7bed4871ef902be0fd854107ca02ba7bfc9691efb06e44734f7b857a3de49dc894a8ed717fc21284510ed650aa7bcc37306ea246a7acc94d12a2254c302895886fb0df47a8c37706e623921bec2bd11ce0df44a54f3186a608cc2f594d9063d3cbe14e8a089e53148ca5a86530f9e1fc2793cb531ee117c62b285f10bb93c263928f4904a7094c71dd16d05191cee11983531ea511567be8f9c851f03ac89140af815e18347db828f0e7616f422a401980920062081c41d02ae3cdc08141cd839a19020a1c21f0062050c8cf47178e2e104471d84a91c811c5e24990d31a7a458472040118e2e1d7c0084ef782923fba775c0e3258d3ba667381831ad53b6e32c895e9d8713bca4285291dd53a265088a1f101a28c273ad0ed20ee15f430890749c23008c7084ced82f6060c6764d53a082354c2004e3d8b861a1a29ac9950a6a2682717d4d700592c66329890081af035c03d4b09a30a27c24f3c8f112d2056c4d049e593ca279c4fd8b090a6e2c62122c1cd048a384601082c69c1318448764de98a4a056c9ea90ea960b26042ff8521269610943c6940927461dc44de89c308a20f7c83b4a958c92506a547ceeb2961071e0e381f093e341fc0ba49eb8c92193454a49e793ce2a3c4f549e78a7a279a2bbc6490aed0e561ca891c849f093c4f4c571121d27964f285310a56149458249e593ca27c428f89e893cb14a429189e495bb081c5a490610b2114fe56e853e9aa700a401582c69aa3005496d817495cf01e403a850a8a7f14fc5738b189a9b0af41af8f869a4716ac311850e9a0737a473382d11aa133e66b2912f1d7d33d615f81ec997f0ac41a4831e8963))) (q (q (ReplayFast.packedGroup 6 0xe9c8c94d2d9a5a09dc2ea823d20960c5c0b88859175134b693c903e90cb1424283867104ce09b46fd856b0c7a082483f822d02120d7403d8d2d10b320745a2885910ca21ac9a48854967b2d0c7cd8f95238a05c459e487b84b621ec527c4ad13af10b49ad487b93ae3fe4358865b04b6153435186130ce22d0c7cd85f71f2a21ec70349d79ff21ac432d825b0a9a1a8c3098671149e275c8278f9b08c617dc7ca8e079e722cf65a288e111f223cca5488e6949f1ac4284865b04b6153435186130ce20d1c5278b431f3610b42fb8f95089639cc79c836908c6116c8c683d30f0a2d149918ba91d0a0a6442a4a4f9bf6170c31e85d5167a41fa12dcff904b61a7c35191990d62142432d85070ce2293c2fb85090a0e11ec02f8671168620c47e98437231a0f4c7b88e070bb93f4e2fb847b018e017c8d784b70896122c2ed8b5303be0da481d931f000b349c5078299000a3f4a6efc2f320f5096e8cc85090a0e19c412d8a4f895a293a59ec2ed04f1293e8d785f720ca275e13a904f207d096e8cc85070ce22d0c12d8831a33611ec8d7805f0bee09d481e827b089607148c683d303de0b04527426f8ce22c249e8425b968620c4350867104b6097c8c9425b90621a845a186b10a0e19c44eb825b04de177459e940103be122c23d805f16a52cf61a386a106d20a9c36190270bc6377c3f394a5141d275e41885072332196c4eb82f305820afc455847b00be1e147c449d78bb62d0c35086b11ee20da2418c5070d5e466441891af1fe520c6418826d0d5e173c2e08b430ce2275ca0084a10895275e2e785c1168619c48cd91811fdd20c635785c10ba2466413c865b10620bcc22088aa90631abc2e085d1233209e492b8b430d6214243388369106212dc320918905860b140988b4503621ff40528f8890631abc2e085d1233209e492b85090c7e122c1a2808b167a20c24eac9d70b32275227ad2c109ea2d9a83fcf1720f74efc1b450798b86175413e50659bf641862e9844a9bf737ec8255059a30a0cb49fc4e6da7260ff4015820084d7096413585dc9c6f38dc73683b31c4d413e2e185d504f540fe0aa8f3d22fe0c5a81ec5c721753fce2e0940e9fbb22644b64f63873606d279cc6710e9d3a1647088e711ea1b4447244038832100a739c25b2151399e0a88fb49b5b05548254d439b5a350a703c23f17520da26ecc3b50756390a6c7cdd91c3e0b4469d4a259c563a147e14a17a59e360213fc3071ec609fc50b8355144909fe6c78e6705fa381a138c27104fd176e2e385da9bef00b424483c69bdb05449724d8b9b163f4a085c10b1bd9377e32394ce99e7011c022804119e531f60188035005e31f26e8d2fd230240f24f4c04713d135ae6b5817f02f6360a6b5cdb7030a35aa6d6c3ad076a39ca6bad19b1e7131de10a8dde980700c4019802f18ed2fde5fb817b030236b25fbcd75030e37425e1c41f01be1c725a5c41f0e39093e004827516962fdc601824f178537966fb8de49ca303ec5a64e4ba42a48947a14d079a0e0ed466549cb8532272a6bec0431af939166b581811b11379e0bd8185030e372269fcd3f076a0eb49c04d8b876a0eb46a44d399a720ec469d4d278282349a689cd131fbe062c6c44d858ce20ca4320421b853a2b8a10ac21d042a086c81d8de6946b0a7414c8572800b124c0188a351902362c6c28ab108224c4c36386d7000928d62498a351c923f247f980e3024a28d43738e490dba1bcc22d8fdf1c8a3cfc7ee87dc9c93392472584091ca13926208840d1c91377e81d8dde838f071c0f8903d8ad6190281dc20b244e083a6efc217043e377a71bc3b5076238da1e8c0330ae210441e8503981be19c423d8437236935f602380451af937966f282191cfd37de10b821f1bed35ee93b8227280e4bf26bcc04d044601ea169cd7b1af20b4c6c74d7b859e0b446bd4cd599aa341a811cd010306363280ec17b1b191a5e34b8d1399a23f7c0c286a319f52c5e58b8d130306367a809c14f29de04c2667c613279e365a083c031020d160e2e085cd25ae160a06bc04901ad2f364218c9c968b2d145e68189030a333a803c2fd024d40169e786b2a00334048b68c9c9fff089c11582f69ff70c3c3314ff388be3f220eec1dd05e5004620680109fdf46342254fdf8306061c67f4fdd8a4e33f49758c969c8b1bb436c8c9909fe33fa6bfc0c529d611ea6a1ce270756391269fcd7f0756360a696c01508f64f3c0bb4cc79a5a331c0c38ccc9a4f051c09d8d269a53012406a807a999729547744cc99a52332c663469783121a5a639c0cf019631ca63ccd4318f233245a08d3e9fa734e41d58d3c9f9f51747e5855094170a7414c8a0a9f9b020488c4bab97560f1a7e5c613290e441279ac29107663b3266dd0431e6a3f0a4f4c04119b5092e12589e89f9341d41fe83c3096d3f0e14e890e9f77062c0c18dac9a5b062c0c18d2c9a5704ec0a48d2a9a53060c0c48d2890df0a7414c886e9f6f15ac2e1863d26360bca7dac671238d2e5e0238b968713018c0f6424d871209327cdcb430d66198c28488930ce24ba2665c18519953e1e0a881309f0b198c284850102613e0e27081349efb14a428f89aa8e3305048b987190dda001c3ad83ca9ed7010c0188a350d76124c379850b09761f72706c7dd224e0492701c03520c937ee171831685cb) (ReplayFast.packedGroup 6 0x1ac40d880c3168a0b1a1e0c3ad076a3282163c8e911d623b447886fd11f1035e01b86b100e6035ca7c851b13ad0996722818702f636f210ac51b1695076e134901681b731dc10a8dd70432389a06bc03715ce1ac432d8073180210742858061026e054406b91b909f21054014802b085e4c8c79382a9040a036c357851b237210546be820f26461ac4123825b05920e740bc88bd037636a470d8d630ede39fa0ddc59f15c6328c1da8c9681b700dc358841d0a1601840a880d72372105499184f900562b9c10280291e4e0d1c351851b15ce01cc15494f90a9a118c5a28e85107a238206bc671086e39ca01bc0db088a00da04ecf2d0e9d00de06d849f006e3c6c9c981cb1e82027401b93930db609d204ec0db093e00dc78d939326461ac4307935920da19c42b385f70782163c796823f06d22ea41fb919b288100de0dd80db013a12ac33885070cb6142435881db006e42ac7ff82f705e2077c16080d7148209947c285c70d4209543a7842d16a64f4440e8cd510d6217442f88610217178c1a68bbe806f076c35885090cb6141c06d84a9244a0274255849f0926091c33892891af6190401b93911cce037c7b8920f055235e411d820b1a4e354c1638d7d01c22934085834906ae25c20edc5090cb6141c0dd80db0952489404e849f095619c4827903d04ea3fcc32086af1cce17dc7b8874f0f0a078c0ed839c8f0b124c725903b0f0920e641688e08f0b349c3388d5325b235f40708e37021248d42cf81bd1fd1080e2cf8106837706ec34f86a3013a036c254849f095619c428c865b0a0e080c17b82f1148209540ef82c1178a2d4a101c5f70ce24a246bd93911ee23ce4915854d08c64b4c5a280fb10f623820ddc67101b6127c04e904f0c8209d4254903d0d3e1a8c28486b10376424c0f18fb50bee09ec79c9325003208fc1e393d1168a2ea4435885517ca20720ddc6b10ce2036c24f809d209e190413a84a9244a4b2c81e869f0d4614742768dd10bee3dc479c919b0a9a118c9698b450d86409c8cb87e90d8215640dd8e36813b036c255849f092619c41a3868304060274130826904ae196c28385090b8e0dc4350883906ba0bcc156863d05820afc7da90590bba2d4c02493d1204e178c3c28a550ff920e633883691b0a0f5c1cd832900122b6c85a90410002349c09e8b7f176a2ecc5ab45c7a55248aa04ec20301b6127c25584930ce2027432d85070a12171c35788390ad215ac31e800908020bcc0f180191afe017c063884b25ca08046938bdb027a2dfc62a8b9910a22d5a425c0090ad62d9c070820517b633cc425814128c246f42088c54909700245bf8b77028e04f241cc6710b8e0d742fb8fb52802190482c82bf04120e7411681db80324f4204ec203013a036a07dcf5111cd02762fb86830952127c2558493048e19c432d83690a0e489411e82791ba240ec0ed801f0fde36141eb839b0652174c00490b52082000469380fb1bee04f403e8b7f173202745ab47efa552466a3c2c81d06423d5c3f5867d108d171e2e085d10b96500413c42038a0e1a7c06d84ab092619c4101854d085a17dc22d84790b8e098412b8bc5174e1774284863d001235e4179900d216a349c000813d16fe2f3c60982d10d85171e10180db0d0610b424f84a908b60f1c23c84630a9a1a7c35184ab0b8e0d74773865b02e214243c2863d05e6078c03d924d103a20d440a883b046a22da3c2c35d0ce24b4c42c85788b8f080c06d868309521a8c34f854d095610b42fb845b0926196c12d8369244a082c11e8f9504f218f40048e4b277e4b046938001027a30ec62a8b9917ce0bf40c289d484071a7c35180db0d0612a424f84ab092619c4201919b08f648ac02f80c701b210e432d83c704b615e4004820317b6171c9608d27027a30ec1d58c128b8f00245b380e11b1605048de884b182515e63208e730f0a2ea212dc36916da3dc20ddc9f50b3227ca0cbc31705c636b2084cd39076a0ecc6a340db8af2219412d8613092619c4283865b0a121ac435785c7095a4b7c91280a50fde15ac2b3863d0baa002400082a329d634a402b819704160424527834324f2036c5268839165e48d40dd813c949f099c1368ab88fdf17dc21684ad0a12412c18b8f3d1f2a0afc9fc839d035e012422f8df68b8f219412d86130a12141c2bc86711686029421685f7014e177411d85c70912018c0248d7e8b8f110425b41c3838608022bcc25b149e2d0c432825b0c26124c12386710a0e196c28486b10d5e3ed4693842d0bee11e47ca8ff9089617741e483d3231a08fc11d85c70af209546bc82a905ee4b147728d7d00c6082c01680e1149a042c95b8fdd0bc2192c2fd85990fdd042e08592350b3e06f45718fe918f529364998941123224d49a489468af310b433886130bee177411d823f08963e5412382750af2013c7a38ba9242515e60e8842d08960f2469394eb2646012400c8ba9005a082c1108d7d167a4adc7ee85e10bf616645268578967b005c59e859f1d2d2cf60698ae3076a327a2cfc59f0b3a26da2e3c6130ce20da45d4839d0092013c2e3487b91f2238ca3b88e4905b23e447a88e311e6166441645c788ea06bc2e39058907b20f441b486584b6153435186130ce2196c28486b11ff221ec052842d0bee029c59e84a3095a4d84a70846308b64c8c4328d2d04b2)) (q (ReplayFast.packedGroup 6 0x190498185dc848b1424002854d0ce2091460084a325be06bc024845f08b202ec1e38107062e2ea48254245806e00142a694890c260a9c1b582a50cb61424249867116863ed40d7845f01764c8c7fc824511560bc466b82711f860a7448885991c6d09c63b78d3b176636d2122c04907a6463421f8ba9048a4ab206dc7b10152008406d426f9f7609cc67142058bde042204dc43101350016002843681b73e1c0d740058a0e46bc00284ab095a3fe435885090cb600dc33884ed1aea53e48cd801900be041c6fd83171b5a3cf415682bf16a6112c2e080db1f6a056410286af06e208041638f59010e4e3419090371eae410ca698fc2840b00dc00284ad0956466c284801929f2017c06d81070ce236b47da83171bf640fc6ba865b0d4630941078f7b194e350c69f9381076a1c5a06dc4ad095619c408383171b5a14246fd8ff90d62196c06d92df035e021c8138cd503e7237c479861d11c9041e2e1906081b71a8c2a881ad01d213d47da40059ff21ac432d8037000a036c19d81070f6201c4084803701b6041c3d88071261a022c910865b0d62001419d8ff90ce207cc102826f02ea49e48c2426f9bda3d8a102c16f0f0a4612083c0370cb61ac400280db06763fe48cd8107021309c41784107806e141c32d85090d623fe400280db06760e248cd801929f2031c084849f02e219c442e8ded020e09ba084c171054a20649739323092619c45a1918502ea008c0f682051806083c67981090336329c6a18d8b1562167c0a086c68213083c17b81791a4e293471b81090b3e3dac169426f8ce209bc3204389800a036c01b865b0d620cec7fc85091bda466c00c82c71ec642ac5078cd510590cee283867106d60dbc07d888106621abc2e085cf0b9650048c6849f235e112a06dc507235e036a13fce67020f2dcc52640db81b63fe432d80370b9200dc32d86b1000a036c083827f0d420dc47fc85090ce20cec24f81c719ae1284733838889432dcc9198c328713335ca7c919b0032110c21c805f035e2dac36182ad0c7a409c2ee85e30c8e08bc33f8f7e867700dc32d800501b6041c2848b431cce0a9466b8ff9233600640f981af0d8633544e58d8e84ff3fe413f82f10fde09c213fc6af054a2a8c7fc867104fe127c25481c719ae293442a8a2484ff173c2e084ed119a21e403881b3149a3d6485a820704fd041e06d80050d62196c855810706e20e6c85a8a0f10f63f6466a4107a0aa1aba06dc0051ff21ac432d8507006e19c41b5836f013a0ca41cd82a505e642d47928d272726083c2018d7d235e100c15282c9092653e47ec805f018e2dac2508a0f05323924665810718f1001601b865b0d621a8c34f80db000a3fe42e48d750a0e0014960867109da0cec1c4844324f23ce21c4cff91f924c8c8cd8a4d040e0e2242ec1f1038e008c961433ba4220cec5a18fc9230a53e402f885902d6154242ccb531f1237da19dc49f067644c419e433b8c7a0cec22193d890a318f458440058a0e0a948d78ff911023c94107836b06624b04283867129f2466c06381ed0ad619048c6849f00091c6617882c11f09036e33880370cb61ac4351809d1ff217246ba80da8b93214417840db8b9212a424f8671006e196c35886a3013a15447fc85090926071c06d94f9018e03649e8885919ae458c320800918662dec5d784110e312166630813090ab0eb46c745c9968614242e44851a33609c22e4c5510ce253e406c91c727a1163e9088c611bd10e2613f8f5884e333d417b40fb865a0daa06bc2891bfd02761b5809d0baa4eea04ec36b06de0af4a6593bb213646346ef85c9174215f41c4403781f600dc06b86710cb602748978a9d0c7a4a3c177409d81f600dc053859d15ce1ac432d80d70ce2163c309841f0a160544138809d055248c204ec42d0bee0272138c6130ce210b48b485f7014a212c2ee825904e1212e31e863b1ca109c6222842d0376091c8c98f9504e251040848a4d03aa37ac1d98e688f0b2dcc36145c797520bc22cec06500c2142a0ddc2f105ee18f413840fb806e2b9c03982a901ae00dc03985f715ce171ca7c842d209e3dc4338841f0a16054409b80fb0e9e17dc2e394f9085a413c7b886af0d62196c28d8b4b073a17dc13d823b085a413c7b88247035e080422f9393041e35f42ce91cf1c6e22f40dd459d841e38dc45e878515c616742068fdd1d1d1e166548be11fb91dbe64883b1191d171e1548ff281f7035c351865b074e00dc3588ae700e61a7c35186711e4253e495f85f7264615347ca8463199e0aa41038b4501f6238428d883d1c81035e06b85c704ce196c22292408b8f035c01b88332a12174c2e1851b089510760aa9174878b010c4f44273830e34820f7d34502e20d740f7421590f629540bbcced1ae1035e01b807301ae05dc12f8273042a0f1430994f8877f10741df84f8878b19c482c86ae842b19c48c2869f1e72177419883c482ef05dc338803701ae01cc35885f70b1e184c954842d256a39cca7591b9082a08522c7c037086d05de34f80370ce2035c8c285f725fe10dc2a68f9502ed10de03994f8858f41b4736932281af035c21b86a10c261a7c92b81b3216a495c01b81b3168a1ac4163443781ae097c3388273087617720eacd411bba36ec71181d51bfd035e33880d702a2471a06bc0d70d4200dc03986130d3e) (q (ReplayFast.packedGroup 6 0x141c32f830f00f622543fe41ed812e1544231845b042a142400290b5058e0b741898ff92646018c7ea8613085a0cec3388fcf10724d4c5cf81ed16d50b1e23c842d0c2619c42228447168602340548f2d1f9507b6309863d058a0cd47ca82c7013607b4437885886770da41b785f71e5a1bbc425806320590b76002865e858f184c7ca82a4842b025c08440a78bee09ea051ce050b0e394a04ec5c12879025e283854d08f614240028671013a19c4002865f042a025c053805f00e214242a68b3f0145085628484ad095609c406e8106814701c400281ad058e100c816839b0cbe017c28482dd1e2a13ec8e088590dde028c10a42dd80e2001481682c70cbe3fe40e882dd01ba06b41cd805f0a0e001433884ed16d63d6431d849f106215dc36289671f22258204bc005014e14242a68671012e02760d4809d0d51029e03885090031025e32f805f00e23f54338809707364b54a7682c7040e40b41b593550dde029c2448b6a864f0bec17e8e2086430c1c98c42ab9e6a3b341d88e2884e744041524271a0960b7c18b42458492237a10ac2490aed083e2b7865e83e707cc67881831aed0816320865f05b640b2101c29923c107ce0be817b19c907b6774817d02f633420e3d01d1b7d05de0bb8ced112d0426002941081b7403c7af40d7907a20dc06b8e40813b172c8e340978cbe19c435481ad0b9603d480940379b9a05ec6d34005813a05541698097013a055425684ab094600140758f1702e205bc84d808b020d0016338809d02aa00142558097094612b49b08613006e036c357810908f2071c899839c838f043482580210152041a084c6130ce2065c2e982a3020e471423a40db8d62196c3518463054a19c425180db06d6042206dd3bb0baa426c6d6409d812e001430980370ce2027406d841f03da071c039850b0cb6110c76586af03e60f8c93c8d9683e710b43098671066e0ce482e8f2b208211d20e3c6b1012e07b424f80db013a001430980370cb61abc07d81710ce20cdc85586411822071c3c241ed812e036c0b8841f012e036c958809d000a184c01b81ed0d6201cc285865b1d961abc1b8832d20ba42ac507887b0532344a0f6c6b1012e00145a18613013a107c06d92b1006e19c432d86af230a0dc41968337054a05bc855918d01223bec9c98a0f0db621ec2c08d13141a282c7e185251be9036e0f686b10a3607b420f850b02a204dc01b807315ce0014309809d0d621abc04b865b01b6117c1ce93230556184c3578671017a471410380250042024c1078d7d1186124408390d91b0a426c0e386c3204e20e41ab8d8f17ee32a46e282a10b3e21d206dc005013a184c0f686b10d5e107c2858151006e025c32d94eb03e60dc406d90ab042a283a0f6c6b1006e0a9404b81ed000a02740f941ed83da001404e849f1ff2184c35785090cb6025c24980370ce204cc6938445088611e4101801908be02f404a820b2646024c31e820506de0d0a101c42d0c2619c4a75804f05462dac19a85dc83db001404e809703da07ce309839d0d5d07b601b81ed0cb6025c7cd8005013a036422f80bd2646008c10481f3141e0a6413241f3941e237c47288f503f60a746ff41ed8cb6025c7cd809d006e07b47fc836b204e33540f988e683db2d0c0028613013a1abc283865b006e19c4a75804f01b62e7c25b86411e8e10fc19a8f2a81b70dbc1948272813b0014101803700e62b9c15580970d62196c04e92b10d46184c338817114ee4d1428d831508b6118c20f9323040e07b448e80db107a1a5a0f6c881066607b446190d884071ac404b809d25620014231845b078a107c814934502e2124c351851d006e19c4276865b2646349c2848203093e12a422290d908f201ec1058205038e0a9455c42058592426c0048001027a2dfc5ab8c550b3e46da101c6130ce22d0c8c2816f25fe0a946939029268a124c104820f08f201ec7fc843f045a22ac0f882c9048a332434b80d30406336a04ec6a3000a025c01b809d0d6201cc28d8ae70cb60aac23192bf168a237c14e93b6813b001404b803708b6118c10284a90d46147433884ed0cb61ac404e932321b209145a283a725a5091647c88f111ea23cc2f185fb0b32185a102cb43000a118c04b86a3006e19c4284865b0d624ba404e82a502132d1406dc8df11ca23e41ac829d142d025e0848155012e45d406d4109812e1ac428d80970d62001406d854d0c2600dc338810901f6067c1cd82a515ce196ca7582a30e9e08141384109a79e001204bc0db02b200142a68613006e19c420f810902aa128c0758f1729121abc1538371033e05d4011801b1df6025c5cd933b0bbe0ab404391e7064e1d1c7ab87750fd64f1c80191ed125d04263588109000a184c2a680db0ce240140cf839b088653ac151874e82131ac40028b43083e184c2a680db006e19c4802865b01f6067c1cd9185054a05d477d93930db60bdc13840db8212001401b854d2442037406d4109848a04240aa82d3883e142a13fc599122109ce33882f328b24102084c2450d62146c12286b1000a153401b841f0b3a2b9c039865b200a142c155839b02a20dac0d780bb04e2042417890d907aa2ea2138c36b19ae39a41da8e32848b00142a68613006e19c432d9489054e0dac122849f095610b47fc844304e21c640e3827e84e306bc02480bb1096) (ReplayFast.packedGroup 6 0x14141b4836b083a02e487e807b03c60bcc11682bf04110cae0ea81a5001e107405d86b10092212c340866f255a0cac1cf45c983aa152420e41d5801e05e43b781d50f4206bc2e484d502561ac43378b670c3b187432047a183aa003c3b7854b0a92140c26c84d10cde11ec02f861d16d51e1632989328c3b0ca41cf41d5801e1dbc0bc86b30ce2152c9e886a1054e172426a84db02560da41b5932316ce091c78c94011ece18740ea476f835a13640d9474f87fe3b12007c00f27d91c5e0d194f48e27398c8d8900084b7201412d8e468d2f36345298d44801f1404007441d81b253e2007c00f033e068420e93cf0d5e495c2e085cf10f1107600786b30d02140c0cc81a10cde024402480d929f205d422f8b4b09d62fe41df8b8b038a4ab2007c00f0a0210722edc6411ef62c22007c501001d15e633990e2801f176c196800f0a92107c34b806300e210b438983f509a6117438b86710d620f5c07d81e30af218f41794717865a1acc337868102ea1c745fc874e8e2753ac1cf4697801e176c19685490d2d18761da861d19451a5e282841f08f235fc1cf45db801e152420f937b036a3ff409484d521fa176a198c67306622ee432045db81e211e4216807b08ea17342e5864106623d9c11682e125b1003ea7c805f001e152c26b81a30d2e107c8d7919b0bb51a5e339833117723cda2edc8190d2e41dc2c883dd01390f062fb85db08950ce664b8d8719fa350427f8fe70fb9003e20f91af02f2003c7fe83c106710ffe38b83ff1302148c4bb43ff8a4214b44d543c18c3a0f0219ccc971cb633f45a08e4e801f53e4063841f235e05e40cd800f0d8a0ed43898e5b19fa113c727400f865a206420f919b09a60ffc00787191e320ce461093928e330cb41cf4717936a25e429c89a08d8b36446828d4b1cfe39dc3628e7c831f020c0c7471399fa35048b68c991902326c64a86c5881a065234bc20701ae249c801891d124a24c431cc9212836246a0bad37d106619bc8c2808b0f620d840ba461d853a0a641da85731a0917661768197213617142ec9516815309c405446178c7218f40cb45df9bb238941d68e708b93012c0d787fc8a6b14d44da8f7d133d14d629a8f7d103507a617b81e905e1167e36d8209057e0bba0f2c1e5237116768ea861a84ff17842f2890e820709fc4874037806e06040c38d70812f036482e4015820605ec0c08dae800b001404b80150d4e172c73343e38316061c6724015812e001435385cb1eba005492b859d0ce20f8c0f989288b3b001404b80151eba495c0d786a70b961aac1cd867101164e6a2c1c6131199160638983688aef0f4c3fe4015800a025c7ae8015086d142624087b689f7178c7ba94ce89eb034c63943d39fbe4e146c443c7828204ec69742dd8822103475742458282051c6a741039aee061c6e9409b86520da200ac097000a1a9c2e585d10b82422c7ae84030ce214242838fd5048a18fc081919b05ba0b0415e809b02ea00541e384a901be09ec32f858325ae16021e3c005012e3d743538671048a0b7415e8103233618fc7ea85070b96173c2e885c108960f6c81c84f51062160204dd19b0c7e173c2e883d309520f1ca7c801901350f4e2e785d10b82112c466887907a6026e02f809b17510ce619b84fa85bb001404b8f5d2336142418982dc820719c404b80050d4e0914081833889f719c45844339812e001435586710d4e09141948fd506d109162e5918d09f5040e16d865e812f001404b824502aa03ac08191750116141c8d7948702dd0cd64878599146509e684d8170848b025c0028671083e040c8d78445290e184c35482dd02ae142c5a1844723260ce46cb4103800a040c03994f90c26521c5738097055205c43549035065a322c28d93450402283c68f8e5f050a3872084ce471b1a38148038d448207001432f82790a12025c81a841f2582040c084855108f205c4a90902900f608a41228a0f0532408a084c10902060cd2084c1090207001432f82792a42142404b841f0ce215340d1847b23363f443548fd51ff2017c99285cb230a040c8e08577259621640b585818492243c4818915295223f22bbc3310675040e2e5810309f7190424f809c84f3001432f82790943037c8d54279800a025c20f8279282212846d2904e8943001404b841f0cbe09e433884a104ea30e427a87bb093e275c2a844f58cbe4b5c81644b7a3360812250c41f012e001413c8da5282109e632f854d034648ac8cd86a90bee3fcc2e887a104f10f8e8c29122874f4d5c24843939442284c0fd8a32871305ac161802c815f0e4c057433b85b60d9a19acda5012d0b1e3238abc83db4e34481835912e106ee47c88ef11d61e944744097800a025c039841f29f2142ca438613085a055c0aa81bb03d90856052884b04e106ee222867118d2464c8468e811aca229412f81bb1bd61b0a0f6c097083e142c68e8097083e142c03994f908c64afc0028157089a07b4645851b02ee3cd480041ed8ce2167420f850b02aa0854002807329f2521ca088ae703da0b1c0bb94872822416c28d42c7a90e113416341ed885a184c33881ed0be617741958fca858f238414c900084e317dc12f85dc8147028c732425b875638a210ac63d0c762daa0f6c25b06dd025e0028671012e12ac634850904e2197a04bc0970aa200140f684790a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3392029c00f088a12ec10280c7019e034c27a94f919063214226845f087a039c64a805319250816007820f088a141428184bb040a0a7c1708dbf0a0a140c25b429f9aee0f1c22c420599063274643813b01ce081437c86e3053e0a6463f8cc51ed6236c2068c75088e32da170c0e705c20812269cfeb108512de09d829f05320a746ea8d311ed615cc2068cf1088e372a22cc8430da61b7436b802f1b62363410e919f0532368c4698ce5088f117c20e443b89a2026a219c29d25310f8e073820487af4614a4843c193de281a1dfc00f02e71a0c0b943a385321b42044c33901110e261f1948e86fb118c20e433b867625e429d89a086771494297897686730ce44da853d13410ce6292853113550cc60658862863742cc2cf427182d20e2212fc223055108560a48bfe840b04ec43941ef8bc651420f3c1411a55077621790a2839f08a462241c98866235a0ddc601272d065e19b8b7c800704fc0014067883e019a077c5490b2d035e06788748173149445a40a99a3e05f46e7408991de23ec29188f080af43dc0c4818519a1003e02b865b18d631a404480570cb6140c05491af0882003c25d819703d602e46b28e5f1d8e36ac7598ec5078e00c410e84111dd61bcc06980430d7502e621d84611e6e464c138832f067502a602b865b18d2015c32d80a92546466c02b86710cb614142808503040a134424686a7013a1ecc27c40a980ae196c28080a905d231ac5e040a980ae196c63580a9001e141402b865b0a06035c0f58cc11aca397c7638ec5019e050410e8dab0172061c7b5845f081a3ada06bc0570cb6003c054869308c602e66d59071017102a602b865b001e15543a740898112015e0548c6900ae02a463581968153015c2828501015203742ec810f0c2e1acc07792411e3102a602b85010a06171204dc57902e1015e02b93ec811b4e2c72140578a06003c04d80dd235e015c0ba8da525de1aca02bd2410a06026c22391af0876037402b86b30ce2184c04640578152026c00791c500ad02a6281809b235e10ec22380dd0636023423080a90c261aca054c6b1001e0c6c8e285050429023604680a881371404281800f01ae026c0dd85c30aca18f4a8482f30e3a01c40f78fb68377026c06b800f0376026c0078b47230a035c35981e7039205c40b7909b065a024426984f5039d072696e817083770d7c0b8409b8a0207240dd80d680af003c276866f06be1ac412f809b00ae3cda0ddc2c9001e140427684bb068e077435981bb03ce00dc47588ef11f212042f187a114a636441da8d8683cf19c40f541bb8a8e10740dd41dd801e1414280866f0d020d7c35880fb04be026c6448019089607540f38f688137026c68381dc84bf19bc0f5c50528dd03ee33784ed09b2155479b846300af0df41d08b4500ad035e07d831b0a02003c0e49185224214040e480fb09ea035c1b483d70af2135426884d3039f22ec36240d78a0203ec0078681039e10b487e8171268a29dc225832d07ba4de406b8a0e839f1a0428081c901f6140c007847b2336017c0b893450af20d845af81eb077e112a07dc31b001e03ec1b78369047a14040e485f7039e4ab420e41cf8a021acc0e485050976073c2a381ba839f283ca378d0705320ce20ddc51d09b21a8c5a281ba81f70c6c280800f0d0203ec20e80d908ca072404a40fb8d621a0418d800f0a0a14040e480fb039e085604d81dd28de2d120eec8ef11e223ec29185de8137141427683710136015e47788f111f6148c02b41cf885a0c6c276851d09b2118479b85dd065e0e8c5a28f5b00ad03ee2aa83ff0bbe0ffc28284ed06e2015c04dd46f1a0d015e4788a8f11f5003e07d809b001e055c20e845908ca0064822830f04520dbc1b48057047a1e5207dc65b001d026e280800f02ae107c32d809b01ba110421d91af1692235c2a492a301f64df404591891e02097c0e78719036a4dec078802c81f715243b781af09aa136c2e685c88173330472f8a351a3d026e007841f0112196c04d87170172012c0cd84d506623aac6358c690bb502e60da832d01f60f5c173881909f20f0204dc65b0ede02246358c69017206bca3682db013502e632d854909a212da044c65b2089003e00793ec80af48846358c6904e1003e00780570a0214140449273021e008407786b30a964f448c584ea811302e420f91af0876175c02b800f0a0a1e9433892030c264f3c3d8804908be022469481a5042a13ac1b3863f03ba2e2a3d8c61327a2136c23a47a580ae1aca2ebc0570a961aca0e6c3632441015e28080b90882107c21d91af11ae1524340866f001e175c02584d509b604ac35885c90ede022402b802d039a4ab22e4c1a50b9211d42e586408baf02e406e85d9083e46bc2a4800f0bae06ba2ecc155225e0d8c3ea45d7883e46bc2328049087619bc10a92208b9b17342eb84748b930ca4a1c40b98a0202e42e481c902aa44bc08780ef0bb11e8633e8645281917160aa912f021e0bb401484f9020e2a742e285d708951726280866f153a0726a848106838b07240e2822c8657152c35342e19fce210a05cc0b927d9078e09c8f6a83ab0f7420a848d09d502e62e4800f03c606c4094812b09aa0754024841d017602e480290fd169a19bc34086410a063d9c03d822d05c24b6419792ac83c717240ea804906561acc35082a70a06) (ReplayFast.packedGroup 6 0x269c489895b17da3b843d141eba1061e5a07dc007136202a62808007131a001c4b78379134e25142db895a801f001c00792531361003e1a380070a020d3c0078afd15ee2bd45538f552969003e00389b1068e001c280834f0152146c0079449053e4b7476240a9815208844c640a98a3603ec008854901522bdc76240a98a92191476280a906f22b340f5434f800e271a16ec379069e3b845f641eb83d62aaa007d0ef0fbe3ea4767800f0a920b74199caab1f3a299a16ec523040a0eb4731400f85ba003ca5a8aaa85bb191424088b12696194c552429f96722ca457e8b1f15322aec122c37f0b6d088611089a70902091414d89f706f2081214dcac9052f06e44ee4245965606e45024221a206280a0f5c1eb040a314455642058a4608820f5cac901520882008c01115fe2b6457b8ac115ea10948a7862b0a1d00461028245002207541bc848103d62afa122c2050c8a09145628ae5001e43bc30485b50fd909160ea824504422b22102c2051641097e1bc838314a1091624081d5040a0884574862b1f490886777820f8fe22fb2102c1d509022bcc0f5d20521dd07560ea85230a722ba20eacb2b0a422bca007cb21001e2c52054cac901522b4a07dcb3915fa2b4458f9449090218ac28785bd0b663d4c55d40b1816203ec33f4173879215ea07dc5e7121d02a62918ac480232b141c58aaa801f14b45724007800e107c91580112936001c06f841f001e18ec91580110a8e1de45d380090792540c31e85c30a02141428d871d04ce1f54179836e8023001c0079503002220cc152401180120f243598bd90aca159c0088067009e2fc44654095a0a6197a034cd1f1b562a146e7400f800e107c915842d001e19bc034846503b60a92034c007083e48ac2168205001e17cc10792ef0cde01a404a84d108c23cdc04d81db0bba0cbc07d8364812b001c20f922b085a081400785f31a3a037c04a8b3f044e3da403386830a02075451c844a812b018c15440698a9206d2007c205000e107c9158347012a4bbc35980a9001e14741be8b1702e5003e0548007083e48ac04a92ef0d6608141a38069083e48ac97786b3162e10b40f580df001d05ce14884ed02e6281c4fc89db151d003e00786b3052213b4110821b10d60f045d383ab1d0507ae1fd861108e902a6003841f2456025497786b3040a152403481b4812b001c20f922b085a025435981eb05490256003841f2456037c12f8f97052213b404a82450a024a8c1b883470a3636940548220812b1404003841f24561524102842d012a146c0d78465054a31ac0ed4095800e107c915832d0129091678e846525664be2110c00f04360f045038a8f13f1086e2f18f75119101a606f841f009201a2102c007083e48ac26a84d909b60814337864101ea1b5426a866f0c8210b410785f3054a095c1b18361255a2c243b7420f854a0d840f5839e840b001c02580df083e2e9c915820525de541a102c007083e48ac21682a503d60e94003841f245610b426c84db054a07ac26a81a50b9a18720f5c67125461a840ed41738bc619f43f387e90eea1b0430d85590bfa27ea007c5fd0bf62802003c00f02e6001a008d5270cbd001e0078007041e111400480350aca159c25d8011000231bc5d18b8716b61044021813b0d7648d437981b90fb90046003800f088a002401a91f509761e049428c0718de2e1c62b80d316b60b740a0801081b3152c84540c7877610241f540a18dba234a04ad2a3073d014e0ad8508802b14843c3400d8fba003437c4011808e1b1c02e87570ed20282003c00f088a005426d84d9077e083c25d8443087a001c0bc8053018e036404a8c091cc6062c0088d0081b305e46388ec903160044692409585ba0252063c141171207aa04ac21d01a6011c63e919f0d761b1c36b875f0eae02842198cb080a705e462c8eb903163464008c41d01b2119404a40078a06003c22283bf041e10f463e801509b6136428280071a8a32747298e4d1c92050406780470e26107400c844d0416131a003c20f087a136c2828007198a35a475d8eb50282011c204801104160a5c14d80190ae63492008c0d30435001e221843d0afa083c63e800700a60042050c3bb234e0faa029c0f109aa05041228b8900a5004610e80d30022467c36b83b5053a0eb40508ca50d2232ba008c0f109b6135462c801100a751b42bc82db13e100461da8e78800f31f426d8007028209146988b8918fe356c6ae946d10860eec96586d71a6e1d649da4007843a136c16e80d30a0a140c25d8007008e467c35d86d7076a0a6414e8011014232345b08ca528da4b545a4400785ba372c65b8eaf1086035c36b8045000e2dbc3ac8e1700324ed41108df2802b00541df800f00a605e421d8389168e110c20e8465255a0ccc6cb4053801e0efc00a8443087a15f42818445041e141425d8053018e04ec0218d45193a399472687dd019e104437c86970b523dac1648de104263d0c70240c78a06083c28284bb01a611141028cc51ad21f7437a8feb018d081610e80d30276010c222843d040a31fc6ad84110435081610e80d302761f747b586f508223fac65880c7853a0282029cc831b1a2e9414c829d075a15cc6cf8ce5065a067c1eb4015801e0efc0298179002a05ec0c3818319e2107406c837d08ca2ef42218094802b35dc0be801506fa)) (q (ReplayFast.packedGroup 6 0x1b9a258c63d0c7612c203bc077260d160ea9086628afb0ecc1d48e408af700241e48106817f0d2c93d4025817e009498e457387660ec4712453d8a7a05fca6e453d9b920624677452f8a5e379c6b9818d1add14ee0a792e88a731cf471c83a91c8d14c62988db5076236ca298c3b31b8114be0bf817b1b3914260c792092571061675681851b5d13e67f89148887f10fca4a44b781ba42348c9449b9cb6155c72a4499997a155c65c4497871e3e4a21dc43b1d511196328865312a111662f185e5122910ee2ab8ea280d301a42e1868d2a5910ce4d8893f07af4d444aa43d1920e253c49c9351131901a603485f30d190efe158834927b90e263368c48869f17ac625432b86f23eb43f887430d7a3cc2160c311077d0a7e11d802c852f077ca61406980d21acc14b8e9907664fa214bc6b3052d0a6e68e9052852f0a5c762854f08c23e5214bce990a7e0ecc72f84790cc901a614d82970d663afc1d485571d563b1462385530a9e3adc0d181a9035611346d584c500d10a6ea0282978d663a62130c34d12d1097e6ab8e7105a237c2110c00907a204f45e742058a46120424c41d59ada060c67441c9839206140c18d0e8393366c0c48cde80a70024208840918a9003e0e48053001e38f432d85030a022fe400392412a0607520e4c00703920a5c4d841c9801e140c2808bf900a61a0c41985650ad6001c0e48b230cbe073c5ec41c9801e172c195800b00a61404003820506be0722102c00f0b960cac00580531066001c14f41d5801200d42b28c671bca305c20894ff028e000446785a480a7014c2818501001e2fe42e180070a3654b4929854b03aa28e45e141d5801e140428d952d0b961a9c04ac65b248100467ab90b8801f014c0078011012a0d8415241c98712263204ac2970022003c2818095240648aa04ac011001e1414280800709da1acc0ea826106ba146c8298cf91d0237e41688944802300440e48095001d0756152800e812b141435882a506c602520e4c00724a6003c00882a503920da413086710a022a7432d82f3057e0b042a5863f0ef2146c133867116a6037c2c181da839300440078503254648aa054ca5b15f24d245534011869e00440e48363015107260e4834f000e08820e4c00712dd004628080070d66004421d8347000e1acc00884590c8a0d3c14d94a113b10046280800700222bfc57e8ac115ea0d1c0364011800e0d1c0088b21163e2b1432294a1155500462808007068e00442a48007039207541a7825f0409075659c8ad128920de475641c9800e0dc44e28205069d004600881d516722b44578862b27f5003e0078053800e26c2007c00f00a6072435880d9052f001c92941c980a6003c2808007039210ec57a854b24060e6c52d8ad9154e14841bd851b1d51098e7c586bd07ad0726029800f000e072432d92530a96480c1cd82a7154617e42ef8263163e299c5558b1d08660dec0fd86570fce1f947a48739219e4044516835d1519098e33584810a422bc452c8aa515de10cc1bd81fb0abe195c3f394df1e922a24867835d144d0726029800f000e4a8c06c81b90392280c4f689e1203e3d3421941c9839214942978ae4839327b429089e081b30e6c9f5405380a6003c0e480070a02526c56c8ac10d620d1c57a85210876152c06c8a5b1d622a9c57d83051019014e00781c90ce2526c0038263052e147479b82ad0536014c0dc89ec80a70d1c029837706ea273a029c05313c2273c9a5874b289d0a5e358945c84c7526c35883470a960cac9f580d90b8217e41b8829704c6299c5558b1d101a0c1c36882932895098e1a3826306c61194290934b1d621e441828f571d121e8c4ad446594b22a945778a2705261b42131c26305660ac453e42638902197c819830504c611949a58a59154a203457744658cda1e2c3c88f570c5e513c3e88a710cae291a14bcac5157e25b45288aa10cd612049a5855f03f6195c3c694df1e922a0c867836314450726280800703920a5c21dc1b913c50a5e56381c9000e0d1c23290ef0fca1f7c14b89d90876269a232c00708b306e4501443b85663ea4322848127564d2c86689e121fa27fa0e4c501000e26340078007068e13b456384b72546196c87e843b08b2191487787e70fca1f7c7a487ad0eba3bf423284810936125c07e83c9039213e42848a712956291a284c3472032256a27cd2ef06e2184c2a588b9154225b452890cd0c0e195c0fd82ad219e163478c82f314460f7c24781df1c5d11665638ad114ea2c7c55d8b3509020acc80c86d10e8a410c86691cf0c922cc221dcac70876191487787e50fbe3bf422c848109f2142451e8a71148e0ac48664509a54e406453e44f9954242f44b644b7868e271487787df1f523bf42328475a69625f2232cac514ce40645554459958a2a349538a66888f4a9c3a5934a88772b4453a8a9915762cd4183880c88670d1c87743d78cfa348c33d43c78ca62f2a0dac1b5065a06ba036d14f06f2148c5f6862b0fe2143c35e806c87830dd4a2743bf861e01ea07dcf8d0cf61f7c7d48ecf15c1003e2808007001e1acc07d835f077e271a07dc0071362003c35986830cb6001c1a780a90cde269c12e85231e6e396c1da8e7c801f0d3c0078501000e03ec1af83bf931a26c41c4c9a7128a0df6122895a81f7001c07d933513620a7e4b7822186f2) (ReplayFast.packedGroup 6 0x159c4a08943128e48cca858944815b197c033c05b0ad6159c90c80130cb608ac0ab80df00ce03142b38bf11075025600080090ace15a42498501027a525c62a925f0441016e005801300b6196c93c405b82ce002e00483c90016016c51c810680b7002c009809518d2002e1a3801300b6003c32f86830d66002c00289b11336147c4d3400b89da1594056800b000a26c44dc89c50ab21f8481040ad8aca02b42b38fb9136e26bc4cc89c10ab219443219084815b1fc43fb86bd0d8215649f9405b8ace15a4009800f292e196c173800907921594a938bf117b226da009c6630c6a004c0a980ad00b61eea0b3cc07076630d2056c05b002618d4258951f0b861a342ea863d2a3e0d0c92d80090aca2f4c616816718cd016e009925b0aca111405690792a42016c12740ad888a054c174865d0d06414c05641678ae226ec1a6896a802712d417a8b8102ce004c12587ef0942413a125c56520f2092c2c1824e849741e402dc3b30495004e25a8b8105ea016c00982a316d2274406e81670002002401a83c90c7618d42b285670ad64df413b82291ba244f4164921917b61b1c374826c84ef17542e191ab04ed059e00483c90ba6170c0b3844a85cf00241e4863b0c6a159411482e71ba109b60048c5b170646ec5ce4167800215ac02d947104da4df40098247054627445b48c67001200d45aa86c702ce2f4a25ac4450aca1f5425a88330d061fbca9087c7049d092e004856516a22f241258c328f8f0ecc3e347d58b8612d4402868885eb0bd43ea48198aa20e6c2a742f58baa18f425a8833100a0d0c2c187c70fde0bd2402c6830cb902b62ea85c3247202b23f7c0090792170c2b5822926350bd62ea863d0b860bd413b8cd68fdb06a48fd47d598b6319c4628b828f9f454c50c47c7985230cc4628b7a8f8b052488644b5896a146a0b3c70f0eae059a136c26d039d11de23c84771aa11f0e92b92608f7712c48ba47b78276051c5c847b3939627320eac1d502fa05ec66947b1800e00122c7c58f02d600b23d2c6890f2b003c330478794960cf2168cd3d1c420b446ed41158f0e0452089d22328f2044a3c5c3b51c551e1e24381128f033cb41cf4779a8f2146a282c67327c1000e02180028a071414281807a8ed70dfc3298ff523e10b366f18d33059a35223a7d05f25951cf6925912f0cc51b5641986d48e6b08ec5c5471d8a421daa08ad223245e1392089c115022644bc8894719882e11ea38bd47924461c4e9468f4510a51b5611e85f51fe640f42ee46c580e2318a315c1570a150e3e32b86070c5500461c78011289d0a5614a821a83c308ec0f090dc8d5b0c1c14c837b03f60edc39a90108c5f157c15781fb060e0dec994462b83f60dec157830726c918461bd8607219d12462f58f4a8787124436d83c30b2917661198235142117261bc8c4c8b2318441f88590840708d41ba8202837718440dd44fb88fe13ea2d4c62b297e172227dc66d056219348a643c18e8e0f02195c74b0f890736317907682170cac085854d0c2607341538968839b1534a4489b112aa07344d789270532500c36841cd8c261764493410b932a0cac0e6810b0bb625e44d08533136626c42f1839b14de261c2d484fb0c863fe44d644fb924e0a642ff84fa82170cac0e6810b0bb71ac432e45d98bb226ca085c9a1136225a44bc8995021626ca2ecc37517d5172e3e18d948b534f9484990c28b3f0c1c8724433885610a4a34432b8b9626d44ca8651136217f419589270a6a268434a84830b3e1fd44868f4907063b7c0fa89550f8e26bc96285a886570cac4d889b50bfa172c4ca893f0a6a268421986510d2a1fc4241866912aa0abc3e789ad114614643488986886710cc48645cb92d226544da89b106f214d44d084830ca23dbc3f88f8b0fea1dd42d2c5db0a1d0cae19585d9136626d44ca8651136217f429a89a1290642043f889870d7a167c86185a48b3f172c9c3432b936626544da89690b3e243429a832a8b3f25a42ec89b3132a26d429a89a128060de47d693f70fe2261c35e8ee70b3d17664d9893f0c8e26d42ec89948d3b330c65e868319551a5e1838ed28d231fcc3f890d71569199674a8d9909823a6a2c0c5810d1518ce81086790bd6243a317d0752449185e2a690050d5916d60d68463036107362da86170399187632683be8c2f26d44ca86510a3a26c42fe86950fea1dd44d090670bb7249c2d593c68bb34cf44d045d78cb20acc3e845cd86c244b22e5c159282d17261bc8c3f1f4d17167a687d2892f1a747708496839b07342dac0051361165e2998ae8839b07344ca85351342165c27689b50ca20a444d885fd202a1fd43f98f490eee3ec408b81b1035e0dc4055892723c216f4833428d91523a2a0e6c5970b6a2b9c27689b5132a261c4d88535134217f432893f70d2a26cc3fa87f30fe23d243bb8fb1022e06c40d78371039a3ac40ab8018839b02ac2f9866f130e265423f89b10cb615cc34181cd0af610dc956822f124e0a6414641cd839a488449f91950c9a0efc4b445b5936a26544d889a10bfa40543fa87751ff226b42f089b1278e249a2d4c63312f116967fc859fa04226b22cbc9b5132a05644d885fd282e26821a2c63f06890a1e14382891c0115ce2b98e6b076a38d22c6c17d22d912d631d84b500110d165d083448143049c092837b0142))) (q (q (ReplayFast.packedGroup 6 0x188629282b3046a3bb4311852502b63b647c987df0e9219dc3c785ab1f81088e11188388c3b190433044918cce12422d4c5eb208e4b441284517a0ae198a259c4870f75036635880d911e225a425980150d4e422c4d885c112aa26bc14c8689068e1b4206cc6b111e2036408544d186aa4d3c399869a8967152c08544b189a20012242c1071b310f06950830705421dac9768c6c869f0d3411a8be90c42189446083c080b7016c258431d8a9216a428e834f096626c44d6837929621fc43a18f8b0c3a19d418e86230c4a1924242850e863b17842ae94250e7e25e41bc94b10fea19b421287b506f252c43f88f8b130e120428b863906391cfe33a866f0bc215741bc94b10fe21d0c3fa84930b5e0ab4242943b016d18761bc94b10fe21af430e89b3069a533a30ec643136512ce2d48b1506f21474a5887f50a920d3c58985e1294a29921a8c47d0a790d3e4d08351069e26c44bc837929621fc47c584b327f6261a259c66f090e14042d7851909660b8c8c1434fa84a26c44d98979069e178c537890d1dce261a1a8c9b1127e0d4439f94b10fe21dcc30e89868ee719bc28085190c9f224c2b88b8e8c3b120430e86398ca625521a8c37929621fc41a889b28b7f1c9441b45a98a9626d2286c66d0b7d12162de8425063e2b5ca3d8aea847315643cd87990eea3e2c5eb93c6846f17f47de415f82b233820aec6b1221503be49280b7923a00544988927200618e405b891f002a24c4493891d00da24bc337852306f2283c49694b10fe61fc439c874302ba248c243850102be246488a883301de152449584e50c9e045c883891a82bf005449889270a4624741bc94b10fe21d0c036892f12361e8c47e836323e5057600a8931124e148c48e837929621fd43ba87f10bfa01b44979003090619441df89190a3211c48fb40b7802a24c4493891d00da24bc1bc8bf30f1e4d2c49080b723e504162438501112614f427382e3244502de48e80151262249c29184250c120d1c2d4815f02ba0de47d087f10e862fcc3c788071006143c3148631090a0c7c11b86b70dbe236c3b94015a40202dc0829487123e249c49289230f023f5449084ef0029041605b86b10f0102de90080b7279e247c493854b125a1aac996892b123624748018373124a14848cd82071c261ac449787890e3a1f042c381ee816f24944939201020a02dc290891f06e2247448d82b30cda400c49686b1125e0d342f194cf20e61f9428690cd21fa24aa082c54b20fa249a05bc92524020dc42a58179123a246c15989272006201c401892d0d6224bc3c4834d0bc61cdca67867f216e1f7c2de8237047205747d48ed70a1e248423e8629090a214ca3c86b90d6e0f7c3dd8117034a1bb436f871d220e041405b89191a160b8c666484b8bc62af241ec63f094a0bc241cc6db184920de45f81d1271110069e492ef080120ce0ad88e0853f08fc14f45d9894225cc1b9895e8163176415980b08a5f19143218af884db14bc0c6826c852b180414a4831971618f2416c2991e5d206e0ac91368f0324bc491891d2006246ca318924872f0e5ca4c8950800300043c0450580021412402c001239114ee000853a85cb0004172443f800210fa14bc001052d09ae000826a896f000425b409b8002026a2bcc0010af109e6000827883b700040ed47ef8002471a3f0c0011ce51f560008dac8f8f00047934473800211ca235c00108d5095600082548f77000478c431780020c5a3dbc00111151d960008a9c8d2700047ca464180024c9a31ec001213518ee00092ac8c6b000482545dd80024612234c00108d1175600092d68ba7000496445c3800246822d8c001243916be00091ea81eb000407a458f8002472a2bdc0012325065e00081968ae3000479e456b80023dc22b4c0011e6d159e0008f2c8acb00042ee453d80021902267c0010ce640c43499478898f0e2c4ae44b587760faa258c6911e0d01ae1a6806a89430e0c8ef439587160e521d9c765261d0e5e1cb920a80a718c402942f5a422163a177d0bf0fcd01ae0358c4e822b045481740eb81d650b2173d4b512b50a8e00086732136412a148cd1b0316061c66e427791c60d5c47c426d8a5e06046f38d6e849f093c0c6853c849f14f40c0818b19d5092e7b68f990ca62562112c5fd0c1225f2110d44312c5059e00086928023182c008410794764d7a062c0c9233901b61a6806c80a3180402840ad844a2b7204ac66b1e5102160a4888280cf456c02dc5b10b5d014e32a84ce80a30dd47a7403f921a0d2c4b4401381be107c5d3400b892a21b2004c8f9069a239a000c009006a18f42b2856b0026002c02d8067012a0194025803f009a013c02f806100021edc083805300a20bbc89e9501048e53e4571844d098e2d5a028c00b00b6019c04a804d020e013c0298009006a00fc02580010f6e1b1c374805100c20212028c04f009a012c31e85650ace29041798b731136227c450805115aa30646198c1d1709025602d80670c7a002c04a82ef0aca15ac89e80c50af5025600980ad02aa016c59f820b00b649dc0098067225e488c3db8094818b004c056806700b6002c0624107820e087c1098bdc820f30641088bee818b055431e922f05de089c59f40ad815a016c0338a4100162dcc31e82f3018a1ac48e940c580ce016c520800b16e618f417982910aca) (ReplayFast.packedGroup 6 0x39c041817902c208d4038813b02c60dc40a280cb00821c1c38686dd0de602cc1f180790c1a0acc07886590c1a38a49b282eb03ee00cc6f04071839603bc038860d02c607fc6c680e702760dc40a280830196000c0bc90691c5204240c78161046a0ec407886f30e0e06fc088872905160bec10880f7254e1d243c7934b129d044611a8f8b0e864d2c7df92a714f1042609d800302f21c0c38287010dee1c241f18109037e381410086db004e3784088919109e239620e5c1ff1b1a05140018179181241a471482290e061bdc0848e050402072c33084a30a7908a60a2816303fe363411480ef00e2039c1b8808302f2063c0b08235000641a4714860d076209247af87291f161d0c3668fbf254e29ea124c00320d238a417d8249254e24ca124c7490f1e1b344a840f180f20acc08483b11ebe403ca27407182c607fc6c68159015606bc28e80e702760dc40a280ef0106032c0208179150a4524778850909061b8436f86dd0cb21bdc380870702c206fc0788321056638a408483b10612381409180708453056405581ff035e36340738163010605e425d854b07c61bd43808161062a0e7a0ffc14524e6058c0a280cb1cbe124c0d48e6301d205340bc84ab095e396472681310aae103c25d8ef682c705140ac80ab036606b40778e470512381400192170a960804a6585d8828b03bc04181791a8a050407281631b1a0514373887f0dfe398c0b081a929a905160b18d8d1a8a03940a080cb000605e48b993a509260b240ff914904521b740d487cd0e0e398c15581bf0aae39640a28151001e142a0ffcd4502824e9416491730926058c6c680cb02f207fc0df82290352398c22785571ca6396420b8151163508a600187cd04b507fe3848feb1cbe11145e641639a8a03940a0803102b203bc04180cb008202ac0bc8c05022e06b41b881630e0e1c2438686dd0de61bfc37480b307c601e40b0860d0cb213ec15981f7046a277c9b241639a8a03940a080ef0106032c0bc81bf02961b8438180b302c2058c0ff86f50dd245cc22393a483ff03bc11a860d02b202ac08b81ad06e203940a080310106032c020817907c601e432c82b30642048437681f71ebe4d9439483b1249d07de25d844d03ee07e47d986b9080e0f841dc81d787fa394a0a5cd45028205e437586f722e64e941f18079092613bc1648307097639647148157153e142a091c4bb0e2200cc3ec86cb063e13c43a28e590eee300426584091c99042617d807881e3054c001831280f304ec8a540718db63782001c1ff0006351403c80f11cb2052c0388dbf02f2066c0d1819f1b1a398c68084c10aae032c5768eea80eb1c1c0df400381e239640388dbf041601d40bc81ff0336068c0cf8d8d1cc6397c68084c10aae45d425780cb09263934207800281e301e418281d7021201c46df819f1a02032c0d18e6301e2363403c8e5f22c235140bc810b15ce124c2228c9d00fe049c8c383070a4e294a078c0711b7e048c078917a80e31ed403c830502f232740408071028e210c07686d70da61bdc37f825b034a06ac6c68e6301ce498c28f816280e3340464e812300e21634226871883ff01e40ebc30504b5048e72f8445193a394c0238079060a082c03a8147019e10f47268409027a035c2498dbf22ea51ac5738109801e0aaa03cc7b500f1028e73284110882393203cce2900e201e403a8b491c0a01147328c9d014604240918e63034636fc0eb84130822103472c8e4d1ca6135c40341d78416035a0e0cc9d0102378471c824924fa1b5c36987110dfe46b489f41239cca048c2088e4d087a397a091c179041638a4732807100f201d45a48e05008a08a46f08033193a033c0918e59014604241b88fb30d8e1bb43828feb1cbe07046df819b22c236340f18d4483833274714808124fa09242b78d4501ca04848058160821304ec0a4814108c63632051cc9d019e08a46f0803300e201e403a8b491c0a07040228e65041605e472380a31a0204246c681a70332398c6df81231cb20bf40eb814103fd0bf6208840d1c9a394c22f83bd09b64b9a0ebce05008a035a091c1490826155c815410982f2082c038807900ea2d241148de11c0a07040198c9d1c8e028c68080cf1cca04ec17e81091cb24a4c37c81230d3613046df81a11cc5042609d81171c8e32740678e6500e201e403a8b491c0a08a410581d70212124c29c800f0c55075e6f08033008a302442b8e4d08223ecc36386f90e1e1a6c0eb8dbf011e0922231ce5903ff35140fed2851cbd028e0678e05008a399403f828925761b8438d81fd03fe0bf42c280a31b1a00ec72c83e782923c7a1ddc46310ed05166a28407083e106c20b8e591c9a51ac72981450776113c25f83e71a2e1d8241cc4d50ba513e606584f9066120dea7792729067087c5cb480788b641d2092c7070e121bcc37487dd262e04920e3c0cb003234020c0c181038e408c6c68187206a398a0c0c1810cc22cdc60480f4830305e443e815102f2398c0c08fa31b7d200e09d81411b1a16ec6a247b5888a397a167ce7b059e357a3cdc63f17c611740ee478997622e343c0c37102bd1dce3298fec8e7f05dc1968d088e67003c33144fb8106038c38387090dba1bcc37f86e9247a1f740b080ff024a196427d40bf817e30f234dc0e705fa0472139c00f04e5162e30381fb0b15)) (q (ReplayFast.packedGroup 6 0x42c4aa90fd078e25e2091d0fd07fd036606c91f2824326bc301895481b3036435889b481b303641af893f12aa0d844869351136103664b48121121a08cc07c8179068e26c406c89b50bfa3d4c4aa412192d203e4341834708e21ac4085831d127e0ac44d089b506f2044c44989870902193431c85b88213445484f893f06c6243207cc109134223c435889b1136a04841a38683072225a46a680f8824323c419c89b5070a52c43f88f8b0fea1dd44d091f3130e12042d24111874a1732084c9a111e2056435889b1136a0ce41c294b10fe23e2c08491f321ce261a084c17106be03e61b0893f07ae243207bc35f227103c61af93530bea424c9c39029032d03b66e386a31b850376280800481b73f1433c40c5874a424a05fc51d099e279205ac2930b51028608588f0813703a441c8130811f219c080407f85520062022c04520a1006604790ff1cb201fc6df8e5f22c2351420f87b5193a033c00188030302026c71c82ab02ae04940df80a11cc602d425d84c90a4e394c8b68018816b038c08f8a530dea0d54a8c40a1a1fe396404d8181083e01fc6df85390f6a32740018c09077634048b6839d089a0cdc2b48550813743fc72c807f1b7e397c20f80030142003c285849f01350286001807f1b7e43fc72c81571b4a096a047c0b51b19021607c809a80ff1ed4042849321fe39640018c9d011e05542dd8d8d014201fc28540a1a1fe32ea047cc9d21fe396405a8d8d011e107c87f8e59010a124c03f862a811f38a40c08d45193a023c05a8d8d25e201e636b80a10dee01e205ad0ff1cb2000c604858e81431b5c3758307024101fe07390ff1cb2000c40181810976003c08f807f1c71021672f90ff1cb202140c08003095623aa03fc07f0de902166a28e5f088a2ecc64e407f9fd61c0406780be80e353bc47640398dca452200cc0251a01000e0388d0107d2006472c807f1b1a01c468080031b7e068473184c10aae1ed464e80cf02f2394c205808480071ed464e84d30032396403f8d8d00e234040bc86f5000600e4050849d0fba0f8c0708d451b7e3c8c788872d1e1e4882050c07f1b1a000c00c8e5900e2340426084c51cc6394c237925680731bd412d80191cb201fc6c680711a02067c0d58dbf042a398a001c709193a033c00180191cb201fc6c6813b00e234040bc81bf04b6155c0d58e628007327406786f50e12006472c807f1b1a04ec0388d01000605e40df85571cc606840d58dbf1c8e14e403c808106e653b40c8814b0e05006601c80711a02000c00c815502ae096c03f8d8d00e234040cf8dbf1cbe111464e884302961b5a01cc07f1b1a01c4680800302f200640aa81571a8a38a405080391c8e0fa43ee81ab1ca6132473140a19c521bcc38380a1011f033c04740a180fe36340388d0107564504723819f1b7d01fe03f8d4503fa39640388d01034e398c2ab807f1a8a20dc085408f8f6a327203fc0711a02069c73180fd00fe033c64e8441011e3964a35855710b6261a047c00302a2071a03fc07f00e234040a081a71cc606940018179037e096c2ab814f0032396203fc14101fa01c468081a71cc606646df81790e121ba48b9807f1cb251ac2ab8e5f089203b464e407f80e234040018151003101c60388dbf011e01fc6c6819b0a7101fe0508e63011e01c46df807f1cbe45846a280cb000605e41558157016a399421e8e4d0822078c10c82131bc2070c70240b5880e10640ca8e528143023c03880b51b7d023e03f800f00fe01c46df808f1bda3632047c0711b7e01fc72f8179011e398c050916d193a4624062851b00e605d2062c07f1cbe302424f853c814301c46df81a301b6391a047c117021601c46df807f1cbe45846a280ab02f214740da8445193a023c226844f0a4e14b4729899f2116100a047d2eb018a1b8412386eb06ca0b2407f407f80e236fc03f8e63034614e40388dbf1cbe111464e807f1cc6068c723819d1b1a05e412d808f1a8a028421e946a81b7000c226854f002a3f4414482071c0902d60d1853880ff39640a4855706621c247f58e5f0196111464e807f013d02b625d810a814702d42a2407180e207fc6c680e7027605640b1814501de020c0658041000605e460480a30e061c1437b86e307c601e405984bb015a38a40a982eb05be0ba46f0803303ee381499582070cba0e7c837933b0946142a056c44d0976000c18282fb0556381417682011bc200ac8c8840707c2075a051c0710592056405581ff035e14746c680e70276058c1b881450106032c0208179031e058418a80f1037e028c54291491de212ec32c84830dc20acc388839f015a38a415583b106120bb40918de0815b30242b882c900060bac16f82e91bc214f471c834b227e3814103865d09460e9a051c17903fe363409d80cb01de039c0418161046a0c5403882c902b202ac0d7816306e20514226860d01b638a417582e91bc238e41a58319069a03dc1cf86a5015a0f8c32c9365041a028c0e040ad82a605e437d86f50e2a3fac89f80bf1c0a327406e80ac81ef0ba471c82eb1bc20b7c1648d8d01ce0564001817900f21bec37a87151fd644fc05f8e05193a1f0c10082070a96009c78d83a7094a1a2c4ae40db81de183403882c903fe3634073816306e205140bc830507620aac17687ff01ee08d417d80db1f7d03c607781ff1b1a) (q (ReplayFast.packedGroup 6 0x2d453a8ad115762c3c57e8b310cda0acc32c847f0aba19243e88f030e8a28dc23c92a72032029c54c834702e902d60b3802722f2005c90180b515862b045648acf02c652b489540b582ce009c8bc8017015202d45308aa926922c2a05ac1670c2e009c2a69179002e14bc2c88371038e184c338847f032a2ab45238ab3069a13bc11a85e70fc6036c3d08a7d055a03f42168479058202d20cac47f0a5e406a013c017138a185c1b88167002e480c2a68179004e0d340cb819514c22aa4a2990ee832b0dc40ca4197869a2a9c57d8a5b269220343688af9060e0a4c54591cf145506561a6864508fe406c5568a47156e19543f181950a3e2aaa05ac2f105e607443f080b5143d065632290ef0fca1d741c6877722523e7a013c66715422944561896d15822b24586816309de11fc0fd86450c5e2a0c7ae80270cb601cc57382070552382c1da8e00804f07ec70c81970412081c156802726e5059e00b89c52406005c4b7801702ce06549a48ff91371065600b895a82cf005c49640b1856629ac32185e70cfe0654058401782ce005c0d0cbe501dd065611780a7885a068201dc29901dd005e0b38613002e001430b837101de180411a829912ba0acc01d89c1133a164c331865903ea0c149b2403b853245941c34017836a4bbc1b8854d0c26059c33881c7085a43f40e583df07ea029c01d85f7033e159411f829f172a076c3d8850107ba3fdc00b8349147e2a5c53f81911525005e2fb8565045e0c7c3a387ad002e364c14c8a7314da17ec2c44017802e0954135851b279900ee2a686130d4e11e487e80a70412072c0da81e3038e4bbc1b8816724060a94821827f032a0d2c01d836b038a196c281822d206e074452481c1104507161a5815280770fbc2a6847921fa480c01d812900f6054c7fd8366832b284c5198a21066a0652053c1cb07ea153430981b521fa078c21681c7240619c40118027038a075c82180a722f6137c0ed83670f9e054a0edcba90a79054e71a85571c61029e3388613085a075c82181c503960fbc2a68479038e06d425d920302f251e420a80a70a0601ec331831102a60d9c3e78d3b1c5a360471884951c19075e2fb823b0ac9029e0da86130ce210b40e28167014e15343bc40a78a9a184c87e80a6838b0a9412a81db04d6517a053c6a703c6126c33887b10cb638cc0e28e5d069615ec05383348397153430986a708f243f421681c725de059c901867129ae53ac0d284e909d61ec432d85031716067c1529043038a159422181d70395078e5578a69164e064459241d79c660c6c1a583931bfd072e1b387cf1c6506d62a681b5038f012402794ea836b19c430981b5035f10b423c81af0be106d60da816683831c9c3e593c6836b410c0d5892f13824e34368895c835f079411f823b0a062e520d5c3fb20ed05d6a5182c102e906862fb8564833f17dc2b2823f0e69065e8b2938282eb08fc0ba829e832b195c14c90250b163d842d685ca82cf480c0b389708323476c3cf88c6830743f4002866282cf480c0b3893501de167c4a541678ce2059c0c1818f810e16ba0c1c5e3240606020bac5710b8d059e0b385e30a9a480c00281750303258c8e687e70eea03bc2f193c682eb03bc4b2829912ce147c23c881d1ff6198c7fc82a9058225ac730859129c9059e901896882c7147c56241578566194c24b415582b6149478580b90f1e1fa476e414f8bfa179414e92a50f7e186a0a5cd15030636820a2c5bb0faa139201fc519007d04963ba93c701dd0416473933f11c503e60dc8002807f47cc07c85f50a0242b401f866f06ca0b8c2d740f98a0242b48f980f90aaa00fc33785af0ae20b8c0824093812611aa082c88d06ca041423683f508ce0a7c2b240f981f21a8c7ea412185260062084ccfb02fa36da07cc6b121621a1a01fc03f0d6253ba01fc66f0aaa00fc02882c5058603e4341832f0d0a121c280888d20622d640b3856508da139a07cc05105860b142aa84870a0222341d28341048600b41fa851709cd014633785ae807f19bc2d791f300a2090c2aa84350cde00fc23685650d023f52028c2c3058a155446a888d005900fe33781048007000c0508995021603e44b48377007e24fc4aa910f0e6e1d0c4f39114807f03e40289335007e243400180a112d20ddc085899512aa046c15986590f461d147ab87390eee1fe41808305090a04244da936f13610426337945d0cc2147427687b1099a09741a840f980a2442c4868a0f0526016e15280188007000c02894ee8007000c4c380f900a226840448fd700b6279c9ea810880b7000c47880511fae261c4d080f9011226d41af893f12aa19342408653055e016a07cc00311e20144951897901f2261c4d0833b1fae1204212850f0f1a1e447a48f570212442c5078b011219042647889e712d20ddc08440f980a23f52001c9271362014414c8003054a17d488593350f4a25a449f80d9860a4cfa028c6b1136a03e408580ef01b2261c4d8838300a214742a494b112f2418c4d0405181b226c407c810b130e1ac44da80ef0c1619bc4d084810be6048429e848f091a04944b4823500a226bc4aa8969105e3d4c1e3803f12f20a7c795405187063e643fa8f49247e0142092c3830532042c4178b7512aa0f1c4bc8f2b085a26bc2b281fb0d7d04864d0810b01de26d4156863f0242) (ReplayFast.packedGroup 6 0x4440a740f780e223ec07788f1073203dc4758ce111dd03de03888fb01de182c06288e301ee053e46f835505264a8447240f786c247ca044c0710111031647880f711be0d8c03888fb0cd2031447388e50ca60acc8f991cf11d623bc4798649040904162f0943128a2062c77c948d082605242d082a12219031603880f7018a237a07bc24711be03dc03888fb04ba021c2fe88a711c903de46f85f301ee146408288f681ef237c07b814f11d623c4473807111f623bca0d88e4829f01c447d835f23e623c447588ef296e01c447d881b19c103de03888fb0412053c1a3834b11ce47cc47888eb11de52dc0af80f68413179447b414f91ee187c311807111f60a742f981050a3223ac47780890c92420c7d788f30e3e1fc47c5850f0afe16f49d6410580e223ec850814f11cd002633a87d3212a237c47981051dce4124475800921dd041633a88e304ee4312038c20d00e2041447c835904ee002446f9049212623cc35080ef0bce23dc14c82350fce1dd40c5820911d108d6082820d04ee23e41ac88df0012412484a88f2845b0acc18f420d841a237c08288f911ee08a614a80ee84370a742ff821a841b041447c820d0452412447990210fd61d443f387750bce03bc849837111ca23dc0c8829911ea0edc0c58305030623a2114c10511f2238c47b88e50427167c077420d81de239c082821311f101c608288f900e2184c216820d0ad6239c077821397ca23da106c8df125201c4478810511f223bc2a388ed0fa61f7c7d487d70b6616f43f38f490e4a17ac3098209089a2394077837b0526094a104c8f900120d6434988de83b70a6400c407183b601c43c1892883b723c447b81db000a23b4475810509de146c75f41db91ee23c4448851d254623a408288f911ee178c47586451fb623ba082c8f711e21ac444881db09621984077830505320064152815d160a04120edc6b10ce214f415681db0b821a2407783470f620a6407e8019060a0a945e8815d11cd076e35886a901de0e7414c910b00b5006e00d81da833f006c0cf41ff80361e220fec01b053d07de00d883083e7006c17a40138036004a0f5c01b0689079600d8f3283c7006c16041d7803609c20eac01b0f8d072e00d8bb6838f006c5d841c580362ea20e0c01b174106d600d8b9e835f006c5ca419780362e320b6c01b1715043e00d8b7480ff006c5ae407b80362d62032c01b091100b600d802c80c7006c03d40618ce216bc28d405f862e0bc2027c361068501362fe859c809307ac2ac401f8cb615ca00ec6512131006e03f884700360124880883f009220540d7807f108e018402f804f00c60194358884f26de1fcc39c801d1022013400f9077107620a4404404d80be018c1cf82a91f01007600d804d00fe211c030801d03d247cc087404d8092205403f884700c2013c026806306262c14427883f239e165441a883b0b3211544044049902a01244278801107e4dbc025c29d0bca17f43fa87750c35012603f88470d62065c41f401b8036012440e8347035e01fc423806100be018c0328815009620041b18811060e0e7c9ac883b101a03ba025c8150036012440e87a30e8e3d5c7a487f900964d6441d861101dd012e40a884f26de20fa024c1af00fe211c030805f00c601941cd836106be213c40a880110224d4441f401b835e007400d816d0ffa06d402f806500c2018c408804900962054189830703a906d63fe81af00fe211c1af83a100fe211c02580490d6207ca0d7c1af0ffa017c032937b2846056441581b5109e153423d41b58a3a06d440f860926661e3c3fb86950ca620520dac54901de506441341af8092012c0da8b4480ff06bc41f867501de1acc03f41b582f240a20d7c83f26b220ec33a819701de0a640d7881d069a0e8c40a41af80be018c1548049009606bc1cd86a30aed06be02f80490096019402b87fd0c2e11ea0cbc80900ff017c031829900fd06562f5874101dd062e2ff861a82eb14847d241678cae317a0b1c6b101fa00143d88273055503f63588660816b062c0c38cd881630a9450a801881530a4c48940a7a916005a013c675002f480c3098671002e059c01392ef06e202d40538aa1148e2a9c11a834d0c8a43bc3f387df1e923bf418f82ad0f76291c457844d02f210b40cf90fd143e2adc14990890c0e38ea053c0b5004e4bbc1b8861302ce005c901867101fa029c2b680a902c629441a680b0815302a45604163a406005c0b380270c2602d407e80a7212a1f9c7a487e50902190c56392ef06e219c49a488b9085a43f44b68657219a18440b182ad033e14f207ecac514ce2bd4322834d27bd029e05a802725de0dc40b38017240643f40538a5114b629c4159834d0c8a12048a140a78c26153421680b52406009c56392ef06e2059c00b867121fa071c07e852f159e2be459682b3046a120405340fd88f243f421681af0bde0f641528565045e516c07e896d15f6446c51840fd8cae058c1ac829301fa1b44160838f1505058e5118a2b05660d3432284811e0903f60fd835905261ccc6fe40b5a40615343098027158e4bbc0b380170ce229d456888d9157608d415980b5166245e459a81af146e410c1a586d0816b2bf458f848106e219242168a75285e029e303865703f64b3486683df0e564ce2013c167002e480c2a686130ce2071c013859122f2))))) (q (q (q (ReplayFast.packedGroup 6 0x302c618820b044e2f1c02a8c2708260ecc0c840758ac61584098813301c205e435a807480ab00cc2af855d020e046c02a876683bf05e477184931ded076620d80df007906462af855d043e104c2d141378ac2157424a83ce8237136c611804700b2041c20692f6820f15842af84bb09b6308c20683ea80b304ec5c9814116f203a40a38c0b0292309c02c8137167615842af855d242e026c8bd84bb092612b461192ab183d00e6227803881db00a477f40af854a3902001c1d9000626c42f180af12d2046c07780ed002e25e41a789a081db02bc0768009032203bc057896906463d5c3f581d9119226c2076c26103b1028607781d9015e25a44aa80a100060dac06d9349239e26b2050c0a10216046c057896903b206440b8810704c20ddc0764107814226544d08537015e042c0b8819101b625540839434832302bc4f3411b92aa26c44da85fd015e25a40ec865317a9036e057896901de24fc15881d90c8e000c54089b10bc60dd406d40af83b2000c057890d1362430c11440af9362076408d89b50322424c0574191823626d44d881d9015e046c4da89b10bfa255432983711eda1fc435e81d9209247a208dc9551362076408d8371073603bca3b893f20924e1c4d68191135e183c0ef830f0b264d1410041df8ce60d7415e805f0cc5024604883d282370764849893f12aa084c4d84111816e0442057c123127d014e057811b0a820f9402941cf809a241a091d1970fbe3b3c07cd36f0bfa1a3c0ef80ef070643cc091824a809b012c02682370f7e3b3c0e7404d809603e405085e5053a1944294804c81f3012c07c8271133a29141cb42718bca0a743288543009909ae12981d883ff0af40ff404b809603bc2fe826b07064dbc12590fd129909ae077826b048e092434780030d6509ae2f2829d0a5a062c7b990f283bf2544a0a895283b3000c4d94169a28a0762058c0b11379016e02d899a81b3178c290942b240e1f9c3168a8680b7016c1358965133a0d340ef816912a1016e135899f0d62266c077829901b2016a135c99b0bfa259413581f900ca2674484873b12a109ae2fe89651276074c158837906920f044a841f38c261a4a06ccb05127600140ae80fd01b225920efc5e3189d05a64cf8efd20320052034cc6103e501961359049132e4e1c1ae9093057a19cc34780ef074a223c0b4816b133218f4138806503be3bd418b84a500d109c631e83c3218d09ae4b281f9133a31444a841f992ca26540e787f112a21d0c3d1890908e214648e7898313262a544cb41d3927625440e9899d072a03bc2fe829925420d1c8f989830b6e264a0e9c1cf23fa1fc20e7d36f12a106ee10e910c816326ac4e38991129202c40dd86b3039e17dc240856d13d6146c6358e9906d208f42f08a0f139226d430082991eee43442cc93b31301073e1ab89c8837702c40dd89910cde271c2f08973141e26d44af823d053206444e1889d041a2602058c9c70162073c50a82a5122e25240dd899121f6074c2f4856d0aba25cc50789b51386180411881f913024b147a18871061907e63358420839f1acc05841bb9292271c08cc2b112be0d241838bd101dd041624582c50a7902de00e807123e602dc4e380c58d623f5205bc35f06c202dc1cd8329142a252448b895f141e0abc18384d1046226f41c789c30bda19bc2d78e74816f02dc1af8a0f06c200ec15294cb018a041463280dd01f904164a4895f055e0c1c1bd84d11c4226f40e78f68818b08c4053894912be0abc183838f09a2270c4de92c50bda314a05bc35f06c223fc48b80a712020c1c50782a500760dec6328e2080e3007405b80c506c201c45078347007604142f28249023224cc9b794a50fe90466118834726a2254c001852321e61fd439285bf0f4e255a082c5fd11fe4a8448040c580e20d84489894512b624b43298696816f47cc00e407186be06d431e401d931a03140ae8071018a08f42fa8361130a0c544c3868d020a264449c8989104a20844a785fd148643748f88307055e07443f9876b0e721ea40dd8983003a443c8338119085210aca3481f9016d06ee07784bb0bfa253c8f887f30e721cc415783070ed620a40dc898b1c1a06aca2282d8820b264449c88251042253c2fe8a43012a194c8f88bf309061fd43f986c113061dd439c810512ea43f44c58829016d01c6062898500e2424c9c3898706e205644c88c0f08fa18f2062c0c513220f444c281bb1322261c15e826b02b2290c3378c0f08fa3042135c35f057a0cfc1a1822f0ba220b4291837129621fd47a485fd04d6282414581f5143a164c0fd8a2884d7148c02594b0837726240dd80c58d6203120ddc991130a261c135859904e21fd42f08a430eea20b40c580ef120e262c4ba8231037509c6291827084d7148c2f0826b0f7e3b3c138ca43296109ae2fe882d0c31063e49a8965031e258a12dc0a704a706e4004423f8a9608fa124c29d00b508fe0b8803e8477259c4b0901f12c5024e04986ee846b18a4287420da69608268d4818a82bf10cc287414f859e3a4a07bcfc71642147c58840f18d624402062c82d00b5022615883790692189c16b4071a1264cd41cd80f08013022406288f900e223ec00487df1d9e52d447240c581de0314471807111f6022407b88e700230ac41a4801081ef01c447d80ef0c16031447180f702b2) (ReplayFast.packedGroup 6 0x10c06b4033807200a474c84ab1d2a12bc746840f195a033c2498033004a366409d804301be00f42628e9108b6105c1fe81e51d3a0ee4737821f1c0500f601c8cad005e371c04080251b3205ec07383e30dea1c040b0831500b500e60178dc7004a36640148e9909563a542578e8d081e124c09d84bb22220f8a017c0291d3212ac2578e95195a124c01980251b3203aca64800903463a2c1d68e3901be00bc7908e90805300a461b861c806b3a647eb851a806730dc74d80030aae3a643db8e94805330dc3b24025804a00a40504025804a3a6c2ab8e950052054461b87ee8053009474d80291d2a155c00140298a02136c74884d5097600cc01a8e99007201040148409011d00a674e8179083e011c0a88029186e00f4737809b0026355400c821d181a3c3436e8539016606946864041819e0164656403d843e011c014805d076a1da471c83ed01be35e42c38e0e807330dc2c74033986e00c40198d551bde0b94771403582a230dc0a381411cde026c6aa4029889a1974014841d1a1900a60128e9b089a113ca718e90804b031c06480291d2a3a640518025253e1fb46e38e8b153600e40a48b6f1a1a0eb471c822b00c6037c01e8e8d1d3a00d402081930dc201141f38e0f0432070c6f7404185124c847074025818200240dc80248053032461b880502a2032461b80f5025e0a32012c0c9018e032c7488025253e371c54d80410052343404181410159020e0df87070dba0352020c0c9004a4a7c6e38a9b0fda3a2c0638e95029206fc38386dd007234340418bbb257638e4707822b23fe507a01cc1a7001100960658e91019200e40d380248073032c74880d31d2a00e406480c716de485c02040d39cde051c0658e910192031c9608dc701a606fc38386dd0052343406ad149089a538a014c419034e3bfc014929681a74b046e38419019205e40be929701da3432065c0cb01a605e443e40d381aa39bc0698d550282031c0df870b02863a7206ac0cb2582371c0698d5501ca03240638a9b1e7e124c95f40d38192485a065c0c9242e3a5420580470192031c6aa8041253e371c54d921b0592036a020c04101950346123824881973a546aa8031029240ac0bc8a3b05e2036a064c4d90cb9031e06780cb195a457468640c183520a32056d2171aa900e601c91708147103c047c43d1d1900be746921f00863a7474684c5027e10345b8808f1c72103401780c711ba16142c3859b089a383c886924501923432047c40d005e03440dd4059986e034c0658e391a1a48842fb82590c76495a02ace6f028e00c436386e90d761bcc0a88d9901c603fc6cc8e6f028e0aac45483071d1604745b194c8808339bc10f8e9c8073102c2078e91077a3a32005c00b020e307a005c55d0ac2002c61884110799002e00584111861002e01a874d0072309c0058b9300860164020805d00aa2fd404780131815023e10b8211178e3c245ef4041819e010202ac21d186100e63a686f100162e4c01c8b7901c612548e14039807201065a78445185500e63ab870900162e4c02c80cf007230bc0c38557037d00e601a875500722eb43ac86d701d613fc5b240398de6002c5c980430ac615841f180e7042a131435a8c2f184601f4041808116ca2d3c23780d50181002e0838c1f006a158c2b0811b02f200e45bc800b185e069c0d4819d16ca306c5d680410196020c07294690d6e1b7c1ba923c801701540058b3b0aae309c03ac1510fdd0156005811b020e307c2b0855f0aba12ec0958055185e155c613917b0299015601c8b790236041c60f80590aba13640ce84e1184e2eb4611849501ca023a01cc11b02f2041c60f8b3b0ac2157c2ae80e9242e12ec01c8c2f09b2069c0d4819d09ba13846138b6518362eb4611840f0196020c25a87610ea61d5c37083cf17764aec2498bf517be3b8c2e982228073002c2ab8c27250a30aa005c11b00162eb40cd819d183630bc02a8b79242e00e425d80a31845015608d8107183e01d4613840f00b2125409b87570efe02b427b400b820e307c03a8c27081e002c5bc8495026e46948b9400b820e307c03a8c27081e046c02c855f242e12ec0058b65034a306c0708039a42e00e40698bf5082e015201cd2170976041c60f8075184e103c08d8b3b03be16c416f83ab1815002e90b84bb001630bc0838c1f00ea309c207811b02f200d402c8b3b0ac615842ae80410196077c16480391846137c2d882e505be2f1c605821702d1002e0838c1f00ea309c207811b00b2157c0d38b6500162de490b84bb09c2038627e8c230efa1d7c25a40758236041c60f803500b205440c892e5175a038461781a716ca0104065808300e903860a8819125ca2eb490b8b7902620384014811b02f2041c60f80590332308ca718419089a13e45b281a51836318420085d8833301642ae808f09260b4a0c8c107183e15842af855d0976136c0a6cc23081212d492a87608147041c60f84090abe12d43a98793023605e40cc819b16ca306c22780a28237053408d8c26829b05342dd8b79020e307c02c840f092a04dc3ab874d0efe1bc427b917309763cec5d6414d8b762de40838c1f0abe046c613840f0aae125409b8c2f0eaa1d343af86f122e6470c5d680e11e763e0c25d84b51845046e59d858e820f10f461540638456076202ac4bb01be01640a681e500c6)) (q (ReplayFast.packedGroup 6 0x7b489a88c91225028e013802f0a32240c4b989610146016c2e286cc814710943388903092612ec24387bb031e021c1ad8ed506da1f9c005849101dd01ae11983530a4a056c78580b9064a1e3c31287e91435009e0178ff9145e009c48b8903014e01ac00440278146252c28c8003005e3fe4054864301460d4c50d87df1f523bf405c8009004e257a054c9bd12d630540538233001214940ad8f0b27ad028e7fc802f0006028c4de896b014e093400440a3805e000c28c81ed20421f7c77e87a304b625ca017c003005e028c05480ad0182240c2f58ff9016625aa060c0ad0152000c05180c11ff228bc059890e81833fe400180a3015202b42f580b30a46194c060899706b20282060c4870c7a024c323872f137102ce32183950ee502b60548653014600bc3478967121602b428e85351ff2121c28089a30c7a04540b98092815b02b41ac8f12815b17f44d340a9920201344ad40a38a32245402689c4805f000c28c802f1352245405180a917da1fc43a1934112b902a628c802f098d028e28c938c805f0c5428c802f03da0e2c1598653116500be18a8519120200bc0ca40a18ca2120c84187df0cfa169c2d590668127024c4a4893d014224dc00180a312721e1477c40a3814224dc49e80931292251405994f7128d026e04d89470146146405640a3814224dc49e8093129224e49fd89450f1e1fdc07c40a1927a024c4a480030a4602a449d86510906420c3cb80a11de624e2050c093129224f40018523015224ec24180a10ca2420c3ef8519128e425405140b38a320282054c00304a602a405990fd128502ce0498949127a000c2918fb90fe61ce44998653022e02cc159838b060607ec07740b38126252449e80030a463ee43f88f8b0fe61ce4499811702f2202c40786530a4603bc1ca81fb060618c415b82b502be303a054c0030126252449e852321fa250c7dc87f70d8224cc05483df262a13b42ac40a99f721fd43d6816701dd0286001809312921e144a280931292028449a80ad128e24f4291947f01521cba056c94501262524026919511fd02864a280931292026c4a380f9009a1fc447f87430bea1a341a380a081372514001809b0c8a02a632180a31271026e49e80931292148c04d40a181de4064499409b8f0a1cba049c93d002f026c358801701361ac44a38003128a028449c8093127624dc425864301473fe44a040a18136000c049893b0d6225144a386fd126e005e00b86c2813f2264006409b8d86026ca4389368137000c49980ef012624ec29389450bfe027c4a1809b084a24f204fc0ef128a3f441cd893505322f9400c89470536058a04dc3e50f56156a049c00301262514448854b0d85024e0018093126e24f429089450d86152c35889470136178c089860f14de1c4c49c409b8a960a9c49a80ef17ca2512049d2a30d6224f49778371128e005c0048093126a000c07786211265024e00b90fd1286251c0f9886906de020415280ef12664d4c0fd92f4811f154c1364083854a0064040c0ef007602a203ece131c860a1468840798bee024a031c66d0bad0176216843e80b3029c47240558c6e067a023c6730da901163398104808719bc44e40418cae1ab201ec4810d2100e63358204806b01ec391403383920022017c94b12ba0d4c480402981e648a2012c2cd1a05006e0968133091e03cc3dd4013838a006c2d7829702d9003602080391d22105c00680330006004c74a80251b3200a46aa80e3005e00d48e184bb09e21bb483a83fd0eb63a341dc83ca807300cc0098e95004a3664262802f006b00a46aa80251b325324706400d806600940098e951b3200e474884c5089a34340148d55006a53240064039889a00cc68680131d2a00946cc80291aaa038c22d866527c6127474c86f90dc64bac2228cac806b00cc00180131d2a00a46aa80251b3213c420584f31d22383422d93e28067004c74a80030066155c74d403380663a440098e95004a366426290351b8e004c0148d55004a36640bd8e991c1a10f49f840338006004c0148d55004a366401990351d32371c21e817b27e23832019c0131d2a00946cc80291aaa038c09c84bb09de49ac74681010dda1d6c98e83b90ff500c60dc8002805f124c01a40138026371c74c8445195a00a46aa802f09262eca017c41f002601046e380251b3205ec74c8445195a02040148d5505c212ec3158e6f00f2027a009c013097600c4019802f195900ce0128d99005235540718139023e1be43b186f51fd6033c27f809f1a1a01f474c843d1d1a4c04226845f11ba3a42018c0251b3253240c390351d35004e0189035083e0094a64800903463a2c00984930c5622a2009ce8b004a36640148d55024e0be473780130a7100c674c843d1d1a02842228cad1d3600946cc80291aaa038c09c80330062061c748851f0a4e00e424981010dce1b749758d0d08be25da01cc43d1d1a111465680cf083e0b4c3158e9d1cde00a46aa80251b32010c208821f00a900c606780251b32061c20f80291aaa038c09c803100864b1c7068a530de6124c3158e6f06161aec2088e9c8067033c0128d99030e107c0148d5501c604e401884c9258e383437c84930c5639bc4198e9c805300a4017c4451d3100a60148cad1d3212ac2578e951d1a103c0178dc70066006401c821d1d3900e60128d990276) (ReplayFast.packedGroup 6 0x21445fe407f87ea03342a480f1006a02ec00985f50cde04ac0fe8851073e11a40d9403582ba033405d803503ae0b0c1628361047a004c2fa81d500fe09ec3cd915680ff11148ca4035806a02ec8ca82c3058a0d8411e80130bea01fc0ea861500f6072c063844922ad01ee05286ef04fa09ec1139270806b02ec8ca82c3058a0d8411e80cd0bea152403d856701e60d0422e863f09d60694377803481e70b0c162816b006b10f401a403f8cde051401f873c817702ec078c0f1001e176a05dc66f0b5e004c06680930176261432689a70026024c337853d08fa26ac33480f912a61fcc3f8837f060e194c1578739077e27f417f8967134607d40278c4301e502ee00980930cde02ec058853d138e04644b98361009e228c0f080f382d605b205dc0130126000c3378523017617645f980df0f1e08844c689630bfa253c7a9853d0b7a11f428740df8902000c2918bf30b6e2fb43c787f10a1e1d0c2de8cbf129502ee1b0909d003a1e04027c23d009d015600189a7181e271a009c0cd06c619bc011802b00aa10c4217801280574e1c0b581f6804700ac011801280ab01541b1866f21fa0c6c9aa80bb0cc614043b281e881774cd402a865b061e0c440d780bb08ee1bba02ac66f06c611c428c80f5266a1ac407980df0c2a015406585d506c611c48cc844504e903d615f829681bf11c428c80f306c619bc0f4830f0402164c2ca83f907e6004c0f180a501be3fca079c66f00ee170a076c977130225d44a68a9512f503ae119834b0cda17fc14e8fbd0bca1f043a187210f72427c18f93770846109c15d82b9277a210a06bc99b01ae267a074cea70aae3ab2073c0a7138d03964e3896f0b922632071c9730642257a06cc2b303f6181c7b2409f86c60d84049809f12d61fc43a180d881c31ac4123808281bb0e2c9a08ee10f79036e1a3910119ad036695380ee81af013448440d586aa024a069c0451355033e0e7898c819b00c400440cb86c607a2064ced10d3100ee9a5803a818f00b40b68baa80d707b403540c58bce26e2051ca5914e210941f285331966483203ec0a300f903069c083a9075a387a05cc18902fe339a046c08d031a062467f40b385b614f2056c00b0a35017e32d805e800f001c48340a9892602da051c28719ee0a0c67f409f81f226e2048c379120501ae1b5800c80d30da404f406381de12841bd895e80c30af408787868077178c21285ff0a4207bc0c586cd08a611442ac821d019a10343e24037939225c4364895c805f00bc572851f15bd00be29385211605009e12781b30011001e4898007122e009c0308003005e24147fc890f006e0f2401d80c5122900ee48786430aea1c74a5d8102806f241400180270016018c48a86432902212c276906b121100be00389170ce2002c2168613006e17bc1ed802e806f001c48b80a70012000c33880270016243c0318915212a00ec3ef81031f524c8c87e83f107ee24240c18fe50a7605640bb8eff006d018e00380c5122d00ee13f890f122e000c84a85750fce1f7c1e487751f52037483589090fae16cc01d861880c3001c48b8027000614942908009014e2412003c027000e148c00140079ff2243c00389150c86244c58c872e800f002c2f991f3068e3fe448780070c3e0182003c00b004e244c2f991f31ff2001c487855d122647cc2f9866f004e002c00180f90fe601a48508059120607e4241806280d3002c04980690c9e2422034c90f004e120c0484007921e0d1c00380031212521424187f300d201ac0498091812a2402035c90f0aba4284481806380c62402034c9090ca2243c030c6250c96024c8508903159603ba02cc5af05c6224a017c4b70895009e041890b134e17947fc89a3008a26ac35889a9005e190c31987e70eea009c0014045934e0134485402f868e0d648f989a88017146400589a9121617ac01789ab00061f4c3f38775134e009e485829d031606e44bb80a70011002e022802f12be0114017800b062a01a40438673004e245c2d7899f0cb2120c424884d0cd6000c3e987df1f523f943eb8ff9085610a44de864311a21b3c15b81b928d10116034800b062a021c31e804503820a94040808300b20d1c19e81b5107a0e6c351905702de024400440598a32002c013831500d2021c31e847d01de000c030806b046217ac04084a5226a43443f3872504a207441798305226a1fac3a881b9215e01644a6406b922624242f189d304b62412034c027012601a44808213122501a6013809300d23b543f58751060e4f4c077406980d2009c0498ed50fce1dd42f5800312b60a740c5894d03720162034c51906de009c43486b30019009e00580270a3200bc4e4902706de24540499203073601a490893a1138a07c44dd829d1aea0c32013c519122a00bc4e4800b062a021c03089c5133a0a7422c8027240625fc10486cc804f1464813400b8a32009c01789c9001625fc0539026801714640f68519004e245400585e51389002e4b8895d084a03bc306850d06d6002a013c0a3004e000c28c80a9015a01ac48289130bc602cc31181ed21a102ce06c80ee80d714041a9806b0012152c1b582a50102054a056c0a3004e19ac01780032a3a245c4c085eb046610944e385ff226a0bbc86840a9804e000c28c805b090602a43f387df0eea3ea40ba87d70b6624147de897c8153))) (q (q (ReplayFast.packedGroup 6 0xd1c06686510a521a643f88743241a056405b896f046600e67df895a806b00a400180110a52120c3288049000613bc016c0010016033a014c01100020112008c003002226ac01486b11122269a014c011135600a400082a480531a8c000890b024203ba008c011004e0e7c001851f01de056406689c7090600d405b40118906000c28f80010a221e447ab8011004e245c84f8972804f000435880828023004400fc39b0199004624180ef00aa120c001851f0a221e343ba84bb0002180404082a50022007400f80131f7a245a00fc0011032002c72d401180020a9404084830006147c288878d1e921c9425d84ef004e0cb400888191cae17cc00f8688804f000415280811b7636e4002891701a21a0c32d85308023113400184ef0a3e0cb419b80110027029c06640118c02000404082a5000619bc48b81b901a21ebc118800922da4ddc0d180d500be395a000c013005200040ac801106c2009c00180ef005a00e48f9801d09de11fc02a8ec3047226aa01cc02900c500b64cf899b00ca074a013c013005214d2008c029002614d4009800102e2042c0ac802900b603bc52b8011004e120c6078fe50656257a013c9ab02ae254a008c9730fb6259a000c029004e0e7c02e8003000200a400985350022153c07790f30fe61ce42a9823d009e02dc02182ad08ca193401c89a51052254a000c029002600442a7802700ba0b242fa866f007a1a3403c8519085a02c41cf800103c2013c162846d0c7e0774016403d8052004c2a9854f06c2039c04480ee80230174164801122161604009805b008e000c06d8073005214d41238ec11ace374c0de84ef22e61bb436c927b088a1a72008c02706e2000c014801300ba14d40238011009e0ab4033866908ca1a6401e80b7019900f63f8803d1326254c277847f18ba51f2033c011009e0b141b091bf232a08f403980030052004c02e82c90a6a011c2fa899f019a02a405b80b100f613bc86e802d029e0f543a74011804e0dc403980030052004c02e8535008e016c0338349002213bc74986831d79004602e804700e6009c00181bd002600a429a82470022264403f8dcd097211046b084991f9a45ca03fc0290a322642008c37100ce004c0148535002203ba033c01300b600a44b389730906025406f896b12c60f6c28c84b8804f01cc001802900ba011c2e6807f004e023c009805b000600a429a83e9013e10ec7528d571d3e1a0c26184bd1d0e0d2416a82cb12ce019c4b9409f80521762047c5d901d101fe2e6805d00fe045c077801300b600a429a8a5701760224328869900221fcc39c91071295022614c802901c501fe01480130a9e154c2e6805d0a6a17d433781ad015611ac077822f14ae02ec14c91e10e523d243a187f5254e43cc4b9407380e617d4346805d0592146439e407380ba0b249118029002617d403985530a9e118422b80010b6901ce1b080cd00ba0b2491180730361017602e809280e700a41cf405d80ba011c331405d80264e1c014866f100a01742a9854f073e16d202ec029073e06c40148013011e0022023c07f0cb6011c02e809308e212ac065405d80ba0744009807306c2016c01480a5013e188c24189ab12ce02241838952813f01cc1b0804701823fe404f40c18026016c052809507124f9c0774095800600a44b38973012a252a052c0290ca23b6a04fc029013e26f202ec07306c201fc33782c90faa196c01480ef14ae02ec02e8299073e0b4202ec07f00e61a0c33780130052099c12b80a50a9e01744eb40bb802600a429a80ba814b01cc014836101de295c03f866f05921f5432d80130a6a0e7c12f4073805201cc03f865b008e17d434684a901de295c912866f093e14f416487d5014a03b41139180814b00a403f865b00e60e7c03ac0c107620eac3c54073808e124c0148110808f004c0398ae7055201fc32d866f0eca032c0498013005214d402385732476177a023c0130cde1d942fa8029008e1a348ca805b068e039401480130a9e154c03f865b0cde03bc2ec8075073e0a640d6847305a1011e164801315ce01fc32d8683014a011c8df8f8108924bf2052c0ef002600a429a80a50177271c008896e814b03bc01482990bb20e7c71583b1018101fe0148013266a442c06d809300b601fc0398ae7055203940ed80ee80ff4cd488585190b0100a607780130052001407e830500062c1404986b1112214747ea815d00b64cfc4b38963090600d6277823880531ac47ea8b050126057400189a712de26340dc8009290e25f422380ee802701fc05280f1018e2fec33180f3017600a401a80131c2219bc428807f019a1b14a7840f381e200d41cf40c7805203c401a8013019a02ec337885100fe18fc273839f083a1dba014c0f1006a004c06685d9014a01fc04980bb025604a491181a909b2069c01492d9018e03bc63282d1076a204a063d0530cc5029607880350026033404980bb0c7e044c05280c681db0e7c01240a581da02ec07880350026029406640ed87be004c06680f100fe00d404980bb02564b6407991b90bb20ffc00180b1044a3e9c3fa87f10ee23e2c3a1823b197e03b42de845081e7004c0898519112501fe00980cd0a92044c0788035012602ec31f807f018f138c275800f0256440496c85d9073e196c012407f802603c40668549006a02ec03f80a58cde) (ReplayFast.packedGroup 6 0x8e9548aa30d5e173c2e080310896008c389800500a62762018c445235e141c25c4023801205e453b8171168e008c9548aa30bba05bc045802b0e2610143898179209a124c21e919900ee466c63e84f5011a44240f38cc700ce0a4420783c504de198c10e8313221a3f8409e82c90a5646dc65a402b894a01dc151402380c205e40b880bf115a221c0c2400780160d5c04d8031001203bc027839b00b2412400389ab12a6268ca738f9c800f002c1ab809b0062002402c802320920d1c027839b069a021c003834302b200ac4cf89bd00063f947a690948057002c1ab809b0062002402c8023009e0d1c1a68087000e0d0c0ac837108ca0112011c023005501661a3800b06ae026c018800906b2013c1cd834d010e001c1a1815906e203bc339890b1202245c32993f528321fc448485150b5e241a003c0310012002c1ac83570136013c1cd823d0482090c485891703ee24249fb8006809f424c00082a50af901163ce8002806f3e2c35e947502e900462f185e10079002e0058061002a004402e8f7900ca03bc0238299008a018c053804900aa10940758321006e0164027809280cb005413540378aba178440b400b800600540058047112200dc02dc0050cb900de00a854b04d5002e0088065002a000c0208011006e002c02383790ca214a434c87f5239e00f42f08124809f473c01e4037802a015400a8041002209ac02d804701f21fd47a4804f0cc203bc1cf803704060564055876e809f0054020801106f209ac0bc82b300b6011c2fe82c9060a1dac529839f1882356416f85af0c81005600a80028073178c0624015802a0684008401592b6004400a801100720024053897d134e1484077834d20320d3c9ef87490f1e348a01cc011069a05544d34015938e01b44d340139216086c4bb401180060044040801312e50046027896f0bc60604040897312de013c2f1896112ce004431186470c864344049896b1dce00e2008c01100290206040896712de02247fc896a8113013c291864302ca1cba040c04f12c605940db407fa4a623c203dc0a314c101c603889ec80a700244be89bf1336014c077407981720422039c08d093623c201ac0350f6501c65818a6715ca014c58e40238ce60d74011406b86ba024a029c1fb0c0e014a007c00f0cb901a629f8005005f00bc58a8597160d019e05a814a800300040564037800200da032c00100d1018e000884080c30004359405f8002298a02ec00113510166000891480ab00044ae405180022672027c00112e10136000898e809700044e04049800225fa023c0011389011600088448087000428d40418002272201fc001166900f600089ba8037006c977806f018500e600081ec806b1cfc0e4401d84f20432008d42b0fce1dd43b885e30a42481c140862d1181002e03580018022002c000891280230074358801d0022000c44880298a960332008c00b00220004484401d80160044000890900160004485800300160004003801d00160004014809117da240c291848117e61e3c28785bd269624142d987f30e721fd47a489010ca6506c7a98649121e06ac48880d901dd00a6005800112020914049835f03fd00760058001122d002e01a80290022000433780030016260c4c2801d12c62644358949b1fae25d41b287950a4202cc4a7847d0f461d2c7d2400b81c2002c01a8029002200044cf8039007e25ca01cc00b00020c541b291f2801700d400880010cde00e44cf800b00b247ca01cc0110086000c24384b30c7a097411f8fe2806b010401e80450126000c3478039006900f6022803d008200a4000803f801647cc24388930af202dc01f40458d1e004400080d6808300f400880410087016c1af91f28083013412e8051007b000c0148001130a0074291896326d603744a74029807a000c01486b1006a004400080d7019a0104025852312de0d2c06e895a808305e44e389730bca0a74119834b041a17644af822d0e8e1c947a4937722da080c077403d807a004401480010d62035c01a8003019a17cc337804106be0af485081c700c207fc50a810f032e271c0cd85e509d2083421c898108ba1592020c0110052000435880d7006a000c249809301aa010c4e380b112be179414e820d130238240778041138500f6008802900021ac406b80350006124c337800f0eca196c0f48093007a010e025837c807b004401480010d62035c33784930eca003c32d81e901aa024c4e3895f053a0c1c1528e1e8073012c16e896e806b0004069402d86fe2aa2008c0290d62018c00840278f921142008c0010022009c069401180521ac40018011000200d401c84ef005a02bc0008080807300d432880030a3e2fcc3bd801100023ec408b8039000e033c8f983470102013434c87f51e920004064830501de0a943059009064e256a01cc6510006147c34c87f51e922fcc3c78011000233843eb8159019a16f40d680ef010243c201ac029002200044e38917053a00d41528e411c7e1a0c32d8074806b000448b89c7053a000c00884ed09de264400585831c8100a600080828023000c00880010052244c761800680530044014848300061944294803509de012201ac0350022000c2f9868d068e194429486990fe21d0c01e8039065a01c201cc5bd009a00e44b7403d8022000c0148bf30f1e013401a85f30d1a)) (q (ReplayFast.packedGroup 5 0xa6c16280070d3e026412a800907020062003d2a92331000600a8299000a19cc003800100261a8c02b8d6b0bba50b2009c001000e05e4132809707a500060038179000a19cc00b80130d42163c001849b087215ac000401382f2004c0464017800a1a8c0038179002601e479d8fa325de01da009c01b026604d40378020800f005c0668015014e0e6c001801f212618f423e85e300023904003801306f643444a6401f814e005404985e3232e1f9c3ba818b0b3e253200bc0090736001400a80170cb61ec403a401780060e6c05380150c0219cc02a837b1c7e012402e8521084a390c03b854b00a213bc0268ff90fde00446c193c7098a009a002c01f000900568708017019a008c01680a7002a121c2a593db0c7a183c38b4015802a011a011c9a7006a011c011898715fe148c553802504c61fc47ce8a5a8047005c0668023138e121c31e85010006121c4d38047000e00ac03680fb23b22afa011c017019a271c04985010052121c01180468053269c02385a70b56179c01b80390076001c29190c504c61f7c3f88fa9046a1a52011c6470006269c02385231f1e19dc3ef8ecf1f7226fc8ec897c802f01fc023810b0016008c1cd89a7014e00bc003802d006219f43ef8fa9005205640f5863d134e011c00b899b058e25f2018c0230736029c01f90931ff200c201fc0471ff228ba016c0351319008e4e3810b134e03dc0238023000e0282011c10b134e03dc023802d004500ee01a8aff1ff22cca01cc03515163fe45484037808e179c7fc8b22806b011c0038035019a011c00186450cf61f7c7d480a708ea269a01ac0470c8a19ec3ef8ecf000600d417389c6806b271c29183328063011c01c809b1336000c4be8647134e2af402340298a2634d42128ade804b001c0234019804a0bdc04940058d52184c00291990031001600280290d52184c1d780050052266c00280290532017c52f88851112178c0038a5d006e23243b687990f8200c43ef40058cba3f4401486a90c26100c00284ed007600d401f804507ca3a8430293a8808b2a941bd8e14807f42cc32f403b8d52184c7e880290cba0014577803f0006001c21b8b1d007e274c2f38ff9165900d6014805b0d52184c7e88a7114b2299c87f860480633ea401d402980521aaa010c02101790036003800c8057001c291826300da1fc4a744023800e098c107401da5521abc011828f0056007404e402b805605c200ed2a900ee008c33885dd094e0072011c6af255241342fc85d115460564389919900ee466c011843d00620014034820713b201f403d807080631c4c884904d1f5601cc3318171067a0d1c189835d0069) (q (ReplayFast.packedGroup 3 0xc0058001000a020c11e80ef0ce6010407c82990fea1dd42fb800700963cac0e680490022062a003c00b0002010407c87f30e720154002808301de223c414803d2092024a001c005001e000c002800c8007001c02e80410006148c00280f90fe23e2ca77804d00864d2c0668ec50a920122004c12300d60032002c0050015001e000800a800b0184000c0ef00020a9400393870536001400a8009225a1ec433140078002001c0539198800f0004002800700131a8415286932331001e000800526120a940038d1d04d200247d1801d008600ca004c69f0a0a021404c4007800234740028673054a424c31a823d067a) (ReplayFast.packedGroup 1 0xa80050016000407780830006001c4af800d0b3e01aa003c0030016001400480828007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32252 : (runProg 6 (evenMask 217) (s32252,get4 s32252 0) p32252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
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
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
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
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h104 h109 h112 h116 h120 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32252 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3980 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z5050,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1815,(R Z6478 u46 46),Z1815,Z1815⟩,⟨(R u53 Z2810 53),Z7575,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4210 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1132,(R Z5333 u112 112),Z1132,Z1132⟩,⟨(R u57 Z2089 57),Z6752,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3199,(R (R Z7729 u46 46) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4753 u14 14) u78 78) u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1364,(R (R Z5789 u109 109) u112 112),Z1364,Z1364⟩,⟨(R u124 Z2271 124),(R Z6981 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3443⟩,⟨⟨(R u16 Z709 16),(R (R Z4858 u14 14) u78 78),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u32 Z1561 32),Z6150,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7228,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4009 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z5100 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6538,Z1871,Z1871⟩,⟨(R u57 Z2916 57),Z7634,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4296,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u32 Z1202 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2164,Z6830,Z2164,Z2164⟩,⟨Z3246,(R Z7781 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z517,(R (R (R Z4774 u14 14) u78 78) u87 87),Z517,Z517⟩,⟨Z1470,(R (R Z5834 u109 109) u120 120),Z1470,Z1470⟩,⟨Z2403,(R Z7034 u116 116),Z2403,Z2403⟩,Z3528⟩,⟨⟨Z746,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z746,Z746⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6226 u116 116),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2679,Z7269,Z2679,Z2679⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4041 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5207 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6600 u64 64),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7656 u46 46),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4606 u120 120),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1271 121),(R Z5547 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R (R Z6880 u46 46) u64 64),Z2196,Z2196⟩,⟨Z3337,(R Z7847 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4793 u14 14) u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1497,Z5958,Z1497,Z1497⟩,⟨Z2419,(R Z7114 u46 46),Z2419,Z2419⟩,Z3589⟩,⟨⟨(R u1 Z814 1),(R (R Z4896 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z6350,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),Z7343,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4092 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R (R Z5281 u87 87) u120 120),Z1113,Z1113⟩,⟨(R u104 Z2011 104),(R Z6682 u116 116),(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7685 u116 116),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z387,(R (R (R Z4734 u14 14) u78 78) u87 87),Z387,Z387⟩,⟨Z1319,Z5724,Z1319,Z1319⟩,⟨Z2233,Z6914,Z2233,Z2233⟩,Z3385⟩,⟨⟨(R Z620 u14 14),(R (R Z4815 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1535,(R Z6028 u64 64),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7167 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3644⟩,⟨⟨Z897,(R Z5008 u120 120),Z897,Z897⟩,⟨Z1770,Z6410,Z1770,Z1770⟩,⟨(R u53 Z2754 53),(R Z7511 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3984 u14 14) u78 78) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5063 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u4 Z1822 4),(R Z6492 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2820 53),Z7579,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4219 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R Z5369 u120 120),Z1146,Z1146⟩,⟨(R u121 Z2117 121),(R Z6805 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3206 u122 122),(R Z7739 u116 116),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z476,(R (R Z4759 u14 14) u78 78),Z476,Z476⟩,⟨(R u32 Z1399 32),(R Z5801 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2284 124),(R Z6997 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3470⟩,⟨⟨(R u16 Z713 16),(R (R Z4862 u14 14) u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1565,(R Z6168 u64 64),Z1565,Z1565⟩,⟨Z2634,Z7235,Z2634,Z2634⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z5152,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),Z6550,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2921 57),(R Z7642 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4342 u91 91) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z5477 u91 91) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2173,(R Z6844 u46 46),Z2173,Z2173⟩,⟨(R Z3259 u123 123),(R Z7791 u46 46),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z526,(R (R (R Z4778 u14 14) u78 78) u87 87),Z526,Z526⟩,⟨Z1474,(R (R Z5848 u112 112) u120 120),Z1474,Z1474⟩,⟨Z2407,Z7044,Z2407,Z2407⟩,Z3538⟩,⟨⟨Z750,(R (R (R Z4881 u14 14) u78 78) u109 109),Z750,Z750⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6242,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u53 Z2722 53),(R (R Z7288 u46 46) u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4045 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R (R Z5220 u87 87) u91 91),Z1087,Z1087⟩,⟨(R u102 Z1968 102),Z6618,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2954 57),Z7660,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4674,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R (R Z5568 u112 112) u120 120),Z1288,Z1288⟩,⟨Z2207,Z6889,Z2207,Z2207⟩,⟨Z3352,(R (R Z7852 u64 64) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4798 u14 14) u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u32 Z1501 32),Z5978,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2445,Z7119,Z2445,Z2445⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R (R Z4903 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6362,Z1712,Z1712⟩,⟨(R u117 Z2741 117),Z7367,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4114,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R (R Z5296 u87 87) u112 112),Z1117,Z1117⟩,⟨Z2016,(R (R Z6698 u46 46) u64 64),Z2016,Z2016⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7693 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4740 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,(R (R Z5734 u112 112) u120 120),Z1326,Z1326⟩,⟨(R Z2240 u123 123),Z6921,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3413⟩,⟨⟨Z637,(R (R (R Z4819 u14 14) u78 78) u112 112),Z637,Z637⟩,⟨(R (R Z1549 u78 78) u96 96),Z6070,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7172 u64 64) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3651⟩,⟨⟨Z908,Z5028,Z908,Z908⟩,⟨Z1788,Z6430,Z1788,Z1788⟩,⟨(R u53 Z2760 53),Z7522,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3988 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R (R Z5069 u87 87) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6502,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2844 117),(R Z7601 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4235 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R Z5404 u120 120),Z1182,Z1182⟩,⟨(R Z2131 u109 109),Z6819,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3230,(R Z7753 u64 64),Z3230,Z3230⟩⟩,⟨⟨Z490,(R (R Z4763 u14 14) u78 78),Z490,Z490⟩,⟨(R u124 Z1436 124),(R Z5813 u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2318 u46 46),Z7006,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3491⟩,⟨⟨Z717,(R (R Z4867 u14 14) u78 78),Z717,Z717⟩,⟨Z1569,Z6190,Z1569,Z1569⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7244 u46 46),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4026 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5183 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6561 u116 116),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u57 Z2928 57),Z7647,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z302,(R Z4362 u91 91),Z302,Z302⟩,⟨(R u57 Z1242 57),(R Z5494 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u122 122),(R Z6862 u64 64),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u124 Z3291 124),(R Z7812 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4783 u14 14) u78 78) u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1479,(R Z5858 u120 120),Z1479,Z1479⟩,⟨Z2411,(R Z7067 u64 64),Z2411,Z2411⟩,Z3566⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6258,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u53 Z2727 53),(R (R Z7292 u64 64) u116 116),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4050,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1098,(R (R Z5231 u87 87) u120 120),Z1098,Z1098⟩,⟨(R Z1998 u40 40),(R Z6638 u46 46),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z3011 57),(R Z7671 u116 116),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4686,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z5582 u120 120),Z1302,Z1302⟩,⟨Z2216,Z6905,Z2216,Z2216⟩,Z3359⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨(R (R Z2449 u109 109) u112 112),Z7128,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3619⟩,⟨⟨Z864,(R Z4936 u87 87),Z864,Z864⟩,⟨(R Z1738 u38 38),Z6382,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u117 Z2745 117),(R Z7395 u116 116),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4130 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,(R (R Z5303 u87 87) u120 120),Z1121,Z1121⟩,⟨Z2022,(R (R Z6712 u64 64) u116 116),Z2022,Z2022⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7702,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u122 122),(R Z5748 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2247,(R Z6931 u64 64),Z2247,Z2247⟩,Z3420⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4824 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1553,(R Z6100 u64 64),Z1553,Z1553⟩,⟨Z2576,(R Z7184 u46 46),Z2576,Z2576⟩,Z3684⟩,⟨⟨Z915,(R Z5035 u109 109),Z915,Z915⟩,⟨Z1797,(R Z6446 u64 64),Z1797,Z1797⟩,⟨(R u117 Z2786 117),Z7536,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3994 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z5086,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R Z6526 u116 116),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2881 u64 64),Z7624,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4252 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),(R Z5413 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2158 u46 46),Z6826,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3234 u64 64),(R (R Z7765 u46 46) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z509,(R (R (R Z4768 u14 14) u78 78) u87 87),Z509,Z509⟩,⟨Z1453,(R (R Z5822 u109 109) u112 112),Z1453,Z1453⟩,⟨(R u102 Z2391 102),(R Z7021 u64 64),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3500⟩,⟨⟨Z742,(R (R Z4871 u14 14) u78 78),Z742,Z742⟩,⟨Z1573,Z6206,Z1573,Z1573⟩,⟨Z2667,(R Z7256 u64 64),Z2667,Z2667⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4031 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5189 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6570,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u121 Z2941 121),(R Z7651 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z316,(R Z4408 u120 120),Z316,Z316⟩,⟨(R u57 Z1253 57),(R Z5502 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2188 u122 122),(R Z6874 u46 46),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3323,(R Z7831 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4789 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,(R Z5871 u120 120),Z1487,Z1487⟩,⟨Z2415,Z7107,Z2415,Z2415⟩,Z3575⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1659,(R Z6278 u46 46),Z1659,Z1659⟩,⟨(R u53 Z2732 53),Z7338,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4064 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R (R Z5264 u87 87) u120 120),Z1105,Z1105⟩,⟨(R u104 Z2007 104),(R Z6652 u64 64),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z3015 57),(R Z7681 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4716 u120 120),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1312,(R Z5713 u120 120),Z1312,Z1312⟩,⟨Z2222,Z6909,Z2222,Z2222⟩,Z3376⟩,⟨⟨Z599,(R (R (R Z4808 u14 14) u78 78) u91 91),Z599,Z599⟩,⟨(R u32 Z1515 32),Z6010,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7144 u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3635⟩,⟨⟨Z888,(R (R Z4962 u91 91) u120 120),Z888,Z888⟩,⟨(R u102 Z1750 102),(R Z6398 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2750 117),Z7502,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4182,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R Z5317 u91 91),Z1125,Z1125⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6736,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3180 u64 64),(R Z7717 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4749 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,(R Z5775 u120 120),Z1347,Z1347⟩,⟨(R Z2265 u60 60),Z6972,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3427⟩,⟨⟨Z705,(R (R (R Z4852 u14 14) u78 78) u112 112),Z705,Z705⟩,⟨(R u32 Z1557 32),Z6129,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2583,Z7204,Z2583,Z2583⟩,Z3721⟩,⟨⟨Z928,(R Z5040 u112 112),Z928,Z928⟩,⟨Z1805,Z6456,Z1805,Z1805⟩,⟨Z2806,(R (R Z7563 u46 46) u64 64),Z2806,Z2806⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3981 u14 14) u78 78) u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u87 87),(R Z5052 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1816,(R Z6486 u116 116),Z1816,Z1816⟩,⟨(R u53 Z2817 53),(R Z7576 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4214 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R Z5336 u120 120),Z1134,Z1134⟩,⟨(R u57 Z2095 57),(R Z6763 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3200,(R Z7731 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z464,(R (R Z4754 u14 14) u78 78),Z464,Z464⟩,⟨Z1367,(R (R Z5792 u109 109) u120 120),Z1367,Z1367⟩,⟨(R u124 Z2276 124),Z6983,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3445⟩,⟨⟨(R u16 Z710 16),(R (R Z4859 u14 14) u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1562 32),(R Z6154 u46 46),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2611 u122 122),Z7229,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4010 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z5111 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1883 53),Z6541,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2917 57),(R Z7639 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u102 Z258 102),(R Z4298 u120 120),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5430 u91 91),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2166,(R Z6835 u46 46),Z2166,Z2166⟩,⟨Z3247,(R Z7787 u46 46),Z3247,Z3247⟩⟩,⟨⟨Z518,(R (R (R Z4775 u14 14) u78 78) u87 87),Z518,Z518⟩,⟨Z1471,(R (R Z5839 u112 112) u120 120),Z1471,Z1471⟩,⟨Z2404,(R Z7035 u64 64),Z2404,Z2404⟩,Z3530⟩,⟨⟨Z747,(R (R (R Z4877 u14 14) u78 78) u109 109),Z747,Z747⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z6230 u64 64),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R Z2690 u60 60),(R Z7277 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4042 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5212 u87 87) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6602,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u57 Z2951 57),Z7657,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z332 u87 87),(R (R Z4634 u109 109) u120 120),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1279 121),(R Z5555 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2197,(R Z6882 u64 64),Z2197,Z2197⟩,⟨Z3339,(R (R Z7849 u46 46) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4794 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1498,Z5962,Z1498,Z1498⟩,⟨Z2420,Z7115,Z2420,Z2420⟩,Z3591⟩,⟨⟨(R u65 Z840 65),(R (R Z4897 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6354,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),Z7353,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4094 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z5283 u87 87),Z1114,Z1114⟩,⟨(R u104 Z2012 104),(R Z6686 u64 64),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R Z7686 u64 64),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4735 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,(R (R Z5725 u109 109) u112 112),Z1320,Z1320⟩,⟨(R Z2236 u123 123),(R Z6915 u116 116),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3386⟩,⟨⟨(R Z621 u14 14),(R (R Z4816 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1544,Z6058,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7168 u46 46) u116 116),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3645⟩,⟨⟨Z901,(R Z5017 u120 120),Z901,Z901⟩,⟨Z1773,Z6414,Z1773,Z1773⟩,⟨(R u53 Z2755 53),Z7513,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3985 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R Z5065 u87 87) u109 109),Z970,Z970⟩,⟨(R u4 Z1827 4),Z6493,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),Z7585,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4222 u87 87) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R Z5378 u120 120),Z1151,Z1151⟩,⟨(R u121 Z2119 121),(R Z6814 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3207 u122 122),(R Z7740 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z482,(R (R (R Z4760 u14 14) u78 78) u109 109),Z482,Z482⟩,⟨(R u32 Z1405 32),(R Z5803 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2290 u112 112),Z6998,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3471⟩,⟨⟨(R u16 Z714 16),(R (R Z4863 u14 14) u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1566,Z6170,Z1566,Z1566⟩,⟨Z2635,(R Z7236 u116 116),Z2635,Z2635⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z5153 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z6553 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2922 57),Z7643,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,(R Z4346 u91 91),Z281,Z281⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5484 u91 91) u109 109) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2175,Z6845,Z2175,Z2175⟩,⟨(R Z3260 u123 123),(R (R Z7793 u46 46) u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z532,(R (R (R Z4779 u14 14) u78 78) u87 87),Z532,Z532⟩,⟨Z1475,(R (R Z5849 u112 112) u120 120),Z1475,Z1475⟩,⟨Z2408,Z7048,Z2408,Z2408⟩,Z3539⟩,⟨⟨Z751,(R (R (R Z4882 u14 14) u78 78) u109 109),Z751,Z751⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6246,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u53 Z2724 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4046 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R Z5221 u87 87) u91 91),Z1088,Z1088⟩,⟨(R u102 Z1975 102),(R Z6622 u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u57 Z2955 57),(R Z7665 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4676,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1294,(R Z5570 u112 112),Z1294,Z1294⟩,⟨Z2210,Z6892,Z2210,Z2210⟩,Z3353⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1502 32),Z5982,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2446,(R Z7124 u46 46),Z2446,Z2446⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R Z4904 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u38 38),Z6366,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2742 117),(R Z7382 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4116,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z5299 u87 87) u120 120),Z1118,Z1118⟩,⟨Z2018,(R (R Z6700 u46 46) u64 64),Z2018,Z2018⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7694,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4741 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R Z5736 u112 112),Z1328,Z1328⟩,⟨(R Z2241 u123 123),Z6923,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3415⟩,⟨⟨Z639,(R (R Z4820 u14 14) u78 78),Z639,Z639⟩,⟨(R (R Z1550 u78 78) u96 96),Z6082,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7176,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3680⟩,⟨⟨Z911,(R (R Z5029 u109 109) u112 112),Z911,Z911⟩,⟨Z1789,(R Z6434 u46 46),Z1789,Z1789⟩,⟨(R u53 Z2762 53),(R Z7527 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z5071 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6506,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2846 117),Z7602,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4238 u87 87) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1184 32),Z5406,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2136,Z6821,Z2136,Z2136⟩,⟨Z3231,Z7760,Z3231,Z3231⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5817 u109 109) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2319 u46 46),(R Z7008 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3493⟩,⟨⟨Z719,(R (R (R Z4868 u14 14) u78 78) u109 109),Z719,Z719⟩,⟨Z1570,Z6193,Z1570,Z1570⟩,⟨(R (R Z2661 u116 116) u123 123),Z7245,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4027 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z5185,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z6562 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2929 57),(R Z7648 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z303,Z4382,Z303,Z303⟩,⟨(R u57 Z1248 57),(R (R Z5495 u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u122 122),(R Z6865 u46 46),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7814 u46 46) u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4784 u14 14) u78 78) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1481,(R Z5859 u120 120),Z1481,Z1481⟩,⟨Z2412,Z7086,Z2412,Z2412⟩,Z3568⟩,⟨⟨(R Z755 u80 80),(R (R (R Z4887 u14 14) u78 78) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6262,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u53 Z2728 53),Z7332,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4054 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,(R Z5234 u87 87),Z1100,Z1100⟩,⟨(R Z2001 u40 40),Z6642,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z3012 57),(R Z7672 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4690,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1305,(R Z5583 u120 120),Z1305,Z1305⟩,⟨Z2217,Z6906,Z2217,Z2217⟩,Z3372⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,Z5994,Z1509,Z1509⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7135 u116 116),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3620⟩,⟨⟨Z882,Z4946,Z882,Z882⟩,⟨(R u102 Z1743 102),(R Z6386 u46 46),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u117 Z2747 117),(R Z7396 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4134,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R Z5305 u87 87),Z1122,Z1122⟩,⟨Z2023,Z6719,Z2023,Z2023⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7703 u116 116),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4745 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u122 122),(R Z5749 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2253,Z6964,Z2253,Z2253⟩,Z3422⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4825 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1554 32),Z6114,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2580,Z7185,Z2580,Z2580⟩,Z3686⟩,⟨⟨Z916,(R Z5036 u112 112),Z916,Z916⟩,⟨Z1799,Z6450,Z1799,Z1799⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7551 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3995 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5087,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6533,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z7628 u46 46) u116 116),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z225,(R Z4256 u91 91),Z225,Z225⟩,⟨Z1195,(R Z5414 u120 120),Z1195,Z1195⟩,⟨(R Z2159 u46 46),(R Z6827 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7767 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z512,(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),Z512,Z512⟩,⟨Z1459,(R Z5823 u109 109),Z1459,Z1459⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z7028,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3501⟩,⟨⟨Z743,(R (R (R Z4872 u14 14) u78 78) u120 120),Z743,Z743⟩,⟨Z1595,Z6214,Z1595,Z1595⟩,⟨Z2670,(R Z7261 u46 46),Z2670,Z2670⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4032 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5202 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6574,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2942 121),Z7652,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z322,Z4414,Z322,Z322⟩,⟨(R u57 Z1254 57),(R (R Z5504 u91 91) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z6877 u64 64),Z2189,Z2189⟩,⟨Z3327,(R (R Z7832 u64 64) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4790 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1490,Z5914,Z1490,Z1490⟩,⟨Z2416,Z7108,Z2416,Z2416⟩,Z3577⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4892 u14 14) u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u1 Z1663 1),Z6282,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2734 53),(R Z7339 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4066,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,(R (R Z5273 u87 87) u120 120),Z1107,Z1107⟩,⟨(R u104 Z2008 104),(R Z6674 u46 46),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u124 Z3097 124),(R Z7682 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4718 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,(R Z5717 u109 109),Z1315,Z1315⟩,⟨Z2224,Z6910,Z2224,Z2224⟩,Z3378⟩,⟨⟨Z615,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z615,Z615⟩,⟨Z1518,(R Z6014 u46 46),Z1518,Z1518⟩,⟨Z2507,(R Z7151 u64 64),Z2507,Z2507⟩,Z3637⟩,⟨⟨Z891,(R Z4964 u91 91),Z891,Z891⟩,⟨(R u102 Z1755 102),Z6402,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u117 Z2751 117),Z7503,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4190 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R Z5318 u91 91),Z1126,Z1126⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),Z6738,(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7724,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4750 u14 14) u78 78),Z436,Z436⟩,⟨Z1349,(R Z5779 u120 120),Z1349,Z1349⟩,⟨(R Z2266 u60 60),Z6973,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3428⟩,⟨⟨(R u16 Z706 16),(R (R Z4853 u14 14) u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1558 32),Z6130,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2585,Z7205,Z2585,Z2585⟩,Z3722⟩,⟨⟨Z935,(R Z5041 u112 112),Z935,Z935⟩,⟨Z1808,Z6458,Z1808,Z1808⟩,⟨(R u53 Z2807 53),Z7567,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u91 91),(R Z5053 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1817,(R Z6489 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2818 53),(R Z7577 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4217 u87 87),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1135,Z5338,Z1135,Z1135⟩,⟨(R u57 Z2100 57),Z6767,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3204,Z7733,Z3204,Z3204⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4757 u14 14) u78 78),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1394,(R Z5795 u109 109),Z1394,Z1394⟩,⟨(R u124 Z2278 124),(R Z6988 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3446⟩,⟨⟨(R u16 Z711 16),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1563 32),(R Z6162 u116 116),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2613,Z7230,Z2613,Z2613⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4011 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5113,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z6542,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2918 57),Z7640,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4314 u91 91),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R Z5460 u91 91) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2169,(R Z6838 u64 64),Z2169,Z2169⟩,⟨Z3257,Z7788,Z3257,Z3257⟩⟩,⟨⟨Z520,(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),Z520,Z520⟩,⟨Z1472,(R Z5841 u112 112),Z1472,Z1472⟩,⟨Z2405,(R (R Z7036 u64 64) u116 116),Z2405,Z2405⟩,Z3531⟩,⟨⟨Z748,(R (R (R Z4878 u14 14) u78 78) u109 109),Z748,Z748⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z6232 u64 64),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R Z2692 u60 60),Z7284,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4043 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u87 87),(R (R Z5217 u87 87) u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6610,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u57 Z2952 57),(R Z7658 u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z333 u87 87),(R (R Z4658 u112 112) u120 120),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 Z1280 121),(R (R Z5562 u109 109) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R (R Z6883 u64 64) u116 116),Z2198,Z2198⟩,⟨Z3341,(R (R Z7850 u46 46) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,Z5966,Z1499,Z1499⟩,⟨Z2426,(R Z7117 u64 64),Z2426,Z2426⟩,Z3593⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6358,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2739 117),(R Z7358 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4100,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R (R (R Z5285 u87 87) u109 109) u112 112),Z1115,Z1115⟩,⟨(R u104 Z2013 104),(R Z6690 u46 46),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),(R (R Z7687 u64 64) u116 116),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R (R Z5728 u109 109) u120 120),Z1322,Z1322⟩,⟨(R Z2238 u123 123),(R Z6916 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3390⟩,⟨⟨(R Z622 u14 14),(R (R Z4817 u14 14) u78 78),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6061,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩,⟨⟨Z903,(R Z5021 u109 109),Z903,Z903⟩,⟨Z1782,Z6418,Z1782,Z1782⟩,⟨(R u53 Z2757 53),(R Z7518 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3986 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z5066 u87 87) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6494,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),(R Z7586 u116 116),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4226 u87 87) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,(R (R Z5393 u109 109) u120 120),Z1153,Z1153⟩,⟨(R u121 Z2123 121),(R Z6817 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3209 u122 122),(R Z7747 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4761 u14 14) u78 78) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1418 u60 60),(R Z5807 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2308,(R Z7000 u64 64),Z2308,Z2308⟩,Z3472⟩,⟨⟨(R u16 Z715 16),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1567,Z6178,Z1567,Z1567⟩,⟨Z2639,(R Z7237 u64 64),Z2639,Z2639⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1018 u116 116),(R (R Z5168 u109 109) u120 120),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6554 u46 46),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z2926 57),Z7644,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z289,(R (R Z4354 u91 91) u120 120),Z289,Z289⟩,⟨Z1235,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1235,Z1235⟩,⟨Z2177,(R Z6847 u64 64),Z2177,Z2177⟩,⟨Z3261,(R Z7795 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R (R Z4780 u14 14) u78 78) u87 87) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1476,(R Z5853 u120 120),Z1476,Z1476⟩,⟨Z2409,Z7050,Z2409,Z2409⟩,Z3540⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4883 u14 14) u78 78) u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6253,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u53 Z2725 53),(R Z7290 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4047 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R Z5225 u87 87),Z1090,Z1090⟩,⟨Z1977,(R Z6626 u64 64),Z1977,Z1977⟩,⟨(R u57 Z2956 57),(R Z7666 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4678 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,Z5572,Z1299,Z1299⟩,⟨Z2212,Z6898,Z2212,Z2212⟩,Z3355⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1504 32),Z5986,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2447,(R Z7126 u116 116),Z2447,Z2447⟩,Z3613⟩,⟨⟨(R u65 Z854 65),(R Z4917 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u38 38),Z6370,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2743 117),(R Z7392 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4122 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R Z5301 u87 87),Z1119,Z1119⟩,⟨Z2020,(R Z6702 u116 116),Z2020,Z2020⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7695 u116 116),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4742 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,(R Z5737 u112 112),Z1331,Z1331⟩,⟨Z2242,(R Z6928 u46 46),Z2242,Z2242⟩,Z3417⟩,⟨⟨(R Z646 u78 78),(R (R Z4821 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1551 u78 78),(R Z6086 u46 46),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2560,Z7177,Z2560,Z2560⟩,Z3682⟩,⟨⟨Z913,(R (R Z5032 u109 109) u120 120),Z913,Z913⟩,⟨Z1790,Z6438,Z1790,Z1790⟩,⟨(R u117 Z2784 117),(R Z7529 u116 116),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z5072 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z6514,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7604 u64 64),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4246 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,Z5407,Z1186,Z1186⟩,⟨Z2151,Z6822,Z2151,Z2151⟩,⟨(R Z3232 u64 64),(R Z7762 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4766 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1447,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z7013,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3495⟩,⟨⟨Z723,(R (R (R Z4869 u14 14) u78 78) u112 112),Z723,Z723⟩,⟨Z1571,Z6194,Z1571,Z1571⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7253 u46 46),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4028 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z5186,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R Z6566 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2939 121),Z7649,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z306,Z4398,Z306,Z306⟩,⟨(R u57 Z1250 57),(R Z5498 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2186 u122 122),Z6866,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3317,(R (R Z7817 u64 64) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4785 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1484,(R Z5864 u120 120),Z1484,Z1484⟩,⟨Z2413,Z7087,Z2413,Z2413⟩,Z3572⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4888 u14 14) u78 78) u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6266,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u53 Z2729 53),Z7333,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4056 u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,(R Z5259 u87 87),Z1103,Z1103⟩,⟨Z2003,(R Z6646 u116 116),Z2003,Z2003⟩,⟨(R u57 Z3013 57),(R Z7678 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4702,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1307,Z5586,Z1307,Z1307⟩,⟨Z2219,Z6907,Z2219,Z2219⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1511 32),Z5998,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7136 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3632⟩,⟨⟨Z885,(R Z4960 u91 91),Z885,Z885⟩,⟨(R u102 Z1744 102),Z6390,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2748 117),(R (R Z7397 u64 64) u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4166,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R Z5308 u87 87) u120 120),Z1123,Z1123⟩,⟨Z2029,(R Z6730 u64 64),Z2029,Z2029⟩,⟨Z3158,(R Z7704 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4746 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u122 122),(R (R Z5764 u109 109) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2263 u60 60),(R Z6967 u46 46),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3424⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4849 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),Z6118,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2581,(R Z7186 u116 116),Z2581,Z2581⟩,Z3710⟩,⟨⟨Z917,(R Z5037 u112 112),Z917,Z917⟩,⟨Z1802,Z6453,Z1802,Z1802⟩,⟨(R u117 Z2788 117),(R Z7561 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3996 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z5092 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z6534,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7629 u46 46) u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z4290,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1197 32),Z5417,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2162 u46 46),(R Z6828 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3237,(R (R Z7768 u64 64) u116 116),Z3237,Z3237⟩⟩,⟨⟨Z514,(R (R (R Z4770 u14 14) u78 78) u87 87),Z514,Z514⟩,⟨Z1464,(R (R Z5828 u109 109) u120 120),Z1464,Z1464⟩,⟨Z2401,(R Z7030 u64 64),Z2401,Z2401⟩,Z3505⟩,⟨⟨Z744,(R (R Z4874 u14 14) u78 78),Z744,Z744⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z6218 u46 46),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2672,Z7262,Z2672,Z2672⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5204 u87 87) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6594 u116 116),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u121 Z2943 121),Z7653,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z328 u87 87),Z4566,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1268 121),(R (R Z5505 u91 91) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,(R Z6878 u46 46),Z2191,Z2191⟩,⟨Z3331,(R Z7843 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,(R Z5947 u116 116),Z1495,Z1495⟩,⟨Z2417,Z7109,Z2417,Z2417⟩,Z3579⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4893 u14 14) u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u65 Z1689 65),Z6284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),Z7340,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4080,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R Z5277 u87 87) u109 109),Z1108,Z1108⟩,⟨(R u104 Z2009 104),Z6677,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R (R Z7683 u46 46) u116 116),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4730,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1316,(R Z5718 u112 112),Z1316,Z1316⟩,⟨Z2228,Z6912,Z2228,Z2228⟩,Z3382⟩,⟨⟨Z618,(R (R (R Z4811 u14 14) u78 78) u91 91),Z618,Z618⟩,⟨Z1531,Z6018,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3641⟩,⟨⟨Z892,(R Z4975 u120 120),Z892,Z892⟩,⟨Z1762,Z6406,Z1762,Z1762⟩,⟨(R u117 Z2752 117),(R Z7508 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3868⟩⟩,⟨⟨⟨Z175,(R (R Z4194 u87 87) u91 91),Z175,Z175⟩,⟨Z1127,(R (R Z5323 u91 91) u120 120),Z1127,Z1127⟩,⟨Z2083,Z6740,Z2083,Z2083⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7727 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4751 u14 14) u78 78) u87 87),Z440,Z440⟩,⟨Z1358,(R Z5784 u120 120),Z1358,Z1358⟩,⟨(R Z2267 u60 60),(R Z6978 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3430⟩,⟨⟨(R u16 Z707 16),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1559 32),Z6138,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7220,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3725⟩,⟨⟨Z938,Z5042,Z938,Z938⟩,⟨Z1813,Z6462,Z1813,Z1813⟩,⟨(R u53 Z2808 53),Z7568,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3983 u14 14) u78 78) u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z968 u87 87) u91 91),Z5056,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1818,(R Z6490 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2819 53),Z7578,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4218 u87 87),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1137,Z5339,Z1137,Z1137⟩,⟨(R u121 Z2112 121),(R Z6778 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3205 u122 122),Z7738,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4758 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1395 32),(R (R Z5798 u112 112) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2282 124),Z6989,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3469⟩,⟨⟨(R u16 Z712 16),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1564,(R Z6166 u64 64),Z1564,Z1564⟩,⟨Z2623,(R Z7234 u46 46),Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4016 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z5144 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1887 53),Z6549,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2920 57),(R Z7641 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4334 u91 91),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R Z5469 u91 91) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2171,Z6839,Z2171,Z2171⟩,⟨(R Z3258 u123 123),(R Z7790 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z523,(R (R (R (R Z4777 u14 14) u78 78) u87 87) u112 112),Z523,Z523⟩,⟨Z1473,(R Z5845 u112 112),Z1473,Z1473⟩,⟨Z2406,Z7042,Z2406,Z2406⟩,Z3534⟩,⟨⟨Z749,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z749,Z749⟩,⟨(R u32 Z1607 32),Z6238,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2721 53),(R Z7287 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4044 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1076,Z1076⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6614 u46 46),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u57 Z2953 57),(R Z7659 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z334,(R Z4666 u112 112),Z334,Z334⟩,⟨(R Z1282 u91 91),(R Z5564 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2200,Z6884,Z2200,Z2200⟩,⟨Z3351,(R (R (R Z7851 u46 46) u64 64) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4797 u14 14) u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨Z2444,Z7118,Z2444,Z2444⟩,Z3594⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6361,Z1706,Z1706⟩,⟨(R u117 Z2740 117),(R Z7361 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4106 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R (R Z5288 u87 87) u109 109) u120 120),Z1116,Z1116⟩,⟨Z2014,(R (R Z6694 u46 46) u116 116),Z2014,Z2014⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7688,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4737 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R Z5731 u109 109),Z1325,Z1325⟩,⟨(R Z2239 u123 123),Z6920,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3412⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4818 u14 14) u78 78) u109 109),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1548 u96 96),Z6062,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7171 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩,⟨⟨Z905,(R Z5022 u112 112),Z905,Z905⟩,⟨Z1787,Z6422,Z1787,Z1787⟩,⟨(R u53 Z2758 53),(R Z7520 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3987 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z5067 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6498,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2843 117),(R Z7596 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4230 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R Z5401 u112 112),Z1155,Z1155⟩,⟨(R u121 Z2125 121),Z6818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,(R Z7750 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4762 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u124 Z1435 124),(R Z5812 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2316 u46 46),(R Z7005 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3489⟩,⟨⟨Z716,(R (R Z4866 u14 14) u78 78),Z716,Z716⟩,⟨Z1568,Z6182,Z1568,Z1568⟩,⟨Z2658,Z7238,Z2658,Z2658⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5179 u120 120),Z1023,Z1023⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6557,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2927 57),Z7645,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z301,(R (R Z4356 u91 91) u120 120),Z301,Z301⟩,⟨(R u57 Z1239 57),(R (R Z5492 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R Z6855 u64 64),Z2180,Z2180⟩,⟨(R Z3263 u123 123),(R Z7802 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z541,(R (R (R Z4782 u14 14) u78 78) u87 87),Z541,Z541⟩,⟨Z1478,Z5856,Z1478,Z1478⟩,⟨Z2410,(R Z7052 u64 64),Z2410,Z2410⟩,Z3543⟩,⟨⟨(R Z753 u80 80),(R (R (R Z4884 u14 14) u78 78) u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 Z1617 32),Z6254,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2726 53),(R Z7291 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4048 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z5229 u87 87),Z1093,Z1093⟩,⟨Z1995,Z6634,Z1995,Z1995⟩,⟨(R u57 Z3010 57),(R Z7669 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4679 u120 120),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1300,(R Z5573 u120 120),Z1300,Z1300⟩,⟨Z2215,Z6901,Z2215,Z2215⟩,Z3357⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,Z5989,Z1505,Z1505⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7127 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3614⟩,⟨⟨Z859,(R (R Z4933 u87 87) u120 120),Z859,Z859⟩,⟨Z1736,Z6374,Z1736,Z1736⟩,⟨(R u117 Z2744 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4124 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,(R Z5302 u87 87),Z1120,Z1120⟩,⟨Z2021,(R (R Z6710 u64 64) u116 116),Z2021,Z2021⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7696 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u122 122),(R Z5743 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2243,Z6929,Z2243,Z2243⟩,Z3418⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4822 u14 14) u78 78) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6098 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2575,Z7179,Z2575,Z2575⟩,Z3683⟩,⟨⟨Z914,(R Z5034 u109 109),Z914,Z914⟩,⟨Z1796,(R Z6442 u116 116),Z1796,Z1796⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7530 u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3993 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z5074,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6518 u46 46),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7617 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4250 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1189,Z5410,Z1189,Z1189⟩,⟨(R Z2157 u46 46),(R Z6825 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z7764 u46 46) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4767 u14 14) u78 78),Z493,Z493⟩,⟨Z1450,(R (R Z5821 u109 109) u112 112),Z1450,Z1450⟩,⟨Z2321,(R Z7015 u64 64),Z2321,Z2321⟩,Z3498⟩,⟨⟨Z724,(R (R Z4870 u14 14) u78 78),Z724,Z724⟩,⟨Z1572,Z6202,Z1572,Z1572⟩,⟨(R Z2665 u123 123),Z7254,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4030 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5188 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6568 u64 64),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2940 121),(R Z7650 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z307,(R Z4406 u120 120),Z307,Z307⟩,⟨(R u57 Z1251 57),(R (R Z5499 u91 91) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2187 u122 122),(R Z6868 u64 64),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,(R (R Z7829 u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z546,(R (R Z4788 u14 14) u78 78),Z546,Z546⟩,⟨Z1485,Z5868,Z1485,Z1485⟩,⟨Z2414,(R Z7094 u64 64),Z2414,Z2414⟩,Z3574⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4889 u14 14) u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6274,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2731 53),Z7334,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4062 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1104,(R (R Z5260 u87 87) u109 109),Z1104,Z1104⟩,⟨(R u104 Z2005 104),(R Z6650 u64 64),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u57 Z3014 57),Z7679,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4714 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R Z5710 u112 112),Z1310,Z1310⟩,⟨Z2220,Z6908,Z2220,Z2220⟩,Z3375⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1513 32),Z6002,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u16 Z2461 16),Z7142,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3633⟩,⟨⟨Z887,(R Z4961 u91 91),Z887,Z887⟩,⟨(R u102 Z1749 102),(R Z6394 u116 116),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u117 Z2749 117),Z7501,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4174 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z5309 u87 87) u120 120),Z1124,Z1124⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6734,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7714 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u122 122),(R (R Z5770 u112 112) u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2264,Z6968,Z2264,Z2264⟩,Z3425⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4851 u14 14) u78 78) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1556 32),Z6126,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2582,(R Z7187 u64 64),Z2582,Z2582⟩,Z3719⟩,⟨⟨Z922,(R (R Z5038 u112 112) u120 120),Z922,Z922⟩,⟨Z1803,Z6454,Z1803,Z1803⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7562 u46 46) u116 116),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4008 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R Z5098 u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6537,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u57 Z2914 57),Z7633,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4292,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u32 Z1200 32),(R (R Z5424 u91 91) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2163,Z6829,Z2163,Z2163⟩,⟨Z3245,Z7779,Z3245,Z3245⟩⟩,⟨⟨Z515,(R (R (R Z4773 u14 14) u78 78) u87 87),Z515,Z515⟩,⟨Z1469,(R (R Z5833 u109 109) u120 120),Z1469,Z1469⟩,⟨Z2402,(R (R Z7033 u46 46) u64 64),Z2402,Z2402⟩,Z3527⟩,⟨⟨Z745,(R (R Z4875 u14 14) u78 78),Z745,Z745⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z6222,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2678,(R Z7264 u64 64),Z2678,Z2678⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R (R Z4036 u14 14) u78 78) u120 120),Z88,Z88⟩,⟨(R u117 Z1059 117),(R Z5206 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6598 u64 64),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z2944 121),Z7655,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z329,(R Z4574 u120 120),Z329,Z329⟩,⟨(R u121 Z1270 121),(R Z5538 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R (R Z6879 u46 46) u116 116),Z2194,Z2194⟩,⟨Z3335,(R (R Z7845 u46 46) u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1496,Z5954,Z1496,Z1496⟩,⟨Z2418,Z7111,Z2418,Z2418⟩,Z3586⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u65 Z1694 65),(R Z6286 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),(R Z7342 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4088,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R (R Z5278 u87 87) u112 112),Z1110,Z1110⟩,⟨(R u104 Z2010 104),Z6678,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R (R Z7684 u46 46) u64 64),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4733 u14 14) u78 78),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1317,(R Z5721 u120 120),Z1317,Z1317⟩,⟨Z2230,(R Z6913 u46 46),Z2230,Z2230⟩,Z3384⟩,⟨⟨Z619,(R (R (R Z4812 u14 14) u78 78) u91 91),Z619,Z619⟩,⟨Z1533,(R Z6022 u116 116),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7164,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3642⟩,⟨⟨Z895,Z5007,Z895,Z895⟩,⟨Z1765,Z6409,Z1765,Z1765⟩,⟨Z2753,(R Z7510 u116 116),Z2753,Z2753⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4198 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R Z5325 u91 91),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z6747 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3183 u46 46),(R (R Z7728 u46 46) u116 116),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4752 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1363,(R Z5785 u120 120),Z1363,Z1363⟩,⟨(R Z2268 u60 60),Z6979,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3441⟩,⟨⟨(R u16 Z708 16),(R (R Z4857 u14 14) u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1560 32),Z6142,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7227,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3726⟩,⟨⟨Z940,(R Z5047 u120 120),Z940,Z940⟩,⟨Z1814,Z6474,Z1814,Z1814⟩,⟨(R u53 Z2809 53),(R Z7574 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z3978 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32252 ok32252)
