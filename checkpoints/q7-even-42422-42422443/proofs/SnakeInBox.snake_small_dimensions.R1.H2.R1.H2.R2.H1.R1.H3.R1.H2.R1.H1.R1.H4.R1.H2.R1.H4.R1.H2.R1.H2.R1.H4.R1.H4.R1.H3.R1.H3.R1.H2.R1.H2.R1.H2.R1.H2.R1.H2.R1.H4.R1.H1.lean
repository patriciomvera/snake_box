import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s29383 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 138552827412566) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1153035863212032012) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 8117315080136474017828) (lf 2056395) (lf 2056395))) (node (node (lf 10403029131) (lf 100064484589622) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 1022407284762116108) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 8117504219226196017166) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 936853188446388280) (lf 2056437) (lf 2056437))) (node (node (lf 118209782161559) (lf 125352379449351) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 1022435873004388378) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 7674566193072293806102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345131228) (lf 8560280160873489334360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6375612443) (lf 139650057355316) (lf 6375612443) (lf 6375612443)) (node (lf 8389107771) (lf 124808529952848) (lf 8389107771) (lf 8389107771)) (node (lf 128108474179749) (lf 8191183115727181119514) (lf 128108474179749) (lf 128108474179749)) (lf 3375413))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 139653412798566) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 7969669057857863204878) (lf 15638077641) (lf 15638077641)) (node (lf 7584211047) (lf 1153049058962374692) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 14362001413) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 124807321600014) (lf 7583703057) (lf 7583703057)) (node (lf 52232641372183) (lf 6493974571253223391252) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 1153040264211398712) (lf 8389599349) (lf 8389599349))) (node (node (lf 5973155865) (lf 1144052852877934716) (lf 5973155865) (lf 5973155865)) (node (lf 101717107859607) (lf 1022413883442593828) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587355) (lf 1153018271696814102) (lf 17114587355) (lf 17114587355)) (lf 140204310388927)) (node (node (lf 1335331) (lf 1035926878395613236) (lf 1335331) (lf 1335331)) (node (lf 140200551833775) (lf 1022438074980466758) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870068535266394278) (lf 6789140497428692369440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875))) (node (node (node (lf 581639) (lf 963865986829303854) (lf 581639) (lf 581639)) (node (lf 11879669901) (lf 9298194958719975735382) (lf 11879669901) (lf 11879669901)) (node (lf 12249124504285802479628) (lf 7674566188674247294990) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1974385) (lf 7231952435987167510576) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 983045) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 1022420479438716948) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 1153018271562596372) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1153042463503122492) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627467) (lf 8486466139891008454702) (lf 12550627467) (lf 12550627467)) (node (lf 3825655861) (lf 1022418282294476848) (lf 3825655861) (lf 3825655861)) (node (lf 14966988961) (lf 972881983183716374) (lf 14966988961) (lf 14966988961)) (lf 3547567)) (node (node (lf 11342749859) (lf 139650191573046) (lf 11342749859) (lf 11342749859)) (node (lf 5033730115) (lf 140752723869788) (lf 5033730115) (lf 5033730115)) (node (lf 132506789388489) (lf 7674674284960909033504) (lf 132506789388489) (lf 132506789388489)) (lf 3539287))) (node (node (node (lf 1384583) (lf 12080021511) (lf 1384583) (lf 1384583)) (node (lf 1062946280492531852) (lf 9372026978707803340900) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 999913480043151502) (lf 8117396132835138928654) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9445818464107210014896) (lf 8560172052492199690288) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161207443) (lf 117656670634070) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 1022425977131155478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 1153049057888632852) (lf 1794139) (lf 1794139)) (node (lf 13872496543862660726840) (lf 7674737355146901635140) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14832378005) (lf 9372080992216517935150) (lf 14832378005) (lf 14832378005)) (node (lf 101716906541208) (lf 1022438074040942648) (lf 101716906541208) (lf 101716906541208)) (node (lf 1153043564894748832) (lf 1153043560464629782) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3326229)) (node (node (lf 88859811120685952419553286) (lf 138550948364346) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 7674566187574735667212) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 8117450185926272122912) (lf 909355) (lf 909355)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 131956025983066) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 5903624714399380570126) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1153018272636338212) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 12482723845) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 1022424876948422668) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 8191345238716696985614) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 1044939579503476792) (lf 2056439) (lf 2056439))) (node (node (lf 7896026202252887867526) (lf 126452763656294) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 1022418281220735008) (lf 31339772796967) (lf 31339772796967)) (node (lf 191323345494106) (lf 8560009908611962896406) (lf 191323345494106) (lf 191323345494106)) (node (lf 9335178535360133824700) (lf 1153049062720471132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1812127759) (lf 8855401024664405458996) (lf 1812127759) (lf 1812127759)) (node (lf 12685107381) (lf 138003609010270) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 990896381961666586) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 16912449656) (lf 3959775267) (lf 3959775267)) (node (lf 745547) (lf 1153003977508569102) (lf 745547) (lf 745547)) (node (lf 7449927727) (lf 6936804525309719674918) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957263) (lf 14630821978) (lf 5435957263) (lf 5435957263)) (node (lf 16174686383) (lf 1022438071222370318) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 7674566191972782178324) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 8560289150480558047288) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 9371756733043346669614) (lf 14563877015) (lf 14563877015)) (node (lf 105015642841239) (lf 1022425978070679588) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070935) (lf 7674674279463350894614) (lf 14967070935) (lf 14967070935)) (lf 9445881521099733975230)) (node (node (lf 11476967587) (lf 1135006070466347060) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044462) (lf 1022438075651555408) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 855775199403229216) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 1630343) (lf 1080959577006932014) (lf 1630343) (lf 1630343)) (node (lf 12685025445) (lf 1144031961552978006) (lf 12685025445) (lf 12685025445)) (node (lf 14966988999) (lf 8560009904213916385294) (lf 14966988999) (lf 14966988999)) (node (lf 13577312605488510795824) (lf 1153022671488221232) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 16912449541) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1022435872601735188) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 8191183112428646236180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 891820491110137924) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797013) (lf 8486484154289517969454) (lf 10805797013) (lf 10805797013)) (node (lf 66524279136281) (lf 1022435874480783408) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832836769) (lf 140750240268310) (lf 14832836769) (lf 14832836769)) (lf 3227913)) (node (node (lf 12148088997) (lf 9298122883533751631926) (lf 12148088997) (lf 12148088997)) (node (lf 13624729795) (lf 5903597691702104670220) (lf 13624729795) (lf 13624729795)) (node (lf 8855486620552901755048) (lf 1153022670414479392) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277145))) (node (node (node (lf 1384581) (lf 1035926879402246196) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 9372026979807314968678) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 855787292823355406) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9445818463007429755056) (lf 1153035865627951152) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220629) (lf 1144031962157006934) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1022439171270885398) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 6936669408524805292054) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 8191345268403510935620) (lf 1007707) (lf 1007707))) (node (node (lf 12684796045) (lf 9297978767246163886132) (lf 12684796045) (lf 12684796045)) (node (lf 11585104750433446215706) (lf 140752723574840) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1876195) (lf 855771900465643546) (lf 1876195) (lf 1876195)) (lf 3178789)) (node (node (lf 100617059360931) (lf 9298122885732774887482) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736550504451858438) (lf 6789194529629104635916) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 109412288176133264657432618) (lf 8117504229121800667168) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 126459138850916) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1153002877996924942) (lf 13490512069) (lf 13490512069)) (node (lf 893029) (lf 855787294299750436) (lf 893029) (lf 893029))) (node (node (lf 1155085) (lf 1026922978548154426) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 1022439170599796748) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380672499858) (lf 1153049057485979662) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 7969885253729721565240) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 1144040758250029158) (lf 1677910037) (lf 1677910037)) (node (lf 11437512781245968695318) (lf 1022424878290599968) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2072797) (lf 7674593214670058078230) (lf 2072797) (lf 2072797)) (lf 1720444884832141406)) (node (node (lf 1288081172622163990) (lf 8855419039062914973748) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 16980091067) (lf 1022431477776384068) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 8191291202118238208026) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522871))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 1532075) (lf 981902374564741206) (lf 1532075) (lf 1532075)) (node (lf 14698504387) (lf 8117261024846317568014) (lf 14698504387) (lf 14698504387)) (node (lf 1974511) (lf 1153022670817132582) (lf 1974511) (lf 1974511))) (node (node (lf 3288604689) (lf 15301910628) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 140754333843470) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881943) (lf 1153009475469443092) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 999903583498125372) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 117659421818926) (lf 12416458905) (lf 12416458905)) (node (lf 135801968320663) (lf 1022418281623388198) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967087321) (lf 8560117995003019984918) (lf 14967087321) (lf 14967087321)) (lf 17249067261)) (node (node (lf 8338730055520019054755) (lf 9297996782744185028662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094042145) (lf 140752723771472) (lf 4094042145) (lf 4094042145)) (node (lf 62129454243913) (lf 855780696961450016) (lf 62129454243913) (lf 62129454243913)) (lf 3260741))) (node (node (node (lf 204817) (lf 1135002772535476270) (lf 204817) (lf 204817)) (node (lf 15906349233) (lf 9298239996915272777818) (lf 15906349233) (lf 15906349233)) (node (lf 16040730767) (lf 6789194530728616263694) (lf 16040730767) (lf 16040730767)) (node (lf 132507057856689) (lf 8560136023695180660784) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5570207763) (lf 17046683653) (lf 5570207763) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 1044959918052671508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882121) (lf 7969840197942238478356) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 140751448555600) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094669) (lf 8486529190285791756334) (lf 10403094669) (lf 10403094669)) (node (lf 94300641405253634983526424) (lf 140752723509296) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17248755921) (lf 8117504223624242528278) (lf 17248755921) (lf 17248755921)) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 1135007169977974838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 8191201133424225517600) (lf 909421) (lf 909421)) (lf 3391835))) (node (node (node (lf 1646737) (lf 1135006071204577332) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013457958) (lf 1135039055815180400) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1513271052884049936) (lf 1153024868229808142) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 958515) (lf 1153043562209460272) (lf 958515) (lf 958515))) (node (node (lf 1243022086067363844) (lf 119855828107354) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 134702859493557) (lf 1022407285701640218) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610379350227) (lf 8191048005539336503318) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056411) (lf 8191345269503022563398) (lf 2056411) (lf 2056411))) (node (node (lf 846764701211852940) (lf 9371783757939645825076) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911276699) (lf 1022438074309378108) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 8191075029336124031002) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 6715398561535624495238) (lf 9298239979323086733370) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036163) (lf 8560117989505461846028) (lf 14430036163) (lf 14430036163)) (node (lf 1941707) (lf 8191327234213792120864) (lf 1941707) (lf 1941707)) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 139653278580836) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 6493929531958414721038) (lf 14027399365) (lf 14027399365)) (node (lf 1974509) (lf 1153030367264423972) (lf 1974509) (lf 1974509))) (node (node (lf 1171471) (lf 102263642062906) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1022401787338113038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 7969669061156398088212) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859763) (lf 8191291218610912624696) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 138547391594616) (lf 3825410069) (lf 3825410069)) (node (lf 101717107957911) (lf 1130524463487221792) (lf 101717107957911) (lf 101717107957911)) (node (lf 8523604059) (lf 7231916392896497319958) (lf 8523604059) (lf 8523604059)) (lf 141304358953183)) (node (node (lf 270361) (lf 8855464075059188760628) (lf 270361) (lf 270361)) (node (lf 2072765) (lf 1044959921273897028) (lf 2072765) (lf 2072765)) (node (lf 131407277777063) (lf 1153042461221421082) (lf 131407277777063) (lf 131407277777063)) (lf 3391803))) (node (node (node (lf 1613957) (lf 837765197128482862) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1026938370838528086) (lf 12550758563) (lf 12550758563)) (node (lf 5436383245) (lf 6789122473134578204686) (lf 5436383245) (lf 5436383245)) (node (lf 16040911023) (lf 1153029267886997542) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715087) (lf 16107044869) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 1022407285298987028) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 6789194534027151147028) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 1153030368875036732) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 131953073193006) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1022425978204897318) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967054545) (lf 8560136009401529499670) (lf 14967054545) (lf 14967054545)) (lf 3162371)) (node (node (lf 10773348921001831055364) (lf 126456051843126) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 175925887369248) (lf 1044959922616074328) (lf 175925887369248) (lf 175925887369248)) (node (lf 66528037642313) (lf 8560081971703559094304) (lf 66528037642313) (lf 66528037642313)) (lf 3244369))) (node (node (node (lf 598057) (lf 819754097288069172) (lf 598057) (lf 598057)) (node (lf 15906152589) (lf 1035953266674679908) (lf 15906152589) (lf 15906152589)) (node (lf 14966907023) (lf 8191147080333092323342) (lf 14966907023) (lf 14966907023)) (node (lf 141303419314353) (lf 999903582692818992) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013707411) (lf 981902375571374166) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 1022413882503069718) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248486395928) (lf 140750240251924) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 66527500640313) (lf 140752253861980) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832328845) (lf 8855473078959908634670) (lf 14832328845) (lf 14832328845)) (node (lf 101717040857256) (lf 124807321944120) (lf 101717040857256) (lf 101717040857256)) (node (lf 1153043565163249872) (lf 1153040261929697302) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3195157)) (node (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (node (lf 109964384813188) (lf 7674521151578461880332) (lf 109964384813188) (lf 109964384813188)) (node (lf 892971) (lf 990896382364319776) (lf 892971) (lf 892971)) (lf 3539291))) (node (node (node (lf 7379454317793767374980) (lf 12214902838) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 1022398488668962828) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712273) (lf 8117450176030667472910) (lf 1712273) (lf 1712273)) (node (lf 811059) (lf 8117414170323392626744) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1035953267547095140) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 124807321698330) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610245001371) (lf 6789122477532624715798) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675347516) (lf 1153042464845299792) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990895282450497676) (lf 126455917625396) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224218816401005428890) (lf 140752723607612) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132933) (lf 855780696558796826) (lf 130307766132933) (lf 130307766132933)) (lf 3359023)) (node (node (lf 8486322024707295297670) (lf 125358687682646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 140750240186380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 8560289137286418513952) (lf 1958091) (lf 1958091)) (lf 3408241))))) (node (node (node (node (node (lf 548871) (lf 3359091) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 139652339056726) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 8191345237617185357836) (lf 7047028807) (lf 7047028807)) (node (lf 2056363) (lf 1153012775078117412) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 1135007170581987382) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 1022408384273760268) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586627) (lf 8191327224318187470862) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 972881985465417784) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 125353386246244) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 1022438072027676698) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 7969714098252183502870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 1153042465382170712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214780943) (lf 8043744285419708792884) (lf 2214780943) (lf 2214780943)) (node (lf 68723570860085) (lf 124809066823768) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 1153024869035114522) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391797))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 16107110512) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 8117243010447808053262) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 6789194543922755797030) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 14362386518) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 1022424877082640398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 6789122476433113088020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 8191345261806441168952) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 98967723868206) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669479) (lf 1022418281489170468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 6936804516513626652694) (lf 1827031) (lf 1827031)) (lf 140204310257855)) (node (node (lf 2617548835) (lf 9371981916323250487348) (lf 2617548835) (lf 2617548835)) (node (lf 105015844192430) (lf 1022439174492110918) (lf 105015844192430) (lf 105015844192430)) (node (lf 8781695141208057757862) (lf 6936714450018637217824) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244349))) (node (node (node (lf 1171591) (lf 981880385338818606) (lf 1171591) (lf 1171591)) (node (lf 12684976293) (lf 9298239994716249522262) (lf 12684976293) (lf 12684976293)) (node (lf 14027415751) (lf 7969714093854136991758) (lf 14027415751) (lf 14027415751)) (node (lf 62129454063665) (lf 7674674293757002055728) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 1089656) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1022424877485293588) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 855785094202720276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 8560289152679581302844) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698111115) (lf 8855401021365870575662) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136309) (lf 1022420481317765168) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248805025) (lf 990896381693231126) (lf 17248805025) (lf 17248805025)) (lf 3383707)) (node (node (lf 12148056227) (lf 8486466144289054965814) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 1044959923018727518) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388457) (lf 8117396142730743578656) (lf 132506789388457) (lf 132506789388457)) (lf 3178841))) (node (node (node (lf 1646727) (lf 963869285364187188) (lf 1646727) (lf 1646727)) (node (lf 1062952877965000844) (lf 1135032458745413732) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1071971074081079438) (lf 8191183109130111352846) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8892402629997261095088) (lf 1153029268558086192) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013756563) (lf 117656804851798) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 1022431474689376278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52233044189211) (lf 5903651740395191353366) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496542763149099064) (lf 1153030369411907652) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12684894349) (lf 100067638165556) (lf 12684894349) (lf 12684894349)) (node (lf 1531963) (lf 1130524465097834552) (lf 1531963) (lf 1531963)) (node (lf 1153042465383121056) (lf 1153049058022850582) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3162391)) (node (node (lf 96218610196643) (lf 139650460008506) (lf 96218610196643) (lf 96218610196643)) (node (lf 12027664485213765386246) (lf 8117288045344570212364) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 811083) (lf 8191237162221244547104) (lf 811083) (lf 811083)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 14630715482) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 855765302590472206) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 855785095276462116) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 12483338298) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 1022425976460066828) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 1153042460416114702) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 140750240546872) (lf 2023651) (lf 2023651))) (node (node (lf 963870386017198214) (lf 126452897874022) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772698647) (lf 1022420480244023328) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 1153009475603660822) (lf 16980353243) (lf 16980353243)) (node (lf 2089087) (lf 1153049062854688862) (lf 2089087) (lf 2089087))) (node (node (lf 6375563287) (lf 963869284357554228) (lf 6375563287) (lf 6375563287)) (node (lf 12685107381) (lf 127558584090728) (lf 12685107381) (lf 12685107381)) (node (lf 9003074083391570215076) (lf 999903581216423962) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 3959775243) (lf 17046683768) (lf 3959775243) (lf 3959775243)) (node (lf 1663171) (lf 5903651735997144842254) (lf 1663171) (lf 1663171)) (node (lf 8523735087) (lf 855785095410679846) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 14630469639) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849705) (lf 1130524462279262222) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748119) (lf 7969714097152671875092) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 1153043562746331192) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 100067235512366) (lf 10805780629) (lf 10805780629)) (node (lf 100617327796375) (lf 1022438072698765348) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612375) (lf 7969822184643240591382) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099197104318)) (node (node (lf 12013838499) (lf 1144013269855305780) (lf 12013838499) (lf 12013838499)) (node (lf 139650796011694) (lf 1130524466708447312) (lf 139650796011694) (lf 139650796011694)) (node (lf 62129454243941) (lf 8191102054232423186464) (lf 62129454243941) (lf 62129454243941)) (lf 3473729))) (node (node (node (lf 139271) (lf 1080959575597105159) (lf 139271) (lf 139271)) (node (lf 11879620749) (lf 9372081014206750490710) (lf 11879620749) (lf 11879620749)) (node (lf 16040730823) (lf 1153009475066789902) (lf 16040730823) (lf 16040730823)) (node (lf 132507192074417) (lf 855787295105056816) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 16912523388) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1022438071625023508) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 8560117993903508357140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 972885284402954308) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797005) (lf 8855419035764380090414) (lf 10805797005) (lf 10805797005)) (node (lf 8120639541) (lf 1022438073504071728) (lf 8120639541) (lf 8120639541)) (node (lf 17248788689) (lf 7674728322658879438870) (lf 17248788689) (lf 17248788689)) (lf 3260681)) (node (node (lf 15369314469) (lf 981884782378696758) (lf 15369314469) (lf 15369314469)) (node (lf 14161600707) (lf 855762003921321996) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 855787294031314976) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293529))) (node (node (node (lf 1646725) (lf 1080962875676033076) (lf 1646725) (lf 1646725)) (node (lf 26941189349415) (lf 1135033558257041510) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 8117414147233648443406) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1153040263674527792) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 1026940570868416602) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 1044959918186889238) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825608357357895706) (lf 855768601662275606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007675) (lf 1153042464039993412) (lf 1007675) (lf 1007675))) (node (node (lf 14832279693) (lf 9371765743541136310324) (lf 14832279693) (lf 14832279693)) (node (lf 94905178115550791936065562) (lf 124807321976892) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 7231844337501482516506) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 127005338427555) (lf 981886981401952314) (lf 127005338427555) (lf 127005338427555)) (node (lf 118210990497987) (lf 7674638245168773726220) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958125) (lf 8191291205416773091360) (lf 1958125) (lf 1958125)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 131956697071716) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 5682272792713718054926) (lf 14027399367) (lf 14027399367)) (node (lf 1024109) (lf 8117414159328276348964) (lf 1024109) (lf 1024109))) (node (node (lf 1206973497100812292) (lf 1080966174076698682) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8781505959783715651750) (lf 1044959917515800588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 5903633724897170210836) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 8191246182614638837816) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 1135039056419192944) (lf 2214797335) (lf 2214797335)) (node (lf 11437512781245968597014) (lf 1022431475360464928) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1826911) (lf 1153012774138593302) (lf 1826911) (lf 1826911)) (lf 1720444884832075870)) (node (node (lf 1288081172622131214) (lf 9298140896832749518900) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1548469) (lf 1022435875822960708) (lf 1548469) (lf 1548469)) (node (lf 108203214782563847118798886) (lf 1153035864151556122) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 1400971) (lf 9298140915524447191126) (lf 1400971) (lf 1400971)) (node (lf 14698504331) (lf 8191048001141289992206) (lf 14698504331) (lf 14698504331)) (node (lf 16175194287) (lf 1153024869840420902) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 15301640199) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 1022399588717477908) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415303) (lf 6493992585651732906004) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908639412) (lf 140750240579644) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14563942553) (lf 119858445107246) (lf 14563942553) (lf 14563942553)) (node (lf 7010591510958326464662) (lf 1022420480646676518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967087313) (lf 1153022669743390742) (lf 14967087313) (lf 14967087313)) (lf 17249067249)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 3825606689) (lf 1022438076188426328) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642341) (lf 7674638256163890004000) (lf 66528037642341) (lf 66528037642341)) (lf 3162439))) (node (node (node (lf 335889) (lf 1135002772669693998) (lf 335889) (lf 335889)) (node (lf 15906250893) (lf 9372026973210245202010) (lf 15906250893) (lf 15906250893)) (node (lf 14966939847) (lf 6936768483318561112078) (lf 14966939847) (lf 14966939847)) (node (lf 141303419347121) (lf 1153024870511509552) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812127763) (lf 17046741118) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 140752723279892) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 8117414150532183326740) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781943) (lf 999917877283504216) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845205) (lf 8855464071760653877294) (lf 12684845205) (lf 12684845205)) (node (lf 101717107974313) (lf 140754334122032) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564335777) (lf 8191291199919214952470) (lf 14564335777) (lf 14564335777)) (lf 3260685)) (node (node (lf 1368103) (lf 1144014369366933558) (lf 1368103) (lf 1368103)) (node (lf 6778593349) (lf 6493929530858903093260) (lf 6778593349) (lf 6778593349)) (node (lf 893027) (lf 8560136014899087638560) (lf 893027) (lf 893027)) (lf 3440987))) (node (node (node (lf 1384601) (lf 1144013270325116980) (lf 1384601) (lf 1384601)) (node (lf 11142328842871013457934) (lf 9372081028500401651824) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1712329) (lf 990896381156360206) (lf 1712329) (lf 1712329)) (node (lf 974947) (lf 1153049059767681072) (lf 974947) (lf 974947))) (node (node (lf 12147925139) (lf 1135026961187028999) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 1022413882771505178) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350219) (lf 8559982887014198624278) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056379) (lf 1153042464174211142) (lf 2056379) (lf 2056379))) (node (node (lf 990879889287708812) (lf 117659824472116) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227824150620029098) (lf 1022439173821022268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731139018789) (lf 8560009910810986151962) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)) (node (node (lf 8486285992611741450374) (lf 1135009369001230394) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503777987) (lf 1153022669072302092) (lf 15503777987) (lf 15503777987)) (node (lf 1941675) (lf 8191345248612301635616) (lf 1941675) (lf 1941675)) (lf 3457387)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 131956831289446) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 6789077437138304417806) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 8117504231320823922724) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 1135009369605242938) (lf 3154239499) (lf 3154239499)) (node (lf 1450033) (lf 1022405085873045518) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 8191029990041315360788) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 8560226100085774745656) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 138547525812344) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091751) (lf 1044959918857977888) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523604055) (lf 7674638250666331865110) (lf 8523604055) (lf 8523604055)) (lf 141304358953151)) (node (node (lf 270353) (lf 1026919679140855860) (lf 270353) (lf 270353)) (node (lf 105015911309487) (lf 140752723673156) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608413863) (lf 8560289133987883630618) (lf 128108608413863) (lf 128108608413863)) (lf 3440955))) (node (node (node (lf 122887) (lf 837765197262700590) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 9371972927815693402198) (lf 12550758539) (lf 12550758539)) (node (lf 6241787917) (lf 6936696425724523053070) (lf 6241787917) (lf 6241787917)) (node (lf 2089199) (lf 1153042462026727462) (lf 2089199) (lf 2089199))) (node (node (lf 11879456911) (lf 16107217008) (lf 11879456911) (lf 11879456911)) (node (lf 3959840803) (lf 1022408384810631188) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 6936768486617095995412) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1153035866433257532) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 11677925422) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 1022438072832983078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248805081) (lf 1153024868766679062) (lf 17248805081) (lf 17248805081)) (lf 3293443)) (node (node (lf 88255274414891845003001860) (lf 131953610063926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175925618933792) (lf 1022439175968505948) (lf 175925618933792) (lf 175925618933792)) (node (lf 132506789404901) (lf 1153018272367902752) (lf 132506789404901) (lf 132506789404901)) (lf 3260753))) (node (node (node (lf 79791760605869320014184452) (lf 837768495663366196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906349197) (lf 9298194966416557129828) (lf 15906349197) (lf 15906349197)) (node (lf 16040648847) (lf 1153018271159943182) (lf 16040648847) (lf 16040648847)) (node (lf 132506789224625) (lf 1044939578966605872) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 1026938371710943318) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 1022420479572934678) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384969) (lf 8117504222524730900500) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466164312) (lf 1044957172092174430) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832607387) (lf 1035923579860729902) (lf 14832607387) (lf 14832607387)) (node (lf 101717040857240) (lf 1022424879901212728) (lf 101717040857240) (lf 101717040857240)) (node (lf 999920078052524192) (lf 8191345243114743496726) (lf 999920078052524192) (lf 999920078052524192)) (lf 3227925)) (node (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 8117243009348296425484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 999903581619077152) (lf 909411) (lf 909411)) (lf 3342685))) (node (node (node (lf 1006739467) (lf 1026920779524898870) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 1022399588180606988) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948553) (lf 1153029266276384782) (lf 16174948553) (lf 16174948553)) (node (lf 679987) (lf 8191201146618365050936) (lf 679987) (lf 679987))) (node (node (lf 3691175955) (lf 1035953267681312868) (lf 3691175955) (lf 3691175955)) (node (lf 6936804533563976614036) (lf 138001461231642) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029675210) (lf 6936696430122569564182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675216444) (lf 1153043564356943952) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990895282853150860) (lf 131953475846196) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9224227823600260169882) (lf 140754334220348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132901) (lf 8191147086930162090010) (lf 130307766132901) (lf 130307766132901)) (lf 3408175)) (node (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 8191237151226128269324) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 1153043561135718432) (lf 1958059) (lf 1958059)) (lf 3441009))))) (node (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 125358956118106) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1153042460281896972) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 6789194542823244169252) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 1135007170716205110) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 1022413881831981068) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 8560262105793049591822) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 990896383974932536) (lf 2007251) (lf 2007251))) (node (node (lf 819738705199775878) (lf 1144039658738401380) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002857885867424645268) (lf 1044959918455324698) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 8117288050842128351254) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 1153043564893814872) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6375612439) (lf 8412679166894570913844) (lf 6375612439) (lf 6375612439)) (node (lf 8389107765) (lf 138003474792540) (lf 8389107765) (lf 8389107765)) (node (lf 9003074085041039229092) (lf 936853186433122330) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424565))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 8191029986742780477454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584210991) (lf 8560081975002093977638) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 14362402902) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 1022425976594284558) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038389123694614) (lf 6936696429023057936404) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 8560280143281303289912) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 7896017207143898185774) (lf 10805780631) (lf 10805780631)) (node (lf 135802102669463) (lf 1022420480512458788) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587351) (lf 855785094336938006) (lf 17114587351) (lf 17114587351)) (lf 9445881521099734106334)) (node (node (lf 3422871587) (lf 1080962874669400116) (lf 3422871587) (lf 3422871587)) (node (lf 1144019321196298414) (lf 1044959921408114758) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9076843046387410583718) (lf 7674584212968361459744) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3350935))) (node (node (node (lf 1237127) (lf 1026916381478387758) (lf 1237127) (lf 1237127)) (node (lf 11476967565) (lf 9372026971011221946454) (lf 11476967565) (lf 11476967565)) (node (lf 14966989003) (lf 8117288046444081840142) (lf 14966989003) (lf 14966989003)) (node (lf 13577312605488510992464) (lf 8191183127821809025072) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879587985) (lf 983047) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 1022425976996937748) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 7674674278363839266836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 1153043563014766652) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373275) (lf 963865985822670894) (lf 14698373275) (lf 14698373275)) (node (lf 8120639543) (lf 1022424879364341808) (lf 8120639543) (lf 8120639543)) (node (lf 14832836817) (lf 999903580947988502) (lf 14832836817) (lf 14832836817)) (lf 3178761)) (node (node (lf 15369281699) (lf 8855401025763917086774) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 140753059471464) (lf 13624713411) (lf 13624713411)) (node (lf 1080992019110461640) (lf 8191183119025716002848) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211609))) (node (node (node (lf 1187973) (lf 981883683873701940) (lf 1187973) (lf 1187973)) (node (lf 1062952877562298508) (lf 1144039658134372452) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1071978771065159822) (lf 8560117990604973473806) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9445818464107209818288) (lf 1153030368069730352) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161240211) (lf 1135024762768031830) (lf 14161240211) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 1022435872735952918) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133398278171) (lf 6493947550754970746902) (lf 51133398278171) (lf 51133398278171)) (node (lf 1024123) (lf 8191291225207982391364) (lf 1024123) (lf 1024123))) (node (node (lf 14832377997) (lf 7896026217641687826484) (lf 14832377997) (lf 14832377997)) (node (lf 11585104750433446281258) (lf 1044959920468590648) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 827491) (lf 6493974574551758274586) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 100616656707747) (lf 8855401027962940342330) (lf 100616656707747) (lf 100616656707747)) (node (lf 12027736542807803314182) (lf 8560009903114404757516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811051) (lf 8560172043696106668064) (lf 811051) (lf 811051)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 138553095848026) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 7674512145478718750734) (lf 7047094345) (lf 7047094345)) (node (lf 925805) (lf 8117396144929766834212) (lf 925805) (lf 925805))) (node (node (lf 13624369291) (lf 963872583899070522) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904783) (lf 1022431474018287628) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569923) (lf 8560289127390813863950) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 8191237175415384080440) (lf 2023635) (lf 2023635))) (node (node (lf 963870385950048390) (lf 1135033558995271782) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437233557518980268054) (lf 124807321747488) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1810651) (lf 7674584207470803320854) (lf 1810651) (lf 1810651)) (lf 14093884496544902529118)) (node (node (lf 6375563279) (lf 9298122882434240004148) (lf 6375563279) (lf 6375563279)) (node (lf 1548475) (lf 17181925566) (lf 1548475) (lf 1548475)) (node (lf 1892455) (lf 140750240301082) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 1433771) (lf 139654889193596) (lf 1433771) (lf 1433771)) (node (lf 1794251) (lf 6789095451536813932558) (lf 1794251) (lf 1794251)) (node (lf 16175194343) (lf 7231952430489609371686) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 14630838362) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849681) (lf 1044959917650018318) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610110881991) (lf 8191075026037589147668) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 1153049060304551992) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 102266258800686) (lf 12416393365) (lf 12416393365)) (node (lf 105015642742935) (lf 1044959919126413348) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587355) (lf 8117396137233185439766) (lf 17114587355) (lf 17114587355)) (lf 9408965512754617893054)) (node (node (lf 11476983971) (lf 9372080995515052818484) (lf 11476983971) (lf 11476983971)) (node (lf 4094107697) (lf 1022439175163199568) (lf 4094107697) (lf 4094107697)) (node (lf 66527500755045) (lf 1153012774809681952) (lf 66527500755045) (lf 66527500755045)) (lf 3522881))) (node (node (node (lf 204807) (lf 1080959577141149742) (lf 204807) (lf 204807)) (node (lf 15906250917) (lf 8855473103149164445786) (lf 15906250917) (lf 15906250917)) (node (lf 14027382927) (lf 1153011674090078222) (lf 14027382927) (lf 14027382927)) (node (lf 141303419363505) (lf 7674692308155511570480) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 16912449543) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1130524462681915412) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1153022669609173012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 140750643249220) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894363) (lf 981880384332185646) (lf 12684894363) (lf 12684894363)) (node (lf 8120639529) (lf 1022439173015715888) (lf 8120639529) (lf 8120639529)) (node (lf 14832771233) (lf 8117450180428713984022) (lf 14832771233) (lf 14832771233)) (lf 3293449)) (node (node (lf 125906229469349) (lf 8855464076158700388406) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161633475) (lf 7674485122781442850828) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110232232) (lf 7674692299359418548256) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342681))) (node (node (node (lf 1253521) (lf 98964972961844) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1144040757646000230) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965257) (lf 8191201123528620867598) (lf 7583965257) (lf 7583965257)) (node (lf 958563) (lf 8191345257408394657840) (lf 958563) (lf 958563))) (node (node (lf 1243006692703223812) (lf 1035947770123173978) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916265447589) (lf 140752723296278) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584816600607743361050) (lf 7674539171474529533974) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072827) (lf 1153043563551637572) (lf 2072827) (lf 2072827))) (node (node (lf 14832607381) (lf 102266661453876) (lf 14832607381) (lf 14832607381)) (node (lf 11585104749883086422042) (lf 1022424880169648188) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 7674566195271317061658) (lf 1859779) (lf 1859779)) (lf 3227941)) (node (node (lf 127005875298467) (lf 9298140900131284402234) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430052551) (lf 1153018271025725452) (lf 14430052551) (lf 14430052551)) (node (lf 1941731) (lf 8560226086891635212320) (lf 1941731) (lf 1941731)) (lf 3539303)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 15301804132) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 5903633721598635327502) (lf 14564270279) (lf 14564270279)) (node (lf 16175177957) (lf 1153024869706203172) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155211) (lf 1080966174210916410) (lf 1155211) (lf 1155211)) (node (lf 8781442908838841073806) (lf 140752723214348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721043) (lf 855766402504769556) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056371) (lf 1153030368606601272) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 1135039056553410672) (lf 5972893719) (lf 5972893719)) (node (lf 11437512780695877238806) (lf 1022435873407041568) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 6789194535126662774806) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544902529118)) (node (node (lf 1288081172219478030) (lf 9371927873127721943092) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 16980091061) (lf 1022438074846249028) (lf 16980091061) (lf 16980091061)) (node (lf 108203214755541699262988326) (lf 8191327230915257237530) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277113))) (node (node (node (lf 1220741) (lf 810743599498428462) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 8486529212276024311894) (lf 11745452195) (lf 11745452195)) (node (lf 5436432397) (lf 1153006176531857422) (lf 5436432397) (lf 5436432397)) (node (lf 17114718439) (lf 999903582021730342) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1022401787740766228) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 855774099086278676) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8191237177614407335996) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 125356003328046) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925158) (lf 124807321796646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248805085) (lf 8117414151631694954518) (lf 17248805085) (lf 17248805085)) (lf 17249050865)) (node (node (lf 55528894308389) (lf 119858981978166) (lf 55528894308389) (lf 55528894308389)) (node (lf 175925887434800) (lf 1130524467245318232) (lf 175925887434800) (lf 175925887434800)) (node (lf 62129454227529) (lf 8117360113933724549152) (lf 62129454227529) (lf 62129454227529)) (lf 3227975))) (node (node (node (lf 598033) (lf 1144009971924451374) (lf 598033) (lf 598033)) (node (lf 12684927117) (lf 1135026961187274842) (lf 12684927117) (lf 12684927117)) (node (lf 13624729743) (lf 855780695753490446) (lf 13624729743) (lf 13624729743)) (node (lf 132507057660081) (lf 936853187909517360) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 17046683655) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 1022401787874983958) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549287205854838808) (lf 1153024868632461332) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577650871) (lf 140751985426520) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832328853) (lf 1026916380605972526) (lf 14832328853) (lf 14832328853)) (node (lf 101717107974297) (lf 1022420481854636088) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248755873) (lf 1153035863883120662) (lf 17248755873) (lf 17248755873)) (lf 3293453)) (node (node (lf 30239724216359) (lf 117660227125306) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 855766401967898636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007725) (lf 1153024869437767712) (lf 1007725) (lf 1007725)) (lf 3473755))) (node (node (node (lf 1646745) (lf 1144013270459334708) (lf 1646745) (lf 1646745)) (node (lf 11142328842871013425166) (lf 124807724097604) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16174948553) (lf 999903580411117582) (lf 16174948553) (lf 16174948553)) (node (lf 974931) (lf 855787295641927736) (lf 974931) (lf 974931))) (node (node (lf 12147957909) (lf 1135026961925505114) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 1022418280818081818) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350171) (lf 1153006177068728342) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072701) (lf 8191345275000580702288) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853200020) (lf 119858847760436) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227824150620029082) (lf 1044959920737026108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 1153009475872096282) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211559)) (node (node (lf 8486322021408760414342) (lf 9372080998813587701818) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044291) (lf 1153024868095590412) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 8560280130087163756576) (lf 1958115) (lf 1958115)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 15436021862) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 6936651389728249266190) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 8560280132286187012132) (lf 1941733) (lf 1941733))) (node (node (lf 11745239183) (lf 1135009369739460666) (lf 11745239183) (lf 11745239183)) (node (lf 7583703087) (lf 1022407284896333838) (lf 7583703087) (lf 7583703087)) (node (lf 52232775720983) (lf 1153003977911222292) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 1153035866164822072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 139647037456504) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091735) (lf 140752723378208) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070935) (lf 8117360108436166410262) (lf 14967070935) (lf 14967070935)) (lf 141304358887615)) (node (node (lf 1319065) (lf 9371972909123995729972) (lf 1319065) (lf 1319065)) (node (lf 140200551866551) (lf 1022431477910601798) (lf 140200551866551) (lf 140200551866551)) (node (lf 135805189808295) (lf 1153043560733065242) (lf 135805189808295) (lf 135805189808295)) (lf 3473723))) (node (node (node (lf 188423) (lf 11678031918) (lf 188423) (lf 188423)) (node (lf 11879669925) (lf 8855473100950141190230) (lf 11879669925) (lf 11879669925)) (node (lf 6241689613) (lf 855771899660337166) (lf 6241689613) (lf 6241689613)) (node (lf 17114718383) (lf 6936804530807277813808) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 16107044871) (lf 14026940559) (lf 14026940559)) (node (lf 3959840787) (lf 1022413882368851988) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 7231916391796985692180) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 1153040264479834172) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 138550143057966) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 1044959919260631078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967054497) (lf 882809990636142614) (lf 14967054497) (lf 14967054497)) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 12214796342) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 1044959922884509788) (lf 1597507) (lf 1597507)) (node (lf 132506789404873) (lf 6936804522011184791584) (lf 132506789404873) (lf 132506789404873)) (lf 3408215))) (node (node (node (lf 1187975) (lf 12080021509) (lf 1187975) (lf 1187975)) (node (lf 846773498378748044) (lf 9371981942711529554020) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 16040845455) (lf 6936804512115580141582) (lf 16040845455) (lf 16040845455)) (node (lf 141303419117745) (lf 140750240481328) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 1035945571099918422) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 124807321665558) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 1153035863748902932) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164280) (lf 140752388079710) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805747853) (lf 9298239972726016966702) (lf 10805747853) (lf 10805747853)) (node (lf 833265998702641304) (lf 1022431476971077688) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1153043565163249824) (lf 1153042460952985622) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3277077)) (node (node (lf 88859811084653856798556166) (lf 131953878499386) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 6493974566855176880140) (lf 125357547602052) (lf 125357547602052)) (node (lf 1007727) (lf 140750240350240) (lf 1007727) (lf 1007727)) (lf 3318163))) (node (node (node (lf 1812045835) (lf 1035927978913873974) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 1022401787203895308) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948497) (lf 8117459183229922230286) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 8560136028093227171896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838921751) (lf 1080989263955099748) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759972) (lf 1022424877887946778) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 855771900197208086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050138345532) (lf 1153049061915164752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214813719) (lf 12080578612) (lf 2214813719) (lf 2214813719)) (node (lf 1548349) (lf 124807724646468) (lf 1548349) (lf 1548349)) (node (lf 134705812644037) (lf 1153018271965249562) (lf 134705812644037) (lf 134705812644037)) (lf 3457327)) (node (node (lf 2751782949) (lf 131955757547606) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1153029266142167052) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 1153049058693939232) (lf 1859787) (lf 1859787)) (lf 3457393))))) (node (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 126458467762266) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 5534689832924518449166) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 6936768495413189017636) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 1144014369970962486) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 1022418279878557708) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 1153040261392826382) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 999903583229689912) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 1080990363466727526) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1499191) (lf 1022413883174158368) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 8191075027137100775446) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 1153043565162250332) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6375612431) (lf 8486466143189543338036) (lf 6375612431) (lf 6375612431)) (node (lf 1423205656064114740) (lf 124809469476958) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8707908163813707907236) (lf 972881983452151834) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 139654083887216) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 8559964868217642598414) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 1153018272770555942) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 14630469637) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 1022431474152505358) (lf 11879702673) (lf 11879702673)) (node (lf 122610110882003) (lf 855771900062990356) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 1153042463234687032) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 8855247898978539700270) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841255) (lf 1022424878559035428) (lf 105015642841255) (lf 105015642841255)) (node (lf 2089183) (lf 7305739397988488773654) (lf 2089183) (lf 2089183)) (lf 9445881521099734106302)) (node (node (lf 11208532131) (lf 9298239976024551850036) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044470) (lf 1022435876628267088) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870067985174806694) (lf 8191093047033168429088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425))) (node (node (node (lf 1368199) (lf 1080959575597105157) (lf 1368199) (lf 1368199)) (node (lf 12684976269) (lf 1135024762164019286) (lf 12684976269) (lf 12684976269)) (node (lf 14027415695) (lf 8191075022739054264334) (lf 14027415695) (lf 14027415695)) (node (lf 13577312605488510992432) (lf 8560118009296671146032) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027071633) (lf 1106040) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 1022431474555158548) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 8117396136133673811988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 1153049060572987452) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 9298122879135705120814) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279136297) (lf 1022431476434206768) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248788697) (lf 1044939577221775382) (lf 17248788697) (lf 17248788697)) (lf 3211529)) (node (node (lf 125906229436579) (lf 963870383869182006) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 5460875833932270125068) (lf 14161584323) (lf 14161584323)) (node (lf 1080992019110461608) (lf 8560118000500578123808) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227993))) (node (node (node (lf 1253509) (lf 1026919680013271092) (lf 1253509) (lf 1253509)) (node (lf 1062952877964951692) (lf 9298240003512342544486) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1071978771065127054) (lf 1153022669206519822) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9445818464106941382832) (lf 8191291214212866113584) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7748434236364146507923) (lf 1135024762902249558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1022438071759241238) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961290) (lf 6789095455934860443670) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040507) (lf 1153035866970128452) (lf 1040507) (lf 1040507))) (node (node (lf 14832607393) (lf 8043600170231632674868) (lf 14832607393) (lf 14832607393)) (node (lf 11585104750433446281242) (lf 140749837197368) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 843875) (lf 6789122479731647971354) (lf 843875) (lf 843875)) (lf 3490079)) (node (node (lf 127005875314855) (lf 963872582892437562) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 6125057699778824273932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 7674737335355692335136) (lf 614443) (lf 614443)) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 139652607492186) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 8191020979543525720078) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 1153022670682914852) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 981886982408585274) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1022438071088152588) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569875) (lf 1153043559927758862) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 1153029269094957112) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1144040758115811430) (lf 1253401) (lf 1253401)) (node (lf 11437512781245968695334) (lf 138001461280800) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980353243) (lf 7305658333195195957270) (lf 16980353243) (lf 16980353243)) (lf 1720444884832141422)) (node (node (lf 6375530511) (lf 8486484157588052852788) (lf 6375530511) (lf 6375530511)) (node (lf 16980091067) (lf 1022425980218163268) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 8191246166121964421146) (lf 57731273252903) (lf 57731273252903)) (lf 3473719))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 1400995) (lf 8855419057754612645974) (lf 1400995) (lf 1400995)) (node (lf 1663115) (lf 855768601125404686) (lf 1663115) (lf 1663115)) (node (lf 17114734831) (lf 8560118003799113007142) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 15301640197) (lf 5435957261) (lf 5435957261)) (node (lf 16174686377) (lf 140752723230734) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 8560009907512451268628) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 936853188714823740) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 9371783754641110941742) (lf 14563877013) (lf 14563877013)) (node (lf 135802505322647) (lf 140752723410980) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587351) (lf 8191183113528157863958) (lf 17114587351) (lf 17114587351)) (lf 141304359002353)) (node (node (lf 12013854883) (lf 102266795671606) (lf 12013854883) (lf 12013854883)) (node (lf 4094107681) (lf 1044959922079203408) (lf 4094107681) (lf 4094107681)) (node (lf 66528037642343) (lf 6789194540624220913696) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 598023) (lf 95666438078510) (lf 598023) (lf 598023)) (node (lf 12685025421) (lf 1035947769116541018) (lf 12685025421) (lf 12685025421)) (node (lf 14966988943) (lf 1153012773601722382) (lf 14966988943) (lf 14966988943)) (node (lf 132507191877809) (lf 8191201142220318539824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 16912539772) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1022439171136667668) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 855787293226008596) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 999913479236993104) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832378011) (lf 9298140893534214635566) (lf 14832378011) (lf 14832378011)) (node (lf 8120639513) (lf 1044959919931719728) (lf 8120639513) (lf 8120639513)) (node (lf 17248788641) (lf 1153030366324899862) (lf 17248788641) (lf 17248788641)) (lf 3195149)) (node (node (lf 15369412773) (lf 9298239977124063477814) (lf 15369412773) (lf 15369412773)) (node (lf 8338874188302428700867) (lf 8190993956846249820172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992018976014504) (lf 8117414157129253093408) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359067))) (node (node (node (lf 1384593) (lf 1135006071070359604) (lf 1384593) (lf 1384593)) (node (lf 61026184060967) (lf 9372081023002843512934) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965201) (lf 8560136005003482988558) (lf 7583965201) (lf 7583965201)) (node (lf 958547) (lf 1153042462697816112) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 1080983766396960858) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 1022405086678351898) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825607806998102042) (lf 8117261029244364079126) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 1153049061109858372) (lf 2089211) (lf 2089211))) (node (node (lf 14832607373) (lf 8412553066105004310580) (lf 14832607373) (lf 14832607373)) (node (lf 105016045559963) (lf 1022435875286089788) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 8117288053041151606810) (lf 1859747) (lf 1859747)) (lf 3260709)) (node (node (lf 127005875364007) (lf 9298185936127558189114) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 855785093665849356) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 1153035864554209312) (lf 2056429) (lf 2056429)) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 138553766936676) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 6124994650483552600078) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 140750240383012) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187981) (lf 102263507845178) (lf 1187981) (lf 1187981)) (node (lf 8781505959783715651726) (lf 1022399588314824718) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106587207) (lf 7674521155976508391444) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 8117504242315940200504) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 1144046255808168048) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091763) (lf 1022438072430329888) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087639) (lf 6936768487716607623190) (lf 6376087639) (lf 6376087639)) (lf 141304358953199)) (node (node (lf 1318945) (lf 8486529193584326639668) (lf 1318945) (lf 1318945)) (node (lf 16980091061) (lf 1022439174357893188) (lf 16980091061) (lf 16980091061)) (node (lf 131407277777095) (lf 8191345245313766752282) (lf 131407277777095) (lf 131407277777095)) (lf 3359035))) (node (node (node (lf 1351813) (lf 819750798753185838) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 8855464093750886432854) (lf 12550791339) (lf 12550791339)) (node (lf 6241787973) (lf 6493974567954688507918) (lf 6241787973) (lf 6241787973)) (node (lf 1958119) (lf 140750240399398) (lf 1958119) (lf 1958119))) (node (node (lf 9731956877) (lf 15436144742) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 1022405086275698708) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 8117306064141126238228) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 1153029269363392572) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576596) (lf 126455514972206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925142) (lf 1022424878693253158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967087265) (lf 8191201127926667378710) (lf 14967087265) (lf 14967087265)) (lf 141304291885296)) (node (node (lf 10773132748219717271556) (lf 125356540198966) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 175925887434784) (lf 1022439175700070488) (lf 175925887434784) (lf 175925887434784)) (node (lf 66527500738633) (lf 8191147090228696973344) (lf 66527500738633) (lf 66527500738633)) (lf 3457357))) (node (node (node (lf 598041) (lf 819754097153851444) (lf 598041) (lf 598041)) (node (lf 15906349221) (lf 9372081016405773746266) (lf 15906349221) (lf 15906349221)) (node (lf 14966939791) (lf 8117360104038119899150) (lf 14966939791) (lf 14966939791)) (node (lf 141303419314385) (lf 990896383438061616) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 17046757502) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1022405086409916438) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900403601495359512) (lf 999903580813770772) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528305946681) (lf 999920076306759772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12684845197) (lf 9298185929530488422446) (lf 12684845197) (lf 12684845197)) (node (lf 833265998702641304) (lf 104465953480760) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17248690337) (lf 8191327228716233981974) (lf 17248690337) (lf 17248690337)) (lf 3178773)) (node (node (lf 56628540153895) (lf 119859250413626) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907571876035) (lf 7231799293808627335180) (lf 125907571876035) (lf 125907571876035)) (node (lf 893003) (lf 936853186835775520) (lf 893003) (lf 893003)) (lf 3490139))) (node (node (node (lf 1646761) (lf 837769595309211702) (lf 1646761) (lf 1646761)) (node (lf 11142328842320922066958) (lf 1022395190134030348) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1974481) (lf 140750240202766) (lf 1974481) (lf 1974481)) (node (lf 974899) (lf 7674692312553558081592) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 1144034161180262490) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 1022420479841370138) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610245066907) (lf 6493974572352735019030) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675347548) (lf 8560280156475442823248) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 990895282853200012) (lf 125356405981236) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227824150619963546) (lf 140750105632828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280612) (lf 6936768489915630878746) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863)) (node (node (lf 8486322024707362447494) (lf 119861129461846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15503909063) (lf 999903580276899852) (lf 15503909063) (lf 15503909063)) (node (lf 2056431) (lf 1153042461624074272) (lf 2056431) (lf 2056431)) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 138553901154406) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 855766402102116366) (lf 14564335817) (lf 14564335817)) (node (lf 2072813) (lf 1153042461892509732) (lf 2072813) (lf 2072813))) (node (node (lf 783705509597364358) (lf 1144016568994218042) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583703081) (lf 1022413881966198798) (lf 7583703081) (lf 7583703081)) (node (lf 48934106488855) (lf 6051252713483388846100) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8191327247407931654200) (lf 2007157) (lf 2007157))) (node (node (lf 5972959257) (lf 1144052852743716988) (lf 5972959257) (lf 5972959257)) (node (lf 135802505339063) (lf 1022408385884373028) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827035) (lf 8191147084731138834454) (lf 1827035) (lf 1827035)) (lf 141304358756543)) (node (node (lf 1319057) (lf 8855473082258443518004) (lf 1319057) (lf 1319057)) (node (lf 140200551866543) (lf 1022435875957178438) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 1153049058291286042) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506491))) (node (node (node (lf 319495) (lf 11678048302) (lf 319495) (lf 319495)) (node (lf 12685025451) (lf 1035945570093285462) (lf 12685025451) (lf 12685025451)) (node (lf 12249124504285802479684) (lf 7231844330904412749838) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1958063) (lf 855785096081768496) (lf 1958063) (lf 1958063))) (node (node (lf 10805715085) (lf 16107233392) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 1022418280415428628) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 7674638249566820237332) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 8560280145480326545468) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111123) (lf 139649654702126) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 140752723427366) (lf 1515577) (lf 1515577)) (node (lf 17248805073) (lf 936853186164686870) (lf 17248805073) (lf 17248805073)) (lf 3514795)) (node (node (lf 10773348927599102173188) (lf 138550679928886) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4765294659) (lf 1130531064583618652) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404841) (lf 855785095008026656) (lf 132506789404841) (lf 132506789404841)) (lf 3424599))) (node (node (node (lf 1253511) (lf 12080685108) (lf 1253511) (lf 1253511)) (node (lf 1062952877965000868) (lf 9298240002412830916708) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1071978771065159878) (lf 855785093800067086) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9445818464107210014928) (lf 8191237171017337569328) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 1080981567373705302) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 1022424877619511318) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311374549144) (lf 1153042460818767892) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466033208) (lf 140753059168360) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12684894357) (lf 1135002771931463726) (lf 12684894357) (lf 12684894357)) (node (lf 101717040758936) (lf 1022435875017654328) (lf 101717040758936) (lf 101717040758936)) (node (lf 1153043565163184288) (lf 8560289131788860375062) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3293461)) (node (node (lf 88859811120682653817520134) (lf 12483231802) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125357748953220) (lf 7231844329804901122060) (lf 125357748953220) (lf 125357748953220)) (node (lf 909387) (lf 7674728328156437577760) (lf 909387) (lf 909387)) (lf 3514795))) (node (node (node (lf 9597722763) (lf 1080963975187660854) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 1022405085738827788) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1153030365788028942) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1153024871048380472) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 125353252028516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 1022431474957811738) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029609626) (lf 7231844335302459260950) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852565098911132447113276) (lf 8191345279398627213400) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214813711) (lf 138550545711156) (lf 2214813711) (lf 2214813711)) (node (lf 4094124085) (lf 124807858864198) (lf 4094124085) (lf 4094124085)) (node (lf 134705812644005) (lf 855785094605373466) (lf 134705812644005) (lf 134705812644005)) (lf 3309873)) (node (node (lf 3288670247) (lf 14362280022) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 8191291194421656813580) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 6789149506826970382372) (lf 1859755) (lf 1859755)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p29383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b8e3728fc10df112a6254869c9c7338e42c78ee2a0930adc17050398f1e4112765c033006e40e2764c2c107160c0a69ececb1d92127c69e5047806600dc154822d04c1411615a8341061d410e2fd8664a0831df43ce4807902611fc4034f459e8a19f281fc5230ac11de64148778a07b07f459e5027a04e016a81dc63108ee197a81cc231205d38b601980370cc217ec1304dff806e00e46ff8e2f0ae638b281bc62d0b4140d67568e0f0ae63a3a819cf430f4d40c61638334a05f0e3413247e58ffe1f92816c6ef0de60a141d4502b8c4e16423a4c80b0e92016a804c4712012016a806c05b201a06da814c7e31026207a80ac27f03e51d8e40a8762902f04c480a4805903a201433e474b8e96016a3acc8170eb1409e3a78746a04b0fe4234502388fa01e2810c311105a407e409878ca03b1aac80dc813100f201c33e4783903a1e0a3e3c80b0f8d1d3e40b874ea0330ea419a5017826640560628078a027031c03c5011812e098a4b7c385070225ba807c05b037240363b587468e971d2c07687f50eb9402e26c8f7b80b63dec3e450098e92202c3dc5007856201e23b6c80b0ed9401605e80789e333c641da5003826a01e27fdc3691ff613ba800c33d066a037409381069fff08140db4ffd8de218ec216872d0d1a13ea7f9c6f109fe13f42fc8ff29e430e347904fb98dde18f47dc4ffb8f421ebc3ec4ff98dd63c527edc229036d1c9e7ed87268f7f204c3df48278a321c4a3f5c7af0f411e3e3c787978ffe1faa387c8270f2e1b9c387867706c93fde37386c10e1d3fd67a188189fe71a343964f8b8dd63e2a7a7c6eb02763c6c1b385e71e9d3fc635f86270e193fbe0f782949fdb17f434b85009fd710b43034fe98b56191a7f3c21f06c13f9620e80789f631bcc78883791e260b341678fb09fc73dec02d4f118de6181411c823b1e213f8624084a29fbf1bcc1cf872a9fbb166c2e547438c461d0a7edc68f06e51fce311870c8bd31fcc2f44fd98c5e1c927ebc50b0e0a1a1427d4fd58d9a1c927d7c6e50d821c4240dc6f30d360b341678faf0a051cf639e881a9f331ba421486131f313f2e11b86069f4f1bd439b47438dd23f2c3a18fa68f9f1bcc11b839f0c7a0dcc347872c8e871f3c38687430cd6206437b4fd390521f3a7d3c6e909d613a42ef8fa69fa30fdc7864fcf903620743d44fcd9f8a181a7e5c6e5104e20ac3a1873d10321f4427584e90bae19bc37b44cb81ba0432262c4cb0d1a13127e4c6e70d861c3a7e3c6310c0d3f16217842b00513f0e37386f71f833e447de4fbf87ee1b442d3846908be0a3c05e809e9f7b1b9c35f86270e1d3eee2b5863707ee1b442d34fb9873e1c9a7dbc3a10e4d3ed62b5856f03e51fbe2f4881910521fba3ebc6191ed2097c15481f28e7f1cfc3eb4fb3903a1f427d8c4331f5f10c40144f3f9e7e1f427d6c08d079a03940144fab871e187c12f4fa98fd220b27d3c6750e193e962b6856f00511c4e37387129f4720843dbc7ff0f6d3e8623584649f3f191c7cec81b103a1fe27cdcf170fed3e66415873d0fa2209c3a188190a0e1bdc33784e69f2f188c7cac6e70e1d3e4e11b82969f233e0441347e990261fa27c7c22704e13e36416870c86b70d6c2f44f7f81820aca38ac7151efe09c27c5c2b906c93e2609481048e1b1b9c3864f87826a0d827c2c227053a09c27c1c7cf1f0320a440c477d8ffe1df213bc6e7044e09dc38a8f7f8efa1ffc4174f7d81aa03da7bdc7f50e953de6165869d01c20cda7bbc0470b320a0c0f94305806e08440d381d085f70bec34383049eeb011c109827f03e1036e24384fc81b3036c06c869c9ee70b041b94f71820a1b540834f0d8da63c32257c68f0d36130a253c4a7095e1a727b7cf6f1b5e083c6dc4f6f841608346e34f6d806a04b403c4f6b8b36105c7ae4f698426084412f4f679ece37942028dec9ecf10342048dde9ecb1bcc11886069ebb011c7ae4f63808e085403c4f61874618f41d34f5f82a2055c6524f5d83ea009c1fc4f5b8092105c03c4f599bfa190c6f74f57829205341814f5582ba058c18146578842195c2e6476b902e1daa7a9c211008e069c0fa47b3902a1eca7a8c6e51ea213ac1b387cf0ce21d0c40c86fe9ea31b943cb879f0e861cfc40c87d709d213ac33785d70dfd3d3e33d84ec9e9b08c4132815906f13d2e37386c30e293d2621080789e8f20643a1879710060d942f2867c8ba7174c2ec867d06ca3d1640388130f353cc6378851f1e613d0e41487969e831b9c15c86c306da3cbc3874f3f8e7a20aa787cf0f0a053cf61a083b69e770b0418145838ad2160a3d6c6d50d391d063a087ac9e7304ec1b64f3781fa064279ac6fd0bb20d92799c6f1090e14a4798c42d09f53cae37884870a5210b42814f278dce3cc23ccc6e71e561d0c40c8f270f321cf44158f318e221c4c33585d10df13c9e1b386711e4d3cbe4158f2d903a1e62795c6e70f2e209c1b386770e213ca615b83649e4f0da42ec86f89e4b10742e64f238dce1f3c3e887430e7a206441586f70ba21c32790c23106ed1fc616383aa86b720743f8435986b601cc1ac4f1f8d42184c37c4f1d8d4a0d2c36f4f1b8dd204ec1b44f198f4e3c5e41488269e2b1b0c3884f138a021a6c1bc4f118a023c3e246848f00513c362b5863903de169a2e3c6cf0e5917162e280770b8d) (ReplayFast.packedGroup 6 0x1f6c36f50fd8d42288a87dc747103143e63028262a1ef12044fe4fe181fa1b247f050f585720d9a879c12902151e1e3c3867c8e4f18f411b8726a1e3179c27750ef9f0613aa876c13106bd43ae16082fe9aaf0e348494c839aae060c641425784ae181a874c1250209439e3ac8744a1cb073c871c61d0b1543860a28fb0a1bf1f6c3cd50dd84620dca86dc2c10d3943661bc82370755435e415873d0ded435630786a70ded434e1188f72a1a3130c2a2845ea19f070c12f50cd87ee117a865c3c707b1432636586350e49431e2d4859e9e473c8c27385d70bbe1bdc7c8870ca18b1cfc41887108f5f1ebc3dc4e959d2a127c69950c38b52430626786daa17f3e4437c50bd83a60f842d350bb856e0e0c85cc6f9216f3fd41b350b58c6a1b2c20a90b38846167a858c17d1a9142be2888700a15b085c0f850ab81ba3dc2854cfb309cd429e30d86ad0e0142961c883a6a1471eec40650a1867e0bf284fc085013d427639e880ea137086c1af5099824e041284bc6a30b5a1b7284ac2c1212708c41bc509187160de2847c05b0ee6076a846c23706e5422684484eaa117073c17e4f059e0a3c2a844cf830dfd421e31e8fd4a10b08b430350838c261bda835c42d20d54206350907f8c26141c83d8f830ded41f6216850b09f541ee240850720f310a427350778c76149c392506b8a1a13ea815c6cd0a5e3efa812c2210b91405606e8104a00310a42754fff898a130c24581049ff7147424384fa9fb7089c1b64fd7844217327dfc63b0e4911862fc84609e0b3aac36c8f049f6f0f0c1fc4f5f8b5a1b6a7a6c6371f7d3ce602090789e6b010483b4f298dd63fea38ac6e70e293c5610d835c9e271bcc7a64f0f8dca3cd2043c043010d20a600a9024903b417480047d7808e1f5a2eac6f11e1d174e2ea85d2902f1bc47eb47278dde1c9a13bc62b04ed20563798f1290271bac79c48118ace41aa405c6ef1f6d20263758f289007159c81547ff808e40523fec21f102d1fd60178fda8fcf00bc7ff47e38dce3c523f0c14b1ebd16562b3859486d31bac1b445758aca15d22c8c5670b2106f601781bc837300bc0dc41bb805e06ea0dbc02f036d0f5601883d4812700ac04940ff807a03fa077c02d01dd077601f81dc83bf00fc0ef41db807e076a078c02d01e106fe01781be83c300fc0f040ed805a03b21f2c04107c90f9e02083e687c701041f143e980820fa2388c6e70e21164e2b385928fbf20743f0474790521d1a3ddc8290fcd1e2641487888f631fd43d8476f8fea1dba3a9c7f50ea51ed63fa87ba8eb7202c3ad47af90161ed23c8c7af0f211e1e3d787868ecf1f7c3b345e98ffe17a23eec7ff0ff91f6e40988108f0b204c3c247cd90261f8a3d2c7a50fb51dfe3d287cc8eef1f743bf47738fba1dda3b8c7dd0ee11ce640a87388e9b20543b9467d901219f23a3c8030cf9016e3a6805a8e8b1d1c02d473b8e8a016a005c73b00151e863d087af10661c323e8c51902760d9c33d86e706d2179c33b85e10e1a20ac40e87d109dd0d96375836486db1bac1b643678dd60d9a1b5c6eb06d51bde37286f68dff1b9437f46fd8dca1bf278fc6e51e3d13ae37484ea89df1ba427744e78dd2139a274c6e909d113b637484ec8aef15942bb505f8ada417a7c4c0451f1140de2b590369e431bcc7904fd98dde3f627fec52d1ff93f7e31e8fde9fab1bbc7ea4f71808a3dc27bbc2131eed3df601a8f7c9f5708c47d544cb808a132a06dc6f101b53dce3798f729ed7085c7b546578446195a0f8c04703e107ce02381f283eb011c0fa41f9808e07e21fcc04907f11ca637787288e571bbc39547258dde1c92396c6ef0e59171e37785c683ef011c0fb44ff8de213fa27ec6f109f90dee379837a8a071bc428144fb8de213ea280c6f10a011c163768704836315bc0d843cf8ada0f3a2d3c56b0b4d041e022810682130114084410d808a0432085c0450215027e021809e81ef00d407b4105808a04122c2c5690b0916262b485888b4b15ac2d245a38ad6168a2d0c56b0b41167e2b5859e83a300dc0e843d980720f621eec03907b90f6e01c83da87bf00e41ef43738de60dca1bac6f306e90dde379837686f31bcc1bc45878ad2161a2c5c5690b151c2637687088e0f1bb438347038dda1c0a380c6ed0e01419e3729066803300dc00c50478c32411a7f6c6f11fd93ed60238fb48e731ce40055079816a41da6fec3b31bf941de1ff9008810f027c04380890c0d03ae02d80eb0eb21d1a83ac3f90ada0f2c34e50738d3a039c04750718bfe08ec11c869d20df12242458028811f17fc2fe808f1f4941b66ea8e7f0766394a835c6270b2541a602180470529419e37486eb13d9419602484c4a0c715942b38a5a9ddf31dc1368e369c7338e47775025804210bc812506184620e340a58262a0bf105420d83ce8033018400c81d0a0bb0114023833ca0b735bc6828189188941662b386290d8e416282bc22720ad41660ec8592a0af18ac387c6e50e1d4156353860f0df31b9437c478d90261e341885053a03e207a828c035006e2b0459282dd16a9413e318847708cd37fe1a08e8a8fdb0ad41a085650c521b1c0ec8dff061e16a43c885930f5e1fb2715c1d91c5541361138f8a8df71b9437d4f29844e3ca27c0c63108ee1992387c6f91f021c3a825c5150e193f0641287410769)) (q (ReplayFast.packedGroup 6 0x231445986d90ae6319c17a8c4c9ebb00fc627835d18ce2ac636c88c4955f010463f81290975167609484b50977105426f432b885a11920d7c1af1896049401f8c4f008231fc5588aaf065612ec2ce84c1a3ae041225dc03f189e010463f8ab1155e43a4012802301be07d425d807707f10cae0d78c4b024a00fc627804118fe2ac4557832d06620cac1908f790976041a0d7c03f189e010463f8ab1155e06bc25d8f5d09820cb463b44c1808231fc55781af156200fc627859d23ae043425dc4bb09821a720d7c03f189e46b419581af247645f4633523b8766316c7ba8c76a35b084c10a8c5b0766319a7aec03f189e010463f8ab1155e3edc63d8f5d1ea63dac6268589192215cc4594f5d9eba0cb419883211ef2041a7aec07500e60fe47ae83cb066246b291cc21503e948de7b891ad02093df60918f7c8b4b084c11085a484730b3411c8372a15b169c856859ea46b162c10e8582a3d71a8c8f5481b8172427a2eac69b103508ee302823904761752919c48109dd43fe3f1834521fe20b2918c39d0b8d48be30785ad214119a685f870c8ccf19a42f58666a45b04940834f839f0613b2915c6f7213a1b6a914c3f72272487c26685a71f12085c01181f08b6308242d8522787c211ac22f5225824e042a911c7bb1031488641087dd0c89206e28184331035487e1fb86d10985412e360904aa43b1cf437c4fb189ee3ec290dc61d04c548662d986daa42f04ec67a513d8de644f290ac42d08bd484e7ca92118bc20d92907c6dd241b1f6c3fd504986964122905c2c706e548262dd862d0cbd481e3178fd4a40b149c864520386960adc402880f0db91e1e8cb82b50f0d480686583d90786130a8ffc5210e491d1e15a8746a3fb10741ed51fb8276455a8fcd033076947de37786cf23eb0afc34e51f3834e07c28eec6230d6e16cc8ee8f94a14320bc41687e50fb615dc36e81b32141478614d91e0a3e31a3c17e51e5a3ca20ba8f7c1cf0c3a097a3efc7df0ff146468c8882ca3db16cc2bb91e90db947ae2d98574a3d31f7c40751e7858a03cc17f51e58fba191a8f1c6a907061be28f0c1b304bd477e2c78f08a20b187488251dd9f3619128edc3291f11476616e81b6a3af038406f869ca3ab008c00f80b9024a027c0f48104a3a70b0c1648356a3a30b3411c837886bb049c10a832106b915e62bc83da8eef18542e544678d62162a230c46108cd16d631a872c8547016c3bb82a28b6300fc01781a30b6207743a687690e7616d40dc51b9a3721da28e7c07722e145560399154a39b1b3c7df51cb8f4e0eda807c6431e1516c601785b10b56403a7cfc60b1f3d47262018748a38f01dc1594fcf9e7a3f3c8e2c60b0d520e1437c51c38da618e40f785a0a3831f743d551bf8be2181412f51bd8c3e0cee357870886670cec3478332a377088c89b51b98e9a07728dbc0e30d3946d606680eca36706ac0e847558afe074202bc05700aa01640db87710ebe1d54002c0ef000a024a8d8c32506321a728d7c59b0b9946b6195869ca35716041ed51a9819e03b28d3c74d0ed146963b8875ea347187430382450b09468634c868b067119ce3398679233f3e548cecf2f06c9466e10c81d09f3f3e7c37b51999f8a45928cbc2b506820b827f2c0391fc946562c083dea327121c26351918fb61b728c7c481141946363a3880c8cef19dc1b2518b825a0bbc1b05189816602a461b518795c6060c5535185825a0c0a8c1c0bb050a40b40435181863a042a8bfc31d22fb049c1af517b94561a944c051798d7e3ef47d48802a2ef039c0145175844e09ca8b9c07f013d45c603a835e9f6f10447db516f8fb620b28b6c1a3036d29ce2868a728f5b1bcc16387ac86ef08c41bb516b8d0e0de28a9c2c722a545a6092810aa2cf18dc0f685a6a2cb18dc3035163831230f28b0c78505c5457e2f9837894e729cc504515d858e0cda88cc23722313ee61cf82371f721a3c1bd515b8d421bea8acc7530eb9455e15b837f06cd455603682b294e7144453951538736454611b837aa23f0a6c1dd510b8d6e1c42884c0fd0d924522393c39f0e4d29ce88f910b221227c409d8527226629ca885d11f2216447c2938a7322a226ec39f8831222e44bc4ae5117858e0e6c88b5151a23e442c36190c484eb074c13a511f8a0a447c51391430e7e41ec29189fca29f184c37e511f8e16447a8a6c0dd020d452e163839d228945261a09147856a0c4288bc237222e42328a2c231071a0dca8a1c83110461c4c38885d10cd61bda8a0c0fd062144fe2fd837aa27b0b1c34e513b8d6e444a899c7d90e7e1fac41891328e2b18ac38a51398c6e1b441fb859ea26f108c2e751358bce0db2884c52321ee4422885d10b0a46290a899c7130e22178433b836ca2630e0c404512f8c561c4a896c6af0e05202e367863d101544ae35c901aa253089c40951278bb21bfa892c22d04c5448e358869ca24318f41cf872ca23f149c513511d839e0c0a88dc38b05824364881511987163dca881c38b22053cf61c28f3ca22f056c1bd5115868a1b7a7a5c2b91e95422e358908aa2271bdc888cf910e2141c68388378a19b18dc866510f8bc6139a886c07f0051442e24091098a0a41e2883c12302093d2e3ec873f0fd620c440985e11e9544160e785848f1f1b1c0ec90590f1e0c3a881c2c106e944062d485a0a1ff) (ReplayFast.packedGroup 6 0x435c7e4530d858a4c3299ac3450db941263529048a66747e4952533185524492997cf4306c944b61ca912ca65b17442ec919ea6571b4c2d35003843e400a994c8050f160c3a993c41f09bd4b6620e92d8a64b068c0dc53238c620aca990c6310cc64c7e2f88464a63b18fc2315195883a465298dc58103a14c66067811b01d94c5e0908748a62b186433152e782424b9a989c0bb213d4c462fd860508d14c3e2f585fb04bd3d261108f48811702340458606a61b0b0c014443f8c2610a4283843ea027049480950db8de6436a985c3850696415484e9096a6130b0c1628fc4a60f355c7b29305828204f47d2530384fa4c0605d8086a5ff3e7432452fd853a191a97dc62504e515f630d857ca5f3451430f86870e114bde0e281b0a5eb0b1c84652f38c16478a8dac11123694bc625e81068f93049c18e810489af3f8c3e484d6a5df0f6496583c508bd4bb695b83f8a36f03948db52eb8346076a974c41500f14b9e36c84d8a5cb0a3c84f52e388360f62970c41d07b1099e21192dc84bb09742f98266a5bf01043a54245848a181a96ec13325554b6e2cc81f30c66173296cc5810b954b5e2cd81f4a5ab04d41af52d3826a4afa968c41707f14b3e02781d0a59b04d4891c42309bd0f8e15f9122877b00941de810709260f8a965c3c308220f62964c6cd0a5e4aa2963c22300f10cbe8eb810686530ca4197869ca58b035408352c3863e0c5c34e52c1843a3d6a395c63b0e554afe1118360a39301048e452bd801e005c03c42d183560b4217ac00d002a01e2173c2f505ce1a72002c74f00094aee1e283daa5730b9c0e842f78446172a174c0f705d20bdc34e52b78c6e168295ac11723514ace25892aca35710748d54f75865a3dd23a5c02d0e954ac6016811b08161d2a957c3bf0b1e0f928bec61922f94ab6094914ca55700cc05f807888a3111c2288606a55318ec39652a78c7e45ca952c37f10114a8e35086f8a54314bc890529f8d860d0478c8f94a37b0e548de445b8c2a40ea144c45508b6181a13ec27d0512181a94ec0cf05ba03ba8d7c07300ea46ba94dc57f06094a6609484b1020d4a5e01f84030b1e016c3b981dea52b009c0e85293819e1ec608d87b101d94a4625c80e1020d4a3e06e8f88a51b07cc00f809ea51707f40d181baa513088c10d8584a50f0bdc1b04f4981923d22942c6af0d5a0742940d28116d54a0e24f8aea96874a0c5a183b316a94a0e1d783b116814a061d78b58a4ff02147d2527b8bfe49ea93ec045008e4682560cac116462d5416f8abe954f0294553527b84ca26941314ab7956e046c58a52798c3e1a0c1cc92778a221c2293ac5af142149ce20f845ea4e3086c8bf48b78ad215ac46388b50b5a22da937c2db023203ba923c56b248e16cc936c5ad1435266e2b4856b132e266c2d78998a4bf039c7d2525ba4b62e642028baea07b497c81e8b2ca4d703bc00481b6a4d30b7c8b652678cb21712564c11f022e2b22932c5ff24c21a5c34c85690ad615bc34180471ed207d41828fa505fe0c840735263816e45ca930c037006609928cdc0ab00fb01f404949a58ad215bc8cd49a1934a2682560d26115820b6455c526185b60b74592518586b246141af525f8412080c58f525d806200bc593525b881a10245c852598346403292bc0ab01662a32002c759000948f691e89fea4ab00b40188ac2a4a702ec928c2850565493e2fa85fd08bd49361798b5ca497483432350398c8640e2256c4150959492603a807706c1477630491dca48f15a42b58a23248b28542d58a1c934b16ac4d25243933216b44cf52418ad215ac11185cb00ea0d825aec5690ade2e8a578cb5d16b610e45434ab595ea2bc416e8ab4a47f010401e8ae0a47b15a42b589fb0b5a27e291dc5e709d946b62b4856f043a07428bec2b10cc944162b4856d07b512b62b5856d095a0fe281cc26d05453f7679683649ef71b1c82c81d920713dae15782230cc1240601a89009ebb15a42b58a19144e32462d58a20990f2d941d98b4e98ff2c5c5b083b31695313609a8079043e313263dc3050525313610d8260976f07cc19c4ba384360742574cb1d16d20ecc5a84ab197462edc24f8ae8955f0aa4330490181ae02047d248c5873215f6356870887df050c09f802887ab188c35b8f9486bb1ac488240e3811a038c0a342f9882e2402026c03d009a30a20d7cf7b09a9013e30e8582809b00fc627804118fe06bc026832118ce0be42ce8c8706ba105c027435d8d6200fc627804118fe240402742f9808231fc17c859d190d0be67be8c11007e313c026832118ce06bc01f8c4f10c20b7462683050afe013e5588c90809b06bc0208c7f118a12d464383d5009a31ec1f786b10afa3d74648404d85f230440208c7f118a12d46438493007e313c0268861000615c41828c4d05ba0d74633404d89260004026804f05a603bc3d8c7610efe135217cc3d5008231fc46284b5190e06bc01f8c4f1efa0be417b86b1189a319c1f78c7b0f623244480c2171fb91ec636c857312010fbe1e183da87ab010463f88c5096a321c249803f189e0fbc20b84111ea6324463d8c4d0ae6000e001804d009e13541ea87b10f91231601f8c4f008231fc7b58c91155e321c8be807500ee231436c835f18cd45f65578c87008231fc01f8c4f1ed6324408681af004a3d7435883db18f6))) (q (q (ReplayFast.packedGroup 6 0x422e1c986b121ca0d740e7911d21164a2420e825d012e3db27eec17d076d1eae1da87ab0f5217647ee42cb859600a23d5c3b50f561ea43ee8f2d2422191a748c63f085a147c24782351d21507e0bf83b8a83b13b42f383689fd718fc7f5541b8d761b72824c37f209150660f78334a82f04e427f54158da607bc19c54138a3e13fa6e9c3ad0766374aa08c63f08bd503e03a80730b9d41f628587090d0a41f23efc7df0c8950363cd84ed2817178c80d5409a78a1cda9a7c37f26c9492e30485b324964d3a880c77d0fba09c432381d32201501e19f8334a3f3089c14e91f906c950163b8800aa80716a41ae538385864e0aa00c6350d9616829ffc0d701ed4ff637587d30fb2406c3f585e506d94fee0838338a7f3143479953f79bf231240c78d08a70708bc9c153f588ca17c43028264a7e708b49dec5690c3a43949de93e2a7e308d40f581b0a7df00dc019825ca7db149c9f5c63d0742171a9f4c5210a1a10b427f53e78c6a1682970c1d30b41161623284270bd1119e23392e10b090f8e872835d07c64f961e392e0a7c74394970835ca7c300940a3511d8d6244729efc5f10cc5347636890368fe33c843f88d5698af36d462b81831a394f760a882649acb36dc6b2818b19ed33ee0a882f304b930fe61f818f19fd310e681818f188530ee61d8cfb031e37429edc3b1183934de06e87c8988b3114682818f1be531b61d78c1d98da34dc0c38c1c98db06140c18c6ca7b34f5c6e28cf9031e30e29ebd33b1a5e061c60d53d59ace37140c58cf89813324c656818f1811434e1c490d2a7a705f469253d1820a01b484f53cf830e3062736ce6d030a3472954c52725514f361a281d927514f2e037806d06bd4f2604384649a2b067c04349a98b5e191a4b4c96913520d044e84969868a25a2538ce45030a345211dc23b0baa0de252fca7114be16b45334a6b8b6629aa9e3c68d0a0545461cf9150a78b14448de51ed8c1247b271fce751c7e0ec46df53c38f1220329e0c6090b6647ac3ef8646a77f1f2408280f505fd4ef61e28606a7770f141ee53b9843e0d7a9dbc55708c94ed631286469a6b31ac6e781831a694bd6291855aa1b30e6c97a49d3878a0f624d5d0d906e91626965858892d725ac4d5834113a54ece09780f6a76301241fa8028a75f01dc26f50b389be12ec85947bb8f761fda9c0c129020d3a469c084fa9a573a7c69584a11d214eb62d78a5c92d70d2c1a2896aa46b4b2c2c1841724690f361e684909f133e242665235a46a17342c153ab89be04a409a8332a417482c2fd85c6a7531ae431085af0b26428c36e4969869625a2792c5851e4a162a9d3c6b70d8227fa7d7c51b1f5d4e9628c8710a153412c2408515215220aa86fc6a3271e437c87a53a38c3219928f8c67f23e1433e11790cea7430afc0e19394a73f049c083539d853a4792906c6a7273248349c7539b81fa145c6b050878a4a421a9ccc5b31f614e5e3618f171e863e542f08f8aa72b08d40f481b0a7271adc36189bca723183c3538576a71f16cc99a538d8a1a123a7d8c6251f614e2e247822f0586070c0d883a104fe078c8df937909f61a148c2448f891a0fbc27e84ff091e10cc014538983da06c2246c48d086213ea99ac6bd26694e1e01b8069006a019c1af82faa1df10a428390ef21a94e168c282fca707070c0d853818d2e181a9bfc2c11aad4df630485b30fca1f748f584370c894dee218843307de00a40798174a6f34de434d84faa6f313fc27d8685091a0bf40e183eea6c34d8437c5377a3ca1adc1d6936ca6eb18c428f8464a6e718649b8c23104bd4dbe125817aa6db16cc8c8d19107a94dae35186a714514da692493678446173a8f2c6230c120f542d991e4a6cb0d0473a53638702089c82a93619fea3e2a82cc5ad20b14d7e1c086f910323d0c3618f8b0bc242fa9aec633045a0aa430c8293060a097a9add0bf265f20642f0932ea6b308c49055357845a186430353558a3204ec38987110bc2177c33a8f289fd30a747f44f4d87ee148c7a691671f894d4e31485ab1f614d4628690e0a69f1aac2d99340a69b0b1c1bc50898852141c844534b8c4a18ac51348178e0e17c440b520fa41e191a85fd0bf1f29408e23d9022a69314645045131a3c63fd489853478b56416293ac5b324e94d061a186bd0db94cce1638d56a33315ac8cc50718de641c27a6c56b1e9918063009340a1af182c86b529784064a5a174c12d05d143fe35b90fea4cb17b493251a38ad2468a83ac04920e94bf61bf93329f63182c97e44f189e23ec2339c5db0ce54b9e20792e6a027011480952f987324be294ec11925394abe20492ae87c715a41f152db842e4b6a934c1fd24d14a1e09692869ed718647b55345822e03b28ecc20723b129ce2898a729e9714647a550978d72425a9a1c41b09bd4b6610e92d8a637087498d4579884215e23aac21d0ea94ae610d92b8a58b048c96252d7842e4b5a950c6cd254145b60fe916ca3d718248f548c58c36231293dc5ed24f5476e06f91daa413185490451678da6459a8c4c0b5231146060939180a0fb147c83e48118d7e2042401c6bf10051ffe10987fea54f02dc95351f3842247ca026c03b009916d636585b4a1cb1ac48725341a36e4cfe0468146a67b0dfc14e9332a677060c0c28c62a6730e1414e8fc123894cde1ce920aa1af) (ReplayFast.packedGroup 6 0x15f43838735074e2d5c73a901b06fe538c4bb939d12f51f16a7d87c48dc31b848dcc381237144d611781f08dc320b480f86bd05721b84a7c4d1d9e5a3ecc89a46e185721af4416901f0fb653841a28311061e03e40e99341068a1af41838d1d0d3e1a8c50b81cf06ba439430e85a927c64b2c37083c7099e1324347928923e134761a293350b520d7450b938f212e289468e8a1ea683124ca79897f0f8b20ac796882d0fb6407c3c286bd05720d0c352934106220c3c36f840f0406045426a87cb0f8a1d648da82e522524d52a7dc6bd05721a941bf9115093219caa79d4f3105a407c35e82b929f30d1418894f781fa2802a7ac37f12fd53ae1d394eaa9e74fe45064aaf8c3218cc55751eb86fe39fa7e6c63108c52186311864490bb18c47e64315807e00f418a434792ee217443083d5105a1f6c41787e50d7a0ae437585650d4647949b691dd23d6486480d80b506920d1c2038481035d44d689a84ee9e8315943088f40a9ab16a4a6a4f418dd618ac11385e8900f1a949a0450185721bac1b68f410a021e6c2ed8806a4331a8c90c54f18fb619f2a06c6ed281953be35186110aed3d2e28c8f4b09d544b630f912ca9cb08b412f48178a16205a9aac1a329c91f463e88f2f26a928ce28d8a32a9db0d1418854eb845a18cc1548292a9d31fac419879f0e7e120428a870d0bbe13ba5f7ce811d0a10ec5f7549d8c0a0a528dcc6bd0d4252720ddc1a3237206eaa73c0b1035d53963b9877103ba425c0dc54e38d7a248c4bd8345222a4cd4188830f285e16a424c81d312f253544b954e186fa4e5c15c86bd068a19f480f83110f4e0edc0be90f50fd620cc0c2910aa9bf0fdc26654dd816a1d12a6dc12f02e5527615c949ca9b308b414a54d7a9a604d42ae54d58da218e42d054d38aba4c9c2af423d847a093430354898c5a168aa2bc6db0c8a133ca2b521b8462486a401c5af1005451e1a191468a5714aca4454d1a65a42faa06c63f210948ee15c86e902764ff4a06923aa78f14b421693c72915037e06f810ca99f186433054cd81ee01cc0e853e78b52074c9f352e18c6a1b2c97054cb8c161bda7b6c21f1ed945861f883ce9e8b458440f4501857213ec280851302723d143884f6b84364c3c7b5512783b21e6c80f830ea1af3cb439e912706c93cae31190d68bcf121c29485e71e55532611691eea47748ec1b64f459e5e0db22f3c6d107ee487c94784cc8bc7179c2f18f4510254ff615c813b27f9531e2d78590a0971adc3f94f3f9e7e412a887c6e90e1a20b4887882aa98b15ac2e28bc4a8bb1b4ca2e519f8c56089c8cf42d585aa15da19dc3970675530e80d87d309cd530609d86eb22524ff4a05c79b281613ba634c18718d152fe2fd82628b0718542c152139e2e3d0c90954bd866a074ca5c54bb828610cc28154b98b5a2042861d1392186487aa5bc61904c54d6e15b932d26b6478a87dc2b721f6478aa5ac17502f602040a342cb85920b2aa59cebd1d8e1b6473f54b1817a427a295c5f90a551f06366869c8f231e443e042eb85d61a72a57c4fb02b6140a295c4870a56140aa56c037006a0c0aa55c345057247e2a54c42d0a05529e07c84c6a94b0fdc368863721590dee1bd94a38d1e1cb239cc82321050af615e82bb0e721da40db44e98276146489984e8a943087c876549f8fb650ba887d01b1f66443a339c6e70ce55276996935ea93718ac7ca549990323c5c1ea5497828a355a3ccc3810f3119f63cd94968ce719cc33e901b0fd6525e41692128ce71794339549587164362a49cc71030e37527e5c6331f954d5e3199356a9230634638548f8dde18f47e5548d828a440a8e3c071238d522e2968fbe9e23051478854898a563f52a43cec518e2063c69d508d85820e2c846548598e6350c0c18dd8a90710641ef5481871e4d62944d289230951fe8db808b028d4da61c890d89d7f39e49b48ebea66f08c499b508d873e42323a3c6bd0e8d463637582b90d7a463488a547d857e03d41aa82fea8f718d42cf50858c3e49e484253b5853a4ed2a3cc41b07bd507e3a0941ea8eb0a74a3a547786964cf2a3ac6250c9151ce01c80370b1551c636684c2a8df0e7c73a546d8b5244e288ac6bd222924a61c98928a8d7051411b9090a8d314340a29412a257159c89554678c660eaaa32c5bb06b9518e0bf8c72a8c30eac8a2545f824e3f9a7a3c35d0cb2422a2e9c3810dca0ae436485d31e8e1be2a2ec6370b3d516e986869ca8b3179433c8364a8af11ac2ad5455806600d40b9509185824242a29cdd906de373a8a0c6c9228151460c38c6aa89f0624644544d8ea201f2a25c1b30536089412f5449808e01242d354478c0a0982a0fc29d0c4a508ca0f9174935318844d454459e9e2062a10c3450d7a0ae487a9421076d510e05882a2888310a4220427384e60eeaa20c14527d150fe0a2937e84e706040bf84e70bce09caa1ec359070a0e3473a543b834e07ca2c9c6210b5e1ae42c9543984ea02641955437873a434aa1ac61d0b0d50ce1d98dd8a863033c07742758c6a1b2c13a85a0a85f16bc35c86dca85b0e74954513f858e0e7489f9230a4170e74905542b86964ce2a14c34b0769509e1c687ce80171dcc005539585924e52a09c42d282550962888736a847089c1b4542182fa0c429b2c399074e4d92908c4870d393d3e7e98f431e9d)) (q (ReplayFast.packedGroup 6 0x22cca1b8a1891671ac445789350c561adca8c8a05116649d434f8f9510561cf428386f6aa331ac4a35951913b151ae45986b1115e24d493a869f28d62864a54c38120ad51aea3586b1295204ec50254a9a8d604e4342852d295151ae3589275115e24d445988b58702508c7fa92a29167184c93a48af8d6222bc4598a190742543a459c8af0d6249d434f88b313b20e0430992a31dc620645088f171e1a3ebc1fb89f891675254457c6b1136e22bc50288b314320d1ca3589d891671ac44db867f115e281445a88b10c7a148439683930a1a4e2a457c6b124ea22bc50c85191f321f8a457c6b10d7a09a445788b324ea1a7c3439525211a276415c95270f361fac7a1901f0fb620943d38345222a4cd41c094ed25460edc1da8115081e08343059442aa4f0e0487a5525827204ec8a889d8a1871a7c34290c2aa47169c2cf90ad03ce173aa0cc39b21b20bc4a0c5521882e08742e7551f87021beaa8ec63724515066343867f2831546e3288606aa331a1ca4b5517875a191aa46d48d0e3e1a1c342838b028a0de43028502aa2b18bc8ff506b8a3e41aaa89c6b90c1616bc91552238c16164c91186f6a4eb1ac43578a16a4db284c9368a22a48b49d49225511944a28a42d98a16aa1f19fc954550d927242344ee550b890204ec2774a638b5e16ac53155098a222312a83c7311029541631d845e9fef188c7fb550388be540620a83f8a9ff10b429684faa023186480851b5a2b246d2a7ecf9d28e953ee06e94f9810a051aa75c52325894b1e21092c6a9c3323c0c18d60a9ab0d2c35286dca98b145483f547b846a3faaa04c29d07714ca60998079082a107c23053238e7a1bf2980c3ed08c14a5e86284eaa4b3119421592d0a3d707f492c518d81764c8c9804f1183464a5a40ac51124ed143e40a850f1e2144b628b907ea05315840b085588e731cfc39c4a3ba72240a486a443f880e102c21f4787a04e466a041c7870d420c1c1b18083074a0d1c15c86bd068a0e0446a93890f161ea4407831506220c3c1db83b5266a044c05881ff0b52103c7c5912d14760d62896ce751986054c0be8d7e94770d7451d4f8b819a1d2a51dc93f26c628623c3c787068e44b48bd4787868a020c1a382b90d7a28b449f878723f241348938a270f363d0c51086170fb61e9c3169335076a16a414d87350cc11e1e1a3837f225a2602041c7870d42020c15c83630d7a0c1c1a288d50f160c3c0e994ea91ab0e047c547ab845a0aa41c991ee8f1b10a42f4478781060d1c516873523d5020e13480830f5628ec37a8737068a0e04183835916ce4e241a382b90d7a234446a8a271302280c8e28787103e12643c64a3b8f561bd439b808314752dde24085d294770e049c483450d420d1c15c86eb0d7a0e4c5bb918d144e182c37c881f203e1f6c80d83110dba12642d4835d147546361c09389068a1a841a382b90dd61af482a881f203e1f6c80d8311271e126452247878d4a0dfc15c86eb0d7a20148c6878726521ea440784d109a607f49aa83b50542016a3d5d12d068e45ec3d58a2ca25b0d1c9e28a2c810744b404153898d4244544078f8b9e5a1cf47c585d90df144b6350834705721af451383450702182c37c881f203e1f6c187942f266a074ca6a8a2081070d1c0419389145a0d1c896917aa7130d1ca04917a9ed70abc7b541bb83fa06ea9bac56929893f2e3798fca9fd71bc47f5536588ee4dd2842c6ed21094ae61649388835706ac95c48158a1e0e440a283790d0e538440a53099eb601e40218460a45f1a9c91750a18d464282041c347010628b28f5c347060e0d141cc912d06b247ac4c051e180de173a041c7ab068e020c4c0837f060e0d641b1936481070d141a383970d5e185c46b88d30dda49e411682a926ae51ec12f8263219e020c50c81b320de2d5c51086d126121a725abc5ad16ae425a3d5c347068a1af415c8a270a220e6430f91bd045a23144c08a1906fe16cc8f691e10f5547a68f49096a9e7045c3a554e786fe2602893c2b9224e4132a3dc63327e53f562928fd4a8e71b2ca3d45e58fa61f6480d87eb0bca0daa7b0c5250d9a1ca63928f610e5116268f98588933316bc2d68998a14f1444853461b8c3651caa71c5bb0b0d147628e8487085a3ccc90f8545219953862f88708a0b3182c85c44c1a1aa488c82c44af8dde1b3434e84cd095e04a426052078e66481aa6fc46b0ac1481e2929206a82f089c1b2534186ba16a490750d78df6435c40c878b0f523d0ca1050b7870242dc37d52778732187c38351b985520e927fcc6d129bd14061548294868f14048dc83471ff20f54a709349102f185c39a850b8a221c1a280d1b9068e3fe428986bd1f2a17841ea94e1085a142c40b857d0a021cd43518a128a03505c28051b9a37249dc28691b9268249de1a392771ff14d068dc83471ff23ccc28d8a00a4ef14645064b57a3d253ba3e2c2a926291b8630b87350e0d0d1e37093c50dc2187ca7083470d3e49da1a3d34116ae1b8428886e10c3e538438387350f8a0d1c4bd47c585721af4416901f068a0c443ed87c496af2d5c41687db266a407c15c86bd068a0c3c1018311222a0454207831510661d044ba88a706fe53ec1da94e7076d4d0637094e10a2215f2944c37f05c12d5e416901f05721af41a287db060e0d64370861f29c21c2c37583630a1e) (ReplayFast.packedGroup 6 0x3fea860c139116941ee342907b08ee529a2f3c381217d14763ed87148327140c0c986b7115e147486085e721a20e04888939d293620bc41687e50fb6146486351118a3224ca868c5e7218222bc28e860f0a06064c35b869f20aa207c40c87db1e2e526c499851512621c547718936a18f52344eb50c18bce064c28985030d6e22bc34f86850cfe430c86390d10b5a45e47de83e1105a130c3ed90c0a1a3146450350c78c7e1ac4342867f2892487c1fb91391fa2136c26e85a70a52085c00792bd0b9e408c04e8460a187146428d89f68a3b430c28181930a2622bc35786850cfe146428d8a0d14023cc4216851d0c7e287c2d6917907c24342861c5030326144c35b88af0d5e24f49ce949b144a20b43ed85190a362834500842d0e2a11dc318845f143e0f842d69178a0af18c422f4f8d8fba545a7a6cf4d0aa2154c6fd4f4d9df615546f547f58d6e4e921f8c3f108bd1f9e8d3916c8e2b148c86142f18a46131a13bc42d26c9064e28186b7115e064c178838104ed0bc6281819305e21a148858f99057741ac4eb4277a22241520c9c6af05e2278428188c9119a1adc45786b105a61a7c0c98a252a22412c304921923ca4db48ee882f10560484205820b016a1f94796805b0aee1dc43fa83ad0fce0aec1b241938d5e140c17889e10d6e22bc3588619032624f4388882d0fb609dc7a68a1f0b5a1abc28189e1068e26fc35b870b0d3e1a1c33f87149e9b1abc35888af0a060bc44f08619032624f413b86b70e2220b43ed8347137e19fc81b85a90d6e1c2c34f86870e2b0ea4a0386dc84ef1adc388882f0f2e089c0e994b904ee1c5450f8099053618b423b866305f2118c2138f4083271abc28182f113c20d1c4df86b7115e064c0f78f4d143e1fa43138f8c832708b4357850305e227841a389bf27420aa4340868326ae18cc30c88cf11961adc34f86870cfe0a5404c84470cc6442c2d4882d10621f6c3b386dd067e0ce407c8195032604ec0cb8a0d072614349bd4f4d83a607bca5c8a1e85e3140c35b871110563ecc41787e50d5e51ac457850305e2434c9be8a250c324dfc09c88cf11961c2c34186810c22415c50f862d1eca05140458427141a13bc09e84811402431c1548f4d0755431e30c937f0d021a0c316808b071222bc34f867f26e6433c0d993b1218e15da9bed04b0c464df441750578a061abc82b882d0fb620bc3cb88af0d3e16b4a0c9335137d0bc6357946b0a0622bc82b882f105a20ac3cb901f0fb63ecca7b89bf05e224f49ce8a252832287c31686af0d064dfc30c81391eca109c2758145141950663578503115e0bc449e939d144a233c46586870d061a0433f94b9212e074c19f833926fe08c430c938301ba2172178c503115e1abc343867f21b250641cd82f1297a287aa7bc6af0a061adc457869f0cfe4e3c1a29335144a425c2d48a1f206e44e40e994f7062551aea7e946aaa2b188c3158938a9fb1a1ca4b88af0d3e140c82b882b0e7a41549bb882d0fb620bc3f28507291b0e2c28186b70e1622bc34f868714124dfc1188619027a0504a46946129fa1b749c8833f03664f7417d54fd8c3222b44548503115e1a0c33f85a90b5a281c31690371eca167c0f683c90051523630c88ad1152140c457869f0d0619fc86c86331f960aa44da90cf068a4cd401490970b520f242cf8a06a8d7140c35b88af0d3e183c88952198d6e412c8b79218a0af442c281c8af20ae51ac281882b0e271cf428390d48a071c4c4ef946b0a061464a4654a79ff20fdc866916702063f12a46c5031fe251ac89793a5272624eca0c8a1ca8d7179c5055439a272293a281c50314551c4e28185e7287228aa33bc7130e22178433b5439a0ae0e043e88a0aa86f1ccca8a53e78cfe5234a4545038a064d7e33f92758e6641da890c7331fb1415e3578a289f131dbc3ca45298d0a19fc7c484c28a0744842818a231416188c82b9275274e1afc2948a1ca4eb277c45786af1452183c46188c70d3e3e5485f882b06fa1cf486a850521c1415e28188af0d5e28a4307869f20ae4d7c4de50578a06288c31188af0d5e28a4307869f0702415c77190bf127628747e893a6a453206478b87128bcf1a1483545298c6e10b435886850cfe14a42f383f7219a487c7e89167083e548a890c6af14521a7c2818a23224226f431188af0c1e141c2148fc3215228744ff907b9fa241ea890c5071e5542f685e84a4a0f718dc35886850cfe148c90f83f709b6459ca914f518c461c4a459c13b07023d42281c6af145228ac457869f0d0a19fc51188b3141610b4a7f852d0a06141409c908310323d0c83d893b0c4a420c41087dd0efa14b431d860f053a42dc9a993b508d628742d49438a0f741ec9f589df2a4e26f285bd4fd210541ee2909120916710a4283869f2106208440c87dd1fa628444ff8a2b0c76288c457869f0d0a19fc29392a920f613b433d90b713be0e7c1ce893b245222ca83dc13902764dfc4ef4a118a2e41ea459d353143922be3588a1524ea1ac434f867f115e24d4a1b89b70d7a0d144598a1928d6276415c88d50702449c3c5880f14220c3c9f39334a8d71ac49bf946b028a2812a35d37f027249d428386b1286e26dc1a292750d7a1a7c342867f0852420c40f8819203e1f6c7e9911509da13ac267867b0902144c18894a713f150de358946b13b2)))) (q (q (q (ReplayFast.packedGroup 6 0x15b41308169012a055c8bb54ef990e543c530951329de2c6c32c8b1ca9df53bc1d78b650cb22da2a89c38d14c22d0ca89533384263ed2643ca610ad615bc643933304260aa40f954ef96ea19645bc5333968649f4530868b0bea17f42ff86990bda0cd499994ef0752498498354ef94c20aa4643533382c6053499994ee990f17b45a185ff04be2d0c2ff85ed02c60982590c20704162c825a1d50f14c22d0c4d291ad190d2d0e01b927d14c21a2c2fa85fd0d3217b45a1821905523ed4a60833496871a64341839305fe17fc2f68b42990f321ca93cb1b2a4b17d42f686610aae198a803c0370432401aa91c56b0ada12d41fc5519963e15cc59b55178bea17f434c85ed260d544e345869905520abc1278fb529de0cd2a87c569143215aca86ca210b5a28aa7e0cfc120a953f69828378a9ef1a2c34c856b0ade0cdc3ff91a0a9df17fc2f6826105520ea2a74c5ff0bda098415482af1f693fb606a807f1f4929962b7856d1fd929865308a6524f21cda597c5ed0d06058c0b2870895a72cbc5b482dd15a5534610b8fb494cb4dd42b58a649fdb0fbc7f653ad990e2c6a648c56b178a299664885690ad64eb453254c1a60e0ea2a5ec68b0d320a1414083349687098c0ae8b0996862c2c58483ad160d0a5e1968296a9732da41d78b1c94d30e2c17e478796222a2457e80ab022e1e1a530c56914c215ac5348a230b5a49e439b9374a4ff037493f5499896a117aa46c63707ee4caa709c2db05ba384aa35c42122f1401620f9004a63f17ac98f545b883a4bbaa16cf450dfd50761c086fc85df0bbc1ab54198c261a842d792212105501e33f868526f537de6458d5d030637daa02c6a12a251c36216870c9ebf1ae47af53e78b56276a9e0c6350d9651229d0c05f00c6137a222c6310be2111432f5273882a49ca7c6d3990d42182c31186b707aa46447c6882ea733182ca4c92a28d5f0a743579474a58300dc960537d8d8641129bdc045009213329b2d3c726bf13dc83553318a1a504a13ec27d010d4cbe24d849f1ac14ba61d88eb2a20f0354883527580924ba2314c61f0e1109c631482708e1f18ac387521986b23a2a8b5c61f071e08c48b58708a423141c84151dd8a424e327d4c17f18e91c3631d846886db145424094e91a3a0db441585e10e1920467de8fa9102119f63c2867ca383104c1fc443381361bc42fe843328b513de34684f70e4946760f6932aa24f1b1c89347ef8aca183c3f79054a2f315ac2b485ca8883184c2838440a1a31204a60470f8e1e4344338919ca1a33e54335870ea117182c37c504d8c221a9c28386fe84e341340ec904104e141ee10a91849fbb026c18182ff043643b27edcd3b030631c262ecc5d0306348a791c4810a2a1b047914c3f810200a2457c6f124211e8633d86750f423f6a409d32d29a24cbc37c4715813600dc01a83008e27169ca9085a08b131b2c31a858928e51abe8e083b88b2b1fe49da45898b1216822bac61d211514761a286090b6615d20efc1a303bd140e01f91ea869b30fc6f142bb87024e220c9d0b90f161ea435e82b9068a3f74a76409b8a3a064c342867f013641dc399906b1411026e28188af0136183c15d8381254620843ee93990a3a1a141a6906b12650d360c985270a0622bc04d860f05760e04951881f0fb61a7c9c7851d0d0a4fac83589b4857714741a686850575147628e859501360d340c98503115e1a7c357892d13aa149c90393eb13ba26bc2d993350e26203a357c13b115e026c30785030d3e0e0495190b9103219ec7e98f430a0e50722cac8af0136183c281851d057a026c1a681930a0622bc34f89d5240e27742d9829d0c4a141c7cf451d8136140c1e0c51721010af609d88b48137064c33f92750d5e147449e834d13c2089c37588c9119a140c45785650d620b4c34f8685144a5444304829d0c4a4ed49e087fb0ff21fdc3e68f2d06b61de42bb83c122ea09c404d81fd20d60af48948a0c8aeb0a74312920e8a3b1a1483586af141a1abc33f8193069a278437588c9119a140c457856505a61a7c293907727d61ccc4df8a250d7a0d1415c938f07a747b4407880d1e5a20143c4881309061214187822b045250148b6434d83264f9c0c98503115e1a7c84683d30a3a15d41ce834d21aa165428389328b2b0f4c34f88af0a06064c8468575073a14741a690d5241a141c4da4575aa1e064a28ec1930cfe4aa40c9857514120d8ca8683d30a0622bc1ce89bb0d7a4dfc09c850721de43542608517103e286c28e89fc8aeb4d7c0c943d3832619fc93a88af0d5e289430486b12a22064c846893d0a061a7c33f93b50ff61f6c9c7942d137d0d362d98821103e1f743ed8fb1271e24aa0c9c193101e1cf483d419383260d3450186af145a1a1483d88191fa628448bc434d915e064c3578a2d0c1e4344281869f20f620843f2879729de15d41e990d10d3e140c99a8493032622bc342867f0a461c5451086b9212e1b6c1a6834f099e135426187cb07c21dcc2ca91a725d541ee0c986af145a140c34f868721063c7c2838381141e525c4f147158326235c46985030a461c5483d86bd1381469e31485908fcf186499841df8fce077a868c8af0d3e140c0c990d1234e47742d4913923cb44b450151dd8b5a28828d3c1930d0a45e68358a0ea2230e044f150d18d5e064c51650c78a1a) (ReplayFast.packedGroup 6 0x2b0c59382dd0232495401f8769173647ac54fc5690ad60fec54d892917312a6e1fd8b2d080629bea918b8e8f271a64341824905fe26923bacac30232495410081d3007e2c9c0d182dd03b61dd43a6876b0f262ca41a88769122e1cec2db8b9881d703340754a5d85a6269459382dd14dd268e48b8b990db224be5c985551735245e2b4856b24ce2e6a3b4c201125e2c9c0d189a3168a29743b48b110e9a245c0ed8adf06822a5c06a80dd15862bf494e875d0ede45b254bc307061643a456f476994ba2c443b4892f164e068c8b691d914df0b64561815f16d929761d780ab16da093c54449ad850a45ca497c92f168a268e05880ad075a2c44544896182c62db2497c24904962db454483af015e2c445cd8557172124a611086590b91247e1d98b44922f080418581da852f17d42ff82ef052e5342487c0a501622a7a44fc5ad0b56288a43ac90f02fa05fc54b48738086011c14c48558c8e3e7484541f9957e0ecc55e408f913e023c4e041d7887a2a4a047c1f9113e215438a808f0492075c34c868316d22cfc4b5830b0602441c57647158ad615bc10981f483f307e449f87150e6e0aa442ac89f10aa543c43a8873074d243e56b81891535221e01a856f0ada021406b802890eb17d42ff829305de2e2a42ac85510e70e34047485583f2227c04781d7074a2d641a089288e2b023c1cb81d70e2a2d64047889f21491c5644f896a85df15ac2b7821703e9023e0478b6b03ae2d54177871510aa41448174855913e075c42a8b5505de21cc81748558d322d542b58683110d1c5644f83a685df01140238b74811f075c2b4808f05de005c02f801910ea03dc56042ef811e49e4177891f135a0dfc81789f485df0e14177408f913e15ac34181d70d320bf47a981f90bea17fc2b4808f00c6010c42a829524f20aa481289170e6e3242047c69903f217fc4878379222207e4487927903ae1a6438a868323ce3e9444f856b05fa3d4c17f81f90bfe17b44b08095011e098c142910716b22cd41858adc921f227c2b5868303ae1a6417e8f5305fe1c542fa85ff0bda035c7d28085125e243c1b181550e120e9c14c8960921f075c34c87150d060bfc06b8fa5113e15ac17e8f53121d24be0eb86990e2a1a0c17f80d71f4a227c2b582fd1ea60e04487c085113e17d42ff9305125e0e9c14c488785fa0bfc7a9910716e907e644f856b0ade09a40fc8887074a2cd40ec8b4f121e2dac1c0927914dd243e2b5856f113e09a40fc8887074a2cd40ec81d716b20d044d1890f072e29ba487c56b113e15bc13481f9110e0e9459a856903b229749b18b4e910f1a646ab856b0ade227c13481f9168609a444f856b110e0764487930496eb2b6c1858b32969f276c0ec892e83af075c44f91cf22092d0e1d58b34965b10242078b9296532c9c9458b3692e315ac2b792388a032e3c2b98b2885df21cc1c0897083af543c7ae8c7f113e17d42f68bc503ae04d49dc85510cc5075e44f82ef22e2075a177cf5d18fe087c5a782ef16ea0ec4a9342ef86fa49e419f8b431459075e63f8b991772101c0188f5d0c82227c2b5856f03ea2cf401f92790a0247a41be81d706ae0bbc16982ed15a22cb408d91eb11a6028403c41d7807e101c0188c7f067e227c2b4856b021e04c458d8a19144227045168c8703ae510c7e051e98ad6227c2b781f518fe2cf428085ff0bda2dd49308a2d205e4442280c89f0bea17fc2b580430a02221a041c9e31382020c5154887910e24440ec88549ebb49e463f8f5d0e6e2f12817c5ff0d3253f2643ca2103b2270263fc56b113e088c2b491710b952ba62118a608cc317d42f686610cca2ba455ac22328d529861109178913f49e444f4a3b951210ec5c8490586964bf244fca2d120a2ad4a878a61147615a42b5889f044649042e5806318fd227e2fa85ed113e087c23b8662913f04b42ff869923160d845ba838118fe227c0a8837898ff00cc04a80f31f4928ee51d8c7f06fa2ad419f8b4298ff2414019950f14c217d434c85ed0d062dd41c2838112e20c0c12586610cc62d3c2ab83b1163525c62fa85fd0d3217b44b88875260d28ee55a833f14760df45a1c5690ad62d0a51dcab52a1e0cfc34c85690ad61a0c9208303036628645108a3b1455241655a890518fe321c1768a610fce543c2b591e925b240ba8f4c3a9171540be4828569156a31fc1a98c8705da17b42ff82630ad651ac933902e968728645108a2b16864152817cbb1152a10e45cd4c87920a31fc2ff85ed0726099263fcab514c21a2c2ff86990bda2d7413094e91fce0aa40938af587520cf2482c5ff0bda241401b902e920b2bd40cb8ab52a1e17fc2b485ed18fe0e249bf826503660bcc4829304947747a49c84905920a24840bd8505147531fe1c6927a9687427484b4af5871a2d0c55a86990bfe0de4a8785ed028a053c132926115ea4c145de89210a0e23da5a1c6990bfe0de455a950f0bda2c6c1328af58ad215ac01b930500c60bda577caf315ea0ecc5774ab5990e53bc5a18b0924fa1a643419529060254ac019816f14ca31fc55a89ad0a0e265255acb43190e53bc584927d2a5254ac0ab803302de299455a838d141e04ec4f1530b8d724c2aa95cb4329de17fc2f68260aa532c242ff85ed15ab05a41304a9995aa2a640c18aeeaa27085c0f951778d2e17fc34c85ed0ade)) (q (ReplayFast.packedGroup 6 0x4593803724fe2bf406780ef05a60b6c18291ad16da2cdc5cc82550ed22a243a7879480030c043ae8019172206dc02b800516b6046401682dd01de0004004900c8b9301140028b5b023203a43c98b2705ba4a740778afd019649fc0339313297a04120dbc00516b6046405080b5015202bc0598b4515462a2458881b700fe2cdc140809e860300645c8876f060202d40548917168a2a8c59b835184260a047da430180322e4402b800516b6046401685f50bda3f8c020803f00762e3c59b8aa3060201dc20a84171f6a2e4c5cc82810db22d14331864314450c0601680191722015c0028b5b02323f8c0208b8f000215ac2b683f92a46124c3d88b9280af0fec20583ff14de2e4a00cc00501d21a64341801907260bfa00cc00516b61d94588891f00ae2bf4067800516b6046400c80ef0eba1dbc0748793164e15ac2b78b7d0ffe45b459b401980ae2bf40028b5b06a20464074802d0d161a5c34c86910ad21a0c16e82db164e2db401b8793235a00641828255168a2e6459b8a89015a00fc03e87510e92472454d8b8f089a41ca02bc00501d21a6434185c900ae0c0432b927a80af015c58885c9000a03a42ff85ed0f260534131465780ae268a2e4c05702962c4202bc057015602945448aa30066010c227927f172e061456f4057800a2d6c08c802d0ad615bc1d783b316da2df45a2824902ae1ffc5938a89166e0b740d180570a050d462b4856b03f6083c1058b99168a196c21085c8800b2e6c0028b450f0e2c44058811706a21dd4016856b0cae15445cc8b93041a2cb47c581af0e962b7c24980cb024e24a408447878eea1d962ab8b9a800b1e1c3b28759000a2a2401980810496055c5938b6d05be052c588811701de032c0668fa5008a2b7a002c7650e9e26940028a9f154500164d2892f0f0e1d9455a8a5d1622045c0024a5d8d321a0c0988f571fcd269649787750eca1d64345869700a202ac05180ef16222a8c06580cd0262113c56f81070aa61134261492f8f0e0b4c5ae8b2705be2db449780ab13470534588492f85a61dd43b2874f012601ec551844f172e24bc7f34961850a427a497c12702622b7c0c28b108f2b02b403e47878f0e2c443ba8afd0eca1d642a9931917251e1e57e878715121d943a7919a8f0f2bf43ca878686a300fc1a88971166d1e563ca8961019e1d943ac80ef05a60b7c5ae8b268f2b04c43ba80c300661d943b5811b02222e4c56f841f1ec6404c59b821b14ba2c9a3c3cb1115fa268c5888afd0eea113c0c08b968eeb1e1c5a28775166e00b401f87650ed6245c0ff892f1622045c5c88795134a40224d1c17f154524be3b2876b0eea2cdc48b87590e9e268c544814b15fa4c6449749a3812201f457e8a3b029e2e523c3c7650ed61dd459b89170e9e1e1c55189a315122a7e03d809293471e1c55189a302ae2bf40b1817f1621268e1258b270eea2cdc3b2876b13451e1e3b2876b0eea2cdc48b875900862ad45938a9f1622045c3c3803300fe3e94065824f16da0b7c0774787805a1dd459b87650ed6245c55a8b2703fa1e5401f8a9f24d22db43c38abd9476056c5ca4ab580861d943a7803716ba092c1698a89000a01f40888afd24fe2b7a54fc7650ed61dd459b8b2714ba268c0b38a9794762e5252ec163134749a45b64917972202d405780b3168a2a24588816304962db49348b268f2b0fec4d147658eca1dd64b8831b16f91d9659b879515be044448b802d007e29743a287650eea2a2405680ab168a5284588477580662cdc3ca8adf0222245c016803f14ba1d1407486970d322df43ba8b450162029c5888aa3008601fc0a5925e94bb2b7c1fd89a3156a2afc5cc49a38ad215ac52e47958f2a268c5a247958eca049c2ff85f505362a5c14a810b153e2cdc0ff803f005a15a42b58abd1622045c3ca4abd824e1d942ff85f505362a5c14a810b153e2cdc0ff803f005a1a2c2918abd17263ffc08d844d0e8a102c5c84abd8a4617d42fe855329312a7e34580b501622e44588844f089a154c7ff4a97952e028405680a7151245cc5514a97966e07fc5be8765166e00fc01685690ad62a5c3cac74507f61e5254bc5ff02362e4c94783a321220d6252ec2f724b526962b4856b0c82190c2e28b989347049c9dc87658eca24a618e8b7c922f07fc1018b45122e2e623caca9b05ee2e623b2c307166e00fc3b2802d0d161a6456f833d0222033407f8775168a07fc4948b9713461e5455181831621268e3ca8b1101621d142278b9108b22af2494c4930ad615b424e84a1172654045c747958a7a15045c98b91081653723bac5f50bfa1a642f687751546010c05d8285013e427c0068afd03162e5c29394c08eeb060c0c78b11172e150c5cd4769807e080c3a24351807e00f459b832115bd06de3b48269036e0c1c54b8b7d001e005ca8b83a2836f268c3ba8b270346080452e83511f1206da3bac76904d2080401f82190496269454482d306a21e545cd802b018a0acc32c865d1722496c0578fe28ed32e6c3b4811d02422c442aa8b928ed31da43ba8929040200fc54f824b151200ac3a2873b0e9e1d340ed8007800e024a54fc03f164e49740d1908e8eeb1dd4183830b220e2b7a494c5690ad60fec5cd8929153e2b7c5cc925b157f100c5c78449089a2e5c0c78aa2957b0ffc5c74775867e1e4c3ba830b15be) (ReplayFast.packedGroup 6 0xacc9f7470f917600d401b885b01363b2442d803921ca1864309819315461c3c41c88910c561a9c85f86b7112d1c3e3098393007243940c99261150a0894387884495470e04445485b8c2620f455194a90c322a9c1be926104620e1442d4aa7954620f43158613217e1adc54b889695471aa442f483d832620f254fc393122d2a76113870e952318545484a9b8c56184c85f4a978c323b2a548c0370072538a545c385217d2a261c693ee950b00d401b93ef05f60a6c19f8fc09197188c3234775807a1dd2458c6150b0d064e46188cb032600dc01c904711763e342d485b3286a22c2487c6b726d9232e48788ca94f7154429d8ee48cd30e143344a778852141c85441efa2a60b1c7e881ef0da6207253ac565203929be309932294bb182c37e4a358c2642224e6c18d0312341a4b8cc470316305248bc917270d22a615c83810d42435a441cda105be36f243dc87b10da0d04440487b868a0d2c42b48799ad2458c67e475f9b4a37b42b98dde8327234c4b88193001e00343af852d028d1d7e461875f001e00340a3842d10f2019c03590c709bd21e69f588791116019c007810510f6228c398906b119611fc35085d290f71b348c9475f8c7a003c006935f028d064e4b881931116202c43c8067001e421c08488a301fa4f1c90b88a8832725c40c9472f9122186c44d43a190f6186c44141939116230c39783a110f20ae43988733119622ec1c086a111aa182c0c9472f84d2222c397887927d6150c29a94548e5f230c0338035006e01a418386bd068a0ae41af8e0b198635fc39788cb07024e2435088d502361e2c40791a9061e1d7c0fe93548e5f230c034806b0e5e186c45d88b10b9e16cc744497191a625c443c806700d2230c1a2835f073e003c0828d2501fa4a8445149718d9e0b1c86c839f00ce003c034838b06c20cdc95081068dc7427437148af8daa026c15f88ae8d5b182c7e1461b8d5a186a1cbc397122d243e1cc890e922f026c15f94ac921f08b430f92608533011c02186050bf20a62480d1d9234a4a7247cc17304b605d2384c6cf20ed14be297921e8a030d1c4b6426b806615bc2b6826a814303343d8405181560294028925714ee028453d844f030a2a42050c0ab00a2243c92b865b1526029453b835115061134545858f0a02010c93f80a08a0300042b4856b006e23e42b98a80814302ac0288a7d00a202ac0528a7724ae113c0c08a9080a302cc028890f122e02844d68b8080a3029448780510002196c556824b153a15cc55685690ad611dc9228a1280a311342f6890f12e2055c34181590e12000402189010d2e17f422784fb05de00cc03f8fa501960d4432d856904960294345856b099a2734280805115662b3c55c8abb158a15cc2c784a114691406573818517750146028856901da1d5c3d98501147728142838a168a0300041e88501255e54624e6caeb030a27324b8c90f00fe113c4b880a103022be44e7c285013d25c648780a112e1196e210865a92e3027c1428b86921f02c4487897101662d1c4e78185089e2d324e7cad905de113c579818116992736556844f178526961ff8fe292c302ec4b049a3819e1d2a4d0c2231fc9267e249849f258a2b8a2e4c7b12526032c2e48b04933715a42b585b30b5e23ea4b8c0b101562a12497c11f02262b92494d11b074d247e020803f16711d3e3a78ba0922f02cc55347938bfa17d423140018f260002443cbb925062e923f7c56b13361fbc44f85b3133d1fbe2b589a113351e4e2b4856d07b91e1e2fa85690bda15ac2e28a610cc91dd60888f8a8cb715a42b5865a8ed7100498b465b8cb640923b2c32112e11d3e5d9849f15cd1c5630786a71dc5195e2a18bb0886b2ac421a849b093a2b8221acb9f09422b92180c12522990bbe02280dd0b9106de2ab8bc080131054a91400185de2c440008afd001206040bf8b97089e2a8a000c00905de2c440008ac300ae2a8c0c38b970a7e2e6a004c009172a000456181b715fa054451d41b785de2c441808001158600d40db430180122a5a177c009172a0004561815d0eca28ea0dbc1b702fe2b7c55180451fd900260008ac302c22c440aa8afd030200245cb426f8d161a5c0228049099109ae021910c836f0004561817d03062bf455180578086221a00cc56b0ada4702002c74f00f900060028000801314d45cd4005800a2d6c074820b040e2d143c98b26800300645c8800516b604640008adf019a015c54481b701de1d74004876f016a245c5a28b3729ee1c520dbc00516b60b7416d8b2704aa2db202bc00115be033401e8019172200145ad811901d200b453a85f50ad217b4057800901de0b4c16e82db164e1e4c18291ad168a2cdc8d08b9924b6198c93c830b0c86273415189cf086a09bc13587ee8013033401e8b91000a2d6c08c802d0ad615b43ab875d0ec63f8c1fd925b07fe2e3c1fc849301fe0c1c18582ef166d000600c8b91000a2d6c08c802d00ae0c043ae81b700022a8c01d87450ed6002459382dd24d517262b7856d006630fa004c019172206dc02b800516b604640008aa306021d7402280e90d3215bc2b68683006e002416982ff01de032c067802915fa020455e4009800a03a43c98b4500762d6c08c802d0ad20c148d68b3720722e62000c019172206dc180875d00ae01140028b5b023200b42b485c9168a))) (q (q (ReplayFast.packedGroup 6 0x123e006848e964f00349c54b11801a4d42582c00d20452bf6006937895e700348094aed801a4c32570c00d20050fbe00683ee95bf00347a44acf801a31322eac00d0ba913c600684f0958b00348cc4ac3801a41c255fc00d20dd2af60069072957700347d64ab9801a405a3fec00d0ff92ad60068fc4956700347d24ab1801a3d8a553c00d1eb500a6006802880f3003403c4aa388722f6a54fc62f28cd2a5e006902f12091d1e403874710191f0637787c0859b003434a82cf059a08c442e47918f220c4a548d229211521b630990b68ed70104436450380821daa1b6c6c106d900be017850295131af4a7648d38c12234a3d0c62b0f41077e0fe81de950b145c7f04a698d42488a487c6a3121d273e04d8f5681df044407749a5819e49ba035c2c100d5246605d89ce83df0e6c0f7491783fa4baa386c48922c114b6296870c9227026ca3e4909813643aa482c09b21b5240604d91f685fb026c17e430381360c0a17fc09b05fd1ace04d86b28eab026c3aa46818d021a0c342867f05d123fe04d922e91cb026c85048e181364efa46dc6151e8d234e3108fe891871b44a8e48bb81363d52458c2b725111d1e352874691470e4c67d46b18d4647b2233c6b108cd226ea198e56912f1a8c9bb48938d6e4642445c6a3271d18062fe8600910300342118221202d03be06680ee8073035c0918107220e05540a9803890f7026c94d486f86424262436c0b31349219e6ee8edd030e31da42fc73d1e5a0adc8f185d906c9204e3608812866b0cf419a80e1273d216e6ae8189191521460bf8c22909f1b44a244849872215f2422c5eb0be2118a41ecbe31bd210e46f04839823e047436f47ed9902060c6a8472f97ae10ec6a5470f81ba4f42357c1a31201186e22e84570c0d00d600680491f8a00d230bc4b121e5183e18e8358820b049c94891b1020a042c25f91d68b7b003496344958ae625da1cbc34b01e10e56097934285af01c403785cc858b1a8450541f38d421aa44be41938fb6407c35e8343100e0c3c2d492e080d7026c53440699bba0ecc745406781360b141814065829e053409280dd020a0c0440d8085007343647998146806f1e7c3f5873f104a13b42eb86fc806b4bb41fc859708c900ce19b87ff0671004e2de865e80231ccc384400d953e0032007c6a9299500361ca88d3032600344278011053a003a006c85f001e004414d83970326019c034829d06960d844288385238a20644128f430e822a2441c82b703260194006809f076e0d9c0c0817f0a4e318a007c0110536003c019803704ba004c42f800f072e244c0c988490c2644c2009c38d1125004600783970022244c0c9885100ca01a4159885f00ce00d4019800d006e00e404f852706c224641a5860d1c8a381465c8e4117d2314416f8439030e1aba008c00f1176217c1c28193238a20943a080112852213a008c85f238a20647a192a52672217c1a5887b2296225a007c85f001e0e54469400f806e00e400788b100d2019c1b086170026003c03589090022064c0f9884f11fe183c3f6888105ae44c444b42d78d9e0e74818406b8326213c1c2862f002201a42b58a910d9640dc2cf88ff03e2415440c8f43254a225c30c8f6508a648c2007c06900ce0d8430b80130b52003c03588fe801f064c4278067001e004401b803900d21854548858b03e6242433f86871ef6220419c9207020d01ae0c98013109e0e1430c905510323d0c9528ecb112d004e034806b002615c416b85cb0e66481216bc013069600dc01c87332069004e01b8039002622c4009834b070a1aa43728035006600dc01c8733240e383c7478b6717e6333446d82d70d7610e478f843d1d3a207c75387db203615142998f1d092a3c12009c34b00d201ac3999207002648142e5401380ce003c009806b1522137c1fc8ea1020e3a544514617872e24641a5819310a2186454b889b0e66185c716829b25f9185e1cb89190326214454b889b254a1e6c39985a9074240ac47243a18fb61a941a5941a84e3089c1384397872a205439888d2872b216c1ca819300ca01a430b82b3108a20f43878037273a0e5c7d5872e872f20f41ca939d108a186c387834728ee0e841cb8866872b01a430b806b108a186c2e7883d144623fc4378909072a526c360913911c10e56422819300ca01a430b82b3006e0e547d58896872b185c41e884510563cb4952839510d921be304862b1fd23e6c7de485b8c2e22ea422c70f0c2e244c41e829d10b6222c387891900ce01a49f7884511360e24437836106963922445c6170326019403482b290b7185c385873690af026c79d4703856e467a30bc83d0e1e216c46186170e064984118888a8e071c3c41e885b11861cd442d93ef053620f4315870f1186245c482886d0d6e526c417877d1f1e074c1a3885700ce3f9c1b186170e16064c381867f0d0e4062482c29b107a216c48b862b056e4bf41bf92a510f60d2c8cf879d0d821afc3be88e112123e3c0e9948c918724649f786190536498448b823110de241444d485b8e1e0e6448c861906fa20f43878033006e1adc422889b04620e24130886f29360a6c1a58f18908b1adc1be883d0e1e467c15b839310dd0e560c9806500d20e54422470f8e1e182c3118641150a230c35b885b217d2a1635088c291231cf4845485b86fa064c0328069108b) (ReplayFast.packedGroup 6 0x33b40be81811aa532866da86431be9316662c8ca0982f00f460b4daf8c86374c6d74c13830e304a6e6ce2f1cee0ec47214c599ece3dbc62c8e249b6736cc6e68dc09b2318ec6b6c46508c210ac1fc4ced9b2206146764d0f807a343a650cca119511f8644187e099cb33940c08d1e9a6305f40c28d8a966b0dc459a8146862f0c5c1ac4d099a5e06046734c19983230240c38d1e999734047a6818b1ad92f4e1d98e9a97a311ac6848bd10eea2f4c3ba84391a312fc66d7864319962fc4698408b811600a2691c02107f13426202840d1cc132be1d88d22994332843218cae98b311ac684864318b1332e65c8643199536be6d786431b8d38be1d783b31c9938b66e983af1ca138967b387751a01343e020803f1a1d305e01f803b182d2f3e70682091d492f2e0c2818317961c7c5e74da3808e084c03c488391060b6c16e8da28fc31f8465182d9193d3196698818318c931b663693d69b6f36ec62d81831a4131566dd817d1a41306660c8c090e3e315265fcaed0052071c1814cbd98ee37740c18d48990332e41d78cba984b010c6404bd1997e2f4421c8cbc90f321e46124beb9b76394c1d78e4897bb086410f82fa979b2f3405580b317d52f365ee80af1b652f265e68db7015e02a45e44db797c2028c6204bcd815602cc0528bcc99ef35d462581891a1531666d98db919ee10343ba4c0f9a02063c6f54c098306061462c4c079812326c6038185181d30de61b8cf7031e36da710c19d033e01e242ac60b0d4221526f7cd7d1a42325e0c58e70981b32a464b81831819364e14d8e209aab364c6f7817d1aa9388683683b1075a3722681c1171a05076e2e693c100f106860d081da8823012420880789c331bbc083871b23ad383e0238e0e81ff033407f4e11830e060c6af4e0f95da00a40d383029937061c0c18c9a9a07046c0888d029933044c08f8c989b9b0eb46e6410981ba0422602c28f23e52fc60ad81571d4a2fc40c28c051d5201ec21d8c65089e3a6a684ccaf0eea3422349c6930d12108c20b84c29ba337146db83ad1ba1382e7058e0f041a07fc7174e0f9c16388c1018e469c170804107820b1c49380e71881ff1c91378632c827f22a9377e16d82df1c15368630384f928fd338e0948b4498571b44264434386860764187434986920c4408a86de8dc71a841c2834b0dc64a8a612cceb1ad2060c617487990f205fc0be8c1e939b25c44e6817d030230924b8cc2b139a25c2615cc2b19c6063c6b84c79887610e463c4c05a36a024a600c1190e952ff66008da1180a10dc5fe4da1887210ec7754c019dce300421e8ef89b3f081c1058e089a97149c3954d2582763f4c7a190f11e35341e2ae85590b7b04c406385bc85d708b40dfc5690c3a181a0dec09b05d503be31c9084800f03bc3ae87530ede06fc0de8053000d33ee207820f0db2135a667c01d013d16060d38f77083a160495d823c999b475c9164c918dca43ea409c2b706fe1aa4409480986fe20224e6c17f1399322e07c905b02fa060c6184c879bbe10f45f04c81817601e263fc047042e01e2628c4ab0671313623c847300f1311e2f885eb008601242344c3f9afa364c3218d9e892b0b7c24a48738be617ac439430f8d860c3a619ccf1030630ca60ac28d088e181a5f4c62721512f8e2148f4097b718c41954bd78d6e53525e2ce111cea0b746674b9f89963522402c6a12a3d1fa6a22941c8db735848c08eaa886711dc2b04365856e0dfc1b24431886210ca2c8c2b50dd2120407e88050f16452224bc6bb0fd21f6c8958591092e1b6a5cdc6a30f9a1f6c2bb86dd03660cfc17e4b998d860e0415c9397265a2064a0e4b978a3e2cd25cacf951e5e455a5c9c22f25ed2e461169134971f087c10d825c93cb1bf417e82c303e1217e1bc91d10d320b3c42e45df8706217a2edc5df0bb6530a37ec2bf05f9079e10c82fc806f079c01b85130d9e287c3988fbe83cf00dc50e85130d9e448401b851327d6286c49b863b03ce48c44ed41e78c160e0445a84e30df900de28981e70a2e4f0486485b513ca00da4f4c4292422141c7c149e5a91a0fdc006848b03da0cb42628ab50aa2433201bd0c90e6618d491893eb0d9e00dc4ea860b07022e2c4a292a31032141c7a7403793ca250c09d8507006d079e28990c90a2e1cc43998a2521921cc431a923127d6079c4f0897f145251dc49e498d93d2291c4a394771319079e2b5890121921ccc39885b5140252341fb91390912079c19684c527c644da5c5c2270702189414e860b22021e744108b3fa82e19c484546fb87021bf2108c211287500de1c094230fd600dc412866f0df520261dc90331011003689c948d042e07b41fb86d30c6e512459f84c31ff2040c0948ab5001a11a2005c03f0016245a5c0c38926fe08c4160911d0c3a073c9ee46fd8c161bf45bec821103220943be8f43283d1e36374878c96eb388470c858f1c052db61c08f9510563cb439e86fb0ce23c3a54bc38b152d2daea4e931c96d303649d94b67a4223e8c2204b5b815a07fc8138794801b00348024b59801a49fa5aac00d205d2d3e006917694cb00345324b4d801a4772219c00d08652d160069274968700348704b3f801a529a59cc00d2651143e006850e966f0034984485d801a217211dc00d04750b2e00682ca966b00349c64b2d801a4ec2594c00d1d21)) (q (ReplayFast.packedGroup 6 0x18ec1238153084637b489b8b3722f24bbc36585b50c3a04a48728175010206ec7bf92510f9e4fac63693d9110630ec4b4823f870225b20ddd1bf04be1194116909e82a702343208551048e18ec398853b0aaa151c9d08cff006a133c0a986b30c1a08fc38d8985037605d211fc63b0e6216d49548ffd0b8e491434790dd05fe0fba0a9c63b0b0e33fc3778153037e36cc11f846508c246243af8ce318da316211fc17519fe427c95687cf051e339470592e3190208fa1f7d067078a0f64831897f137e28048c7874687b31b8c4b182bb12d90f164ef897d269e26f21a6c4091ad609fe6d78db8848f14ec09a8de7097632bc230423f88de3162040c0810dde15fc12281c5236e2aec59a869c837f092c12094350ebe06fa0a9c6ef0e5a19fc0a9804e83771bbc58491b7047e427c14787cf280206ea11fc4651a3617c48df8ab52802433c182423da37e11920edcca505be0b6c70241bb99ca52d4a80921482a751e43af91a2811b190401a8cff0b0e02349d085550aa2151c29d8153025e137c21190b50376035c95680f706ba49145f281db1b4a33b43e7823d24a231b211ec6ef0e5a4a048f881c3047a123c99f41db825e035c07b8de711464fac67641bb8aaa151c0bb4153806a15542a3817a821336d46e783ad1b85038e13f82b2811b18f41598256806b00d42b6856b0bfa540429d85512a0900d6123815302ae161c1238cff0a7615542a885470c82023421192cd1bda44dc0ed858d0d9618d42da857102520dbc0718109049208fc6768de112c2438c13485a7182e2f243438ce5036200d406593d9069a06ec1e2820704022f9c21d8e00837715542a88547181a1fb40dd8bcb030a10f453d43c588da53cc64d8c79178d0d366228c0f086e0d32084c2470a7619040468ded0b6a161c89b854706de33fc30e86350d964e842a886ef19ca04244cc8261045a4f22084c57f048607141f7860081c733941ec408d8a7619040468ced01c6500413f85b481c7151c29d8247011a09243208ced27d6042412886ef047e18f4303875f286a15542a8924517ca2614688408d871a091c67f853b0aa2151c0468ce501c618d4a0085b525ca1192071c63b24e6357a046c393274233fc2f88605011a4924567408d848e15542a88bcd078a4ab462c808d28e611542aa853b17c102362a88555078a091c1c9838d13324ab42c3853b085a2f3462c808d0c0a17c40a380e30046032c967867f2552274c7a984031c162fc45e98d0c93a74fac5db44038dde3d4c1d18e0b19760a2468789d31a1a100c1d994f31989274e3218bd08ebf106c4e94717830a32322c3c0771bd50f16123853b0a8e106c86583d913a613ec1c68d46848f0f14665824704b609541c6842309be04a4097864100e644dc3778ded0c6a181c4e990e30d0a1a1c073853b0b6a4f0455a84a1a7e237321e2cccb04b6091c12a824f0a7615542a885470dde0e4c0b483c528f21d7c38b871b0d961b3c30392451bce161c0948d6b0941161e25d90f30b0d1d7e1e294790e621acc29d85510dde4aa438e8d730c0e1d7c09a8ca1094314ec2aa85510a8e1284a39845512e1128692284a108aa31223afc53b0aaa15442a384df097642cc92492450b0f3284250c4a10ebe10dc6f243c58a7615442c3841b25960f641e2950499ff01c403684de999715542a38ccb084637d2665c7311af61acc30e85470a76026c2aa855102e604bc7be84df0836161c1248ca10ebe332c21b8cfe9af719046bd86cb1bda37a26fad4db09bd37b621185cd1bd701cc26f4de99af6151c29d86cb0aaa15441c98173025e3df426f841b009e49146798be49af715542a386ef1af526164c28cec9bcf04d49d792d49af70e4c5b481729a03322c6774ceda38e455426f4ce5891a351a084c129021107c601381f09137226c7424ca199da33cc3218a6b99ca06140be8d7a930b09fc14294011a351d7e6508de889431d7c6f38a6b1bd6340425089849bc708846124dcda5720e8a6d9cdcd1b65375e2f685ff04c9370612082530c0d36967168e7d0762391a6cdc5ed0bfe098a0fac32d03e936462f890f897cb2f946f6843b1be9095e2f594be8487090c12b4d7382523862624cd73189206346fc42f5a57a0bd40a34cbb8c7a0a52231cab508c532967038e3d05ba32ea651c39d22b9091612c8244933317c4a2349978c8226642d9899690130a7440444099946375a201c40908063b82651cd911d01327e6eb8e5507663a02441c883193e328c16c8ca499530b7474b4c4182e6093c0ba4a6b9b3632a24b7ca5b12de0e049f34a638c1648846204a5b94c629ac52d4d9b9b820b746d249a3822e268a620c6a92115306600f8c4097c34f641d98c18979b2f345f04d91875e3aba6b5ce5b07663a22044c0bb184a0a9404f80210112357e1fc95049aa72ad422f4cff9ad6378c0c58cfe97e32f441d98bf0979b02c45e64be1979a02d40568be09a8f00849f04d2986e21a72679ccf302fa06046af4cf399e606146cd4d1b88c210546c84d119db606146a34d0d9cce061468d41bb9a52343468882dd03752f3e5e78207041e3872620c023028d303e6078c409a33039c5594cafa7d6498a3f0c15702a21f82640cc811a320ecc6574d199cda10dc68c4c81830a320474684371d4532060598d53080a1dd41d98c809aa7397c1d68eb499db) (ReplayFast.packedGroup 6 0xec41d78e4498a7314c636cd3119d5318612b931498b3062c67e4c339866372a62ad2e91cb9314e0be8d44989f07040d8469598ea35140c18dda87bb0f7c1ee807725291a267818d5d093e3bca19bc6890d2a0cda625c0cd29e5312631f82ea988b01c48f04c3b813647d261bc18318c108d6350913a83c708d40f14c358c463cfc2774c339c7e0eb46d84c298c323f1a60ec347144d305e2f885f90cc92a36000843d086e2a323c3c5f50bda1e1c32f4c158d6e0adca788f1c982704d47f34c0f9ab6513c6cb408b9832351c06e808a981b339c61681831acd3026211841f0cc5300e6ec8d4302fa36225c4c423083e199a0f1c1e305292cd6352897e95d7010c0248460950f07b40144a839de6477c71d42ad956a1192155c2ab055a01e2540c2af056201e253ec63127be117a53ccaeb030a2f0a357ca8714fa29e454086af15052c3e7d48d8a8e87118425a825a850f182c3a1427b84f60a1c30349cd988a2cd46ad818319110b460c68c3c837b06f41684327956a5042145c327051644d24b8c9cd12e230cc0c28c1290532e245874271853a09c212dc82904b65382166c69905992ffe3508f9e9523188c54843358d360cd25fdcc1d18752ca62868b289187003446140e38426038a4e6c139139903fe08880fe97e31b3c6514beb822e32625e4c1fd26492d660218b588e1b10ac3864afd87262bf247fc6b911fd2ede354942c97271884a0c4b298de22ca25c8cd431b12062c76b4b899712060457d4b379b5a344c0c18c4e966b06140c38c228fdb1fb47684a99808200ec63e49d388364bba034c0691cb926162fe85f508c925be77d900f1ce11f7e3ef85768b8f171c77a8c0308723ba241ecd711b8a32b46d386af1b551cae2aa81728e0b3e5c7cd88ca854f0a9c41e45c78b8e2fec21b8bfe8b8f10ec21e8ee4885f17ac2f98292854f274c643428da69a0eaa0dfc2a7054a01e20ddc371074d02266698cc705b232da01ac641006a149c8648089025e4b14395863b19fe37b499384df1a36106c939842f013e0a140dd81550a92171a0ddd4d302ba2ff2061c0c3037606040c28cee818735bc682818b1be503060608d751a16062c6fd40c1953205f40c08d60811300d42938bc90182030c01a8527219219043958545011103060df80c301820a3401a85270dde3efc395863b0d16157c129824f17a2535c636882884b7061c0c28c2881870a340df80c30a8a00d429390c90c8205646f685c68187149c01a8fbf0d9e1a2c347863b0e5625bc0df828d01861bbc382844717a2091412d830313091c162938035037e0a3459b8705006a149c1468b3492df00d4293828d0abd1c160ab93db10510a360df80350a4e04cc0b1828d1f7e1c243478b9106b10a362a980350a4e190414690c901121caa146c133097606fc0b18527006a3efc34782ff0d1a052c07381650cfe1c142a990c91a361cac5db828f051a18ec8348fdf0c82117c6f68ab5172637bc5f5864312dd2fae7638be7875a3ab25f2c1570dc525be4b78eba97c302a405a8c5a8187030c2af4bdf8d522dda5e9d09f02e52ede31d85531a3602e404f8021085e540a0a9c15327ed20a66858dfb031e312a0dfc0350c8206fc41490f3101633b2414c1bf05362edc01a8527219219047df872b0c7619fc347868d0d161b3c044846b083e15140648f3117a620a40bd817306fa04e41b7814719ca005ca808ae108d217c438093d9072625a40f9908b16ee20642f086211e860da44ed4bd392c20a148c183a304a2457a044cd1b050a471c8aa8088837f19040df8545176e00d429390c91f7e1cac33f8ded29ae05ec0b9836f19ca4b8c02792451d5a37f47394bd1982a021a5e6c22d197506fe2938035037e2f268e690f2837f00d429390c90c8237b401a8bb71792149c2c3870925aa06fc6508bcb82b61b8a5e4c035176e2f1e293855e976f04cc26f841b006a15242a98bfc815b02b40578e6897230bfc84d830296ef182c97f908a96d30a7459bcc3718124f3c68f4b3592e2273454cccf5030a367253dd04122e929ae5358d6493a710ec21b8bde93733f6c6ea41db83b632924cccaed060526161ac86e291071c8c69443c7878e1242428c8511ce5076e0ed8cb905b232ca43ac6830d321a5c55e485b90ea2a62428ce270b1e39923f6c6431dbd1d7e5c891f304c11d1e6298d770312345a38bc85b1b311b8e6c98bea8b8f06fc61f817d1aaa09fc3218d628aff37748588d8c88131024660427d88ae09f2204cce10c863372201c17f18ed0fbe77c8e6f0c863c221a6ccf7069a30d40c18cf487b30a7497d43c59c3632a466d434d82fe05f4614427f98aa35f2123cd011916214482d41bf9eb236ea0ddcd9702fa356a0a9ce110e2e309a046c6990d2e3462040caed05fd00d604680350dde190426793a10aa2155429d8731010204bc25d815109be108c85a863b048e117c23085f10bfa32bc0a986b30c1a49140dd871b130a2da406c90cf156906ee39892a906ee0d3434792c504960bf467993d5078a0f644b44153811a154429d8081025e12ec2308caf0c7605442a39413048e137c85a841b08461cc42aa80350dde133c02781bf0d0e1a7c6ab8db30376054c6d2827e837727fc4ef8a2914162ddc4de41538b5e276c50f82bb13710206398853b0aaa151c32085510b0e4e8467f808d006a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366c14b8d0d163e3ce23f7c16b15962c5c0288175160634344d1820516551d3e0b58bb30002101c573874f014105b62b585690b8a198421a816d15661fbc29f8bc309f6113455644fb978617f434b816b09f62ee434584c3174a126c4fb850714011fbe2b585690b8a10d45598787800210dc5d746af82fa060c5818057155119860b5856308ee298221ac56b0ad217140b58ab31779107e0b58bc0880b010c024879282d705ac02480450d161a5c202937b274210d2202c16b1a0a012402280630ad214d429885330f0e09bc20288a5110e266c9238902880b09bc6828049008a15a42b588df11fa241c44f88868193032420f8ae082df088c8c5416d95662c6a0b5c16f02d6152c32d816d0bda40ea0b7c16b0a961534330816d8a9629820b5c16b02da151c5b2416b82d605b42a385f50bda05bc202824b0d320c0c574865f18261fba202c16d0a8e05bc2a4840482db17d42f6850d02da153c29b816702ca06740cf8b551b36298432f82210bea1a2c392808f0d2e15a42b585c5154e1f9c26183a9164505b63ff800114fe1ffc357816d02aa21d455e89850a6a2a8255ec00107a20ebc5784aa195ee06045b949858ac253aca5c8ada90eb49346eb46af8a221ffc3578b5502e2366c0008875157a14d44c28733154229fe589843914fd2a863f3931307522e1c0c38aa0930b1a2c2fa87370e5a25844c24abd8bea17b4549c65f14c32acc9ba48758ad215ac2e28a61082e1f9c98987928d5f2c2c124815b0ffe2d9429a887515261ccc00086991aae0aa4a7486af16ba0ea457a4a938ad615a49338a9290eb2c2c28887ff02b62d9429a8abd0e6621d257acb8703022be243ac8750d161a646ab83930552517c57a8358957b087c34585f50d2e1a6434886830e6e1cb48bf925315792c2e3ff8b0a952700045598baf08722a4a559c5690ad62aca585c5f50bfe17b41c98261235a2d0433185690ad64eb4559d24516791ffe2888ac902de05ac0ac8ab30d3215bc125830316aa15ac04a808d28be2b044bf8b1d0ffe08fc5854ab382de05ac0ac85ff0bda025404b825f156602349328b090bea17fc10d917f0526333c5864aad830e2ab2585cb33161601445924b3d8ad215ac9364003800200c41e881af007e2cf40014b6580022ec421c8a94967b546459e4b51886e2ec221ac4351149125600086990ad2092c0ae88bb165612545654b3196a2083c1018b3096a32d941008b3c961b2c34550817f15f12c769408b0c880b2d4458e43fd80020ff42028b9c954b2a941a8891e96bb10e45894b5196a20ec45bc4b0780a22c4c05a8b06968317fc2f68b5d04c12b6e5858af702fa2b6a599cb0b023e2dba592cb25005e2cca591d0c3170d2c865a08b21040a2c8a687c00100822e8456bc437173924be4978ad6954b010401d8aa49a1b0e4c8d64ac9800210142038ba690eb1a2c348804706a21d9443a4ab795922ada5a0cb2116812c56176826095af2c5408a8ad6963f08140ff8b1e96d718fc5b54d0580c601848bc4cf98c5e1dda64ed2090eed306e10883328c97192ca8d449989322782600cc011c05304664e8183182130366068c1b1872062467c4c1b82fe05f460d4c6598ca371a1f2c3ff07ca1ebc23842339b7e0c2c6d4401f803e005400e823310b9317662e8dbc8eef199c3bb8664985715ac378842d22c92b4e1fb8c2a8fdf4dd456987ee9a073bbc72e4ce58be6410a66ec59b2a2533462638a4d0d362b0a649c121023233425f5cbeb1925293633f8685098d25264a4829d14993206640840d1e01326e66e8ce512f912a625984a89927340c64d811519253236646859b05ad08f6987823c9a03092c07181b099ef08c47d581b1238e45546d14cf58d8640847e44cb59bbe32d416c8cc2931749e44c54cf38696288a4a8c5af0b662542676c40b035d33961a28962931708c430f82571b22181a4b2c965068a262a670d243144533761a0834b1379336e1a0834b138d334e35b834b056e484c8e547df8c121f7a61ac48118691e3e2d78345279a19c43c74a6d804e0fe23c1c6c10f051b1636286bb14d9332e09c89e8950f31346a943f38da6517495b83f3150d1e0e3618782998f282c1a389b4998b1f74a3a4cbba14650ba65cc735144d32de07182212801297e52d8a5e87b3089c1ec47838d6e271a31cc6a113bd0dae350836a893328a41a389be86d70ae41b582ba890718e40f585a686d7174c46a84990f162a22115c7bb1351002e2d786b90ace1bac352834b056e535424b93a9101e120c2428f2d0f060dac170822b0452002a24bc6a52405064e15a8192861350bc1848496996716bc99a4caf86824ce2411c73f1046453a656c6a9146932ae75e8d3b093a3b121b6c2b706d9179615b86a50dd6179242ac5af10a932463548c90995318cc15493a2994b0e3c1bb4ca3871e18a263ccc791ba117e62f885f90cbd11162228fcc8fdb1fb472e4c5398a6376a63ccc791cf60ecc7274ca198b235a264dcbeb1a0632aa64cc02d21ce2692600c2010416389a0d4c1a90ea9029e10580a71801323620b91af18fd02064848d47010131ee5c7825d05e60d8232ac2eb045a31ea2e1c5c30b8201e2327c4470caa193c9814c8b95624bb2644c5f10bf2198a63acc751b1606246a24c87883a31fa640c40f08163bda63ec2bf05fd09ee13d83a898f3) (ReplayFast.packedGroup 6 0x491b45ff800244f22fec001120117d600087ac8bdb00048c140878002021a06cc00101b117760008f78894f000425345db80023d922e4c0010c0d1646000869c8adf28245058cb3140d07be289850514e63caca6588191e2e412c8978ff1139607bc4a6456d940a1c54503456b9e9e278a2b4d4cb10323c5c8258ff7146113ee3508a2a801f003c4c044e787021fa2264c5f30bf6197a156c63b055912b600086ef0e3634a224ac6330f8911be30688ca883f44cc27543bf877e107a231ca530a2e2912222c9c11456201c4c0443580021bbc441441f9496145c52b43438e2244bc8858342880b442c4af43d18d42532c40f87db10421f74305940514d22e4c4d4942f007e07fc23783d087fb1aec1a280fd217a0c4a115c6b90b5e08ac8d343e599760f92184c6a12996207c3ed86e50c4216bc1848a6887cf188c9148a5c87cb1ae41a841ef83de293a1e8c12119d90efe28c8a32872f26ec60e89dc86a31884a634153a7b2054c36c83511886061c0c28c2086a3320c6f84349868a288a0ebcc5303ae31b465043438d822512168c34306920b446b443498302061c6174343961e376a19accdb12c90c9e1bf8cd285ef01bc65b42ef8a2a30d2166c44508c10a5e575832684df0ad41a1426b88d632020fcc7311971075e0c08c58836f0dfc60a41958c4a3e120c1c619059905be346833482db1a8459a416b8a0e3e643f9866b085219d439c84e6811f0e4c593408d8d7a0d2202bc02b16b5006600c910e80a31b242c840318de6217a00cc5dd0bb5002608b83968007052c3f040018002000c004853d0aa62baa004c0510003000c0008009011a002400c80570b52000c0ce86990ad215ac0ae81631566549412588bb1fce2b044bc89770b5a25f200cc009000200c40eb8009000200c45dc840700062cbc0ae8ad10b9210dc2498baf0032150427d4031801200c402bc003000210f45468557152900c60048003000217fc2f68163086e00c432d946b043a097a018c003029605742b5856d15922e9c5638aff2526124c9688b9d0936195c5d6400980ae05ac0018009177a10d4a92808f00622a3a047c00302d6058c24a8b70801300040b5800917521ffc2b5800102d62ecc20380030ada05740a58acb1606033c3d8849325a22e8424d8bbb0a86107a046c5550aa62d4202bc0030aaa107a018c16b0006000421c81b7175100260018557083d000e3458697000600240288539006101466828049008a09bc45288b7110d00c69bd93a080131014001d2790012000c23b855114c1002600180010ad615b4018805100ae12b4a808415001213740ca85f50bda29e45598a810cc5015e2fe85f508be01442fa85ed000614ec5494051806200040ca80030ad615a4574842322f2087417b805100122d3c58440518006108c8bc8217043a07ec03985f50ad615a42e285ed15d2199429d82f70062247c1fe86970d16137c2668b090bfe17b456a8b0703f2268c57782ef151900c60b58003162e00c45dd924f00120614573403182d614ec5e0400382da11dc0c1816d02d600042ad80030d0601d4018819500022a3421b815115fe1abc0be8ae2806317b42fa816b0ab61a0c20b8663000211640288031032901460b5868300ea12f48a68c408063000421b9186800700040c1819500a200041e8866102da1904399818302d6156c046808f084a17b42fa866315921a2c34b803102463df41559007152e4ccc81e92c509260ea40cc8003170500c6028800107a21094564868b0d2e24bc2648787247a015c0188ae502fa2c02018caa5000200c442d835101763db45989009133e2e72047c0010ad215ac9338195160e16a40b58ac9011e05bc08f826b258a124c68783e684d705ac532826a82df2d241d883b316de05bc5af426b8d2e1a2c264892f159209ac3a7800084d7023c91f8b0707ce2c1c2898001011e00c42b48297077e1a444cf83e515b2118c79a408d8002060c0ca808d0bda17d40b68663030605ac2ad87650bea15bc13587ee8ecb0004345869709921d3c0b58a650a2615a43f7879312c22dfc3488adc811b060c000808d032b10dc589408d8ad615a4330926703062adc0b5816d0ab62b24399819501190f9e000803109aa06bc3e187b3052e0efc21b83e7168e118e0ff8810832b17d42b7819504d703745ac8462832b2c1c0b5817502e609543c9826b01960e4c920829703f22c8496f408d82d600045328513011e1a2c34b856909924e9c04681390f261c4404c88310ece065414b86910e9f10dc5d34691893e1d3a14bcad7000102360b58173011a01fc42d418382da11dc0b58b1702da17d42f6855b052e1a0c03a84170cc6060c3488ae70d5f0354978469182d61aba0c1c16b162e1fbc22c8aa903062b9c06e92f08d071a2c34c86910ad61a0c2919074852f05ac58b8bb3023e000420380510cc205b401883d10bea17b45d0829710ea048c8838f7d060e0b4c3b28bbd0cc61094155900726662cac7888b3a8ecb01440b585690ad6499c5a583b316c249343b28b2b005e2cea43ac16b15ce05f4581805780ae1e4a3a7c17d13f2280487789f6852f00040b58ba90cc205b432085f50bda2b2c14b86630e9e1fbc17787ff88722a3a3f7c16b18810a5e0b58bb300022b2c5d0804117522c5c08f8407006215a42b5926716961d3c3f78b5905de)) (q (ReplayFast.packedGroup 6 0x6488d8139252d006601b85110a1a283428c8505085220444df86c3001e25fc15a8a2902da442c00c882d08fe463c80f8a0104de00c449e4273956a0fc4014426f883e09bc07c8ad3143d00de0078505006e13ec13980831456270430986f71042207c40c87b70f0a407c3ed8fd3222a10fc5088309057a2602184c345070a0ad4171841f01f61ec215ec2c100625182139c85b006f00dc007818300630e3411886190fce056401840378a0a143401b82730c2609d628c823484e726f45cc89de83d7122c0f582968307060ca3041ef93b626bc18489de83ab070c17e4037936a2e644eb400f8a1a144401b8a0d006e003c28681d51412143428287090a6a4fac44389d70df624ca0eac0370a1a282401b800f0a1a14140ea8535136a0b14a65881f0fb6282c2b788a911164cd42da819313ae28142d4839f12ea026c2c441d5806e003c28685052056282c4da89f7061248145034037801e144401b8a2503aa1b3c37785110a0a10a40f787090a6a4fac4438a29127a2784a3b813b12fe13b423f876483df144430687d50fb21fac384853527d6221c49e87ff13c107562888a250dde144428289bf14520754500852503de4a8431e89e1045a09cc9b5816d277a285a139c3450d7a48ec23f947107c20f942978a1e83df26fc0ea8a01068a1af43068429127a189414e878f143e44e42d493b5241e1fe43fb88010cde3ecc3bc874104e613b20eac3450902145c07e90790fa6407c3df87db151219c4a178a1f0d9618d41fe4037801e141433585350a9600dc0ea93eb110e07bc15e8a2283df182c24984e71112277c1e887ef13b50756007866b006e14140f78a2321fa26ec35e86cd0c26420c2738345103e20944ee901f0fb61d0495087c3266a445449c897b081e0e1415a90451e7a45245db81d503361dd20f7c60b001e19ac01b84930a6a1bbc28281ef09ce18e444489af13be532c1e8881f13b61f6c31a85b50326222c1d1896d045a4ef44ec41ef8a0a003c3358535006e1b34249854b254207bc35094cb0f86208440f8819104a0d6464d877d0fba1f6c7e98741285e12142758625053a4ce47d883bb12f216a40c3827489d724ac49b8193124512162148e991d3e371483c84eb08da05f424281390f6234248838cc883df24ec0f7809b0f860e2c16086630d4e2b0c2458489142a05540a08cbe83df25f464d9338806f14d42828875110e21b40f780370a2e16343564887a416056c89f487590ea21b2441c38b121121d644189ff10ea145c0f748838d42532c40f88190fb63f4c50889b30d5a4cd444581930b5227e41ae897290eb27fc28b907f0d4e07cc5c08a148cd7003c815866a857b277449c8613057919ae335886da1fa44b44fe466b8a0a40ac33581ef0a26145c86486ac83df10a430588b303dd217e3478d568cd7149c9028fdf0ac211ac35685170cd51ab645089ff07a227ea335c60b142242043ea8cc5127507be4ef908113a9003e288850d001e2834a12800f0a1a282442f800f0a1a141431181ef10da19ac5b689d683df141428682c52996206478b88210fba182c31181ef1fee1ab2436d4cb10323c5c41087dd0c16188c7fb8f510a261ab62b0846b0c8a16a4a6588191e2e0f5435694391461217e007885b8a1a283a274c51909d204ec2148675252d1fbe31b90cd243e0fdc8ce848b1569003ea12800e8f870e2c42f441f8d7a451a007c5110a0a003c3e187ef0852278409d8519083d20464f089bf02763d2a3f7c6130a3205ac11a8a228f871444516800f0a0a184c222c4e713c5003e0078445222e143428887c30a0a289430686230852216c43a893d104e0a7441787dd0c9211ac81f47c3a22e1464a8a8f99104d11160078519001e14442828445085228a49c98a25137e412c1a2882d10564a5c80f8fb3027241e488d867b06b22a240be8dc8888b05ac7cc87e31375003e2888505145a289c0079117127e4d2c27d8445102221b2222c29d14561fbc5ff9081144216a489c8a02801f289c2888a2d0a0a270444185130a2e158450187c301f2003c1c58444801f260400786a91f9e207c0c0901f13d219d48a44883938214144418981001e0e147e7881f103232b40be901f1fa6452433a907891070e2c88d813902aa43bc42b81cf143121d68618a0102d627f2222ca2d144e234451584fb2106207c40c87db1fa6284450183d114421b4442f946d0889217e04d82c10cc62b0c23f8cca90bb331c4eb4397872e288a42dd5152151204628994de900f18343088a128fff189433c47f38a4e158233cc227225219e43c647ef853a16bc5ff47e99b1e33c424f8d948fc3427c12d47c58d4e28523e1c4c5089a096a00fd4b104b50006000801e8c97000432547c180023452254c00109510ca6000832884f7000413d464f8002193a3d6c00128f51e4e0008dc08f0f00046144765800230ea045c001011506f600081bc865f0004197474f80022f4213ec00104f9091600082448487000412147398002368238ac001199916060008580820b0004082461b8002186a372c00123611abe00087c08d3b0004457469980024632257c001095d1a5e000885c8d2300047e5468b8002523a341c0011fd5199600093568cc700044824661800246da144c00105111146000845085cf0004173465b80024b0a174c00105d1195e00091d68c0f) (ReplayFast.packedGroup 6 0x39a472e807f1cde056c0de8e730872398c0fa81bd1ce6394c0fd8bed1c120b7c0fe80071c4e15c418d828f03e247f20fac439232a398a0dec2090406382471381a18636301203fc05b1a4204745f681971b6e061403f8e70823b016c69081851ce2065c6db8e5d16a64a9c9318457051e389c08e81fd048a382208ec05b1a42065c13f8db702a2330406681851ce2113c73480690d0200f4a794117832e016c13f86e3022e055c5f6411780b634840c28e71032e36dc13f86e302b639bc03fc44f05b101a61ff84591cc9016e08e805b1ce206046be8e5d01ba1f240cb86e302b6157202dc11d1cd6016c24984b9097e12f473281a1198200b403f84010082045c03481ae80ff02cc0528e69089e316a034c05b097212fc03f8d7d04862d4c0fd81f51c9230041078d9f034e39cc43d86070b2201d408092db00d20dc41458739037a17c42bd940f048a52da034c19700d107d61218b53024e0414437809b1c4e080c95f8e7283432d4c0fa407f823a016c25e8e65097e12e4249824316a605fc62d8e5d0f9239240d0807f198207d688387651ef901fe0bf8c5b1cd6045c03f839a834339240fd8c01041e367c0d381f5051e0cb47398599215901fe059802d080201043b584d70eba0d2ca18405b80b639a4227811d1cd6016c73481a1258a090c0838127198204340268c5b014a39741968c0100fd068620084491cc901fe724802d022e00267f1875d0012402a02dc243020e049c086811d032e01fc0108027034202cc09392c5198200b40368073022e065c04f84591e1a016c0fa806880b739940208f0d04d239ac205807300ea0c1c7138c0100b63cd43b9864103c21734428407f9cba0474735840b0166090c0838127258a3304016806d021a0c1c0228117032e0cb47138c01007e016c3a487730ea201fc0d0cc5b02fe35f45f2819717da10ec5e58e6e80ff068403f808517da01f46be41a1813e00a413481a0848704740228117032e007406580d501ba33046be802d02fe316c72e8681089e11647348e650082148c8c0824302160cb46008563001e190479a4243998239ac036809f051e3004958411d822e047418c8e5d1c924acc94c86171afa0354196817f1982389c6008c5b007e1a040168b5308ba113c22c84571cd239941ff876b19321d74729929d04863822340c0b30737113c73443199cba04740948e71030e060462d8d7d01ba40548a684ab0632498c0ac8f33073653e218cce71030e316c0c08d7d010a065c5f686e306de051c0ad94af1cde111c16cc43b1cd1047672e91811a6e12c46be81811ce1045e5a9811f023a044c08b8e6b1c923484660910701aa4b1419283190d0212ac2c841a3a4c6111c33240018c3200020b4c1a302d24764660416982d2394c16c916c86870d0c6954875986e34b2436c12119f5216e167813d1aad21260a687ce88fb11f48be48398ad6283a408c9750ba226d2400ca2d1fe2287a3ffc04506991b5e3b282bf18a1128e18886d7094513de31d93c709ee53fa3f9c51721a11f868158527006a15a23e9c477178d15a600c855c89f352d427c81748427084c2b447c387022df4845434f90720d3c1db47798032156a3bbc04520c9195e32b810c8eeb29eca0b46db86b239d2359cb9f1f710fcea2e804907e51ab628888488ba31b0c35482b5070a0d0435686b320aa1be42e88f9519ea20b441980fb0f0a407c3a0919705c64df479e8205034606e48d293448d671b0c40f8819104a407c78b874122921f8c0c28f3c8d5b0d041c286a9253e0ed42e8921d0f5119ae007855a8cd33cb439e8b3e8bff16bc531456f8902145c69241d5858607522b4d1f313c914be32685c889d70adc35483831e8a4bca21fc6d3256d10ce32d835887cf2f84057926317d90f461e8889f12b216cc4ad43d192aa25444a94343893e127474942f98d4248aa143c4eb0e120a1a162c63920fe279a143c4eb05f2003c29885450a1a33fc1e88343222e1414219843f07ce04e414382c50ad10f9e6fd8d9d1dba05f41f383af0db510fe2828a230c2608d2219c50508650f4667f83d10a5e12121e8c505222e430c1fe860b087d0d0e6fd8485255a4e046ce8ccf02fe323a17cc5050a1a0be428983d10ade0d0c415873d1f320b14841456f89f6283c2b7907f1491176e21c8eb68adf420450144338c2610fa1e8c2f90a6632a217cc43309d614c42a2850d0ade445c37a82c70b0e18c429785c309be04d417c86191aae45142ed813d07a20f3490486d30d6617fa17ccc170cce18c482b8c9d0eee0be436983388adf14342a2853109d632a41d48cff0c62170c9d5856f1832427c230931f19ba40ea2e1c4230bf249ca2c4ccff090915be1d481d705a2333c9c0452f99fe16749c08ccf08c11196318846489d70064298850d0b0e4b5487980c104b613ac0aa815b010a020464d44eb9d5637240c28d32890b1f840604463971233e21fec3fd08c5111669d8ec5030a375221fc445141d0ff628c851b145d0fc676e8ddd030a35221f2c15b12e10f4631883d10bda02ec2f8809f1a46415a1e8c6311ad908fe1c2823e8777283c50389750c4e1afc30986688613026c9c242bd820a32f2137d107244a0bfa01bc6190bb500c630a85c30cbd006600780190e6611dc3f940198a2200dc51680370a1a14442828a0d137e10a436188110a32))) (q (q (ReplayFast.packedGroup 6 0x824438426d86761cd4435834b212e231447e421d80c2006c2c68aeb0486018c32085cd04fe144c7f8882f0fca20b435f86e70a8614d402f80490086147c291884504da23c4471891b09020cec4be8361118a240c30485ab14ea1aac16a821c84db2bac29180610036163412180630c8217342898ff1105e1f743cb853b1006164c2d7826d0c1a26a2136c049008e010c14d8b6b05160b64136883e85b3010c0228c27093e3212145c29d108109fe575801b0486144c7f8827f0a26147c2918f9911b109fe575801b0486144c7f886270d7e150c53b86130a3e23c4350827f0bce223a13fc38d04fe2e0416088ff11d509fe02f8043008a01841b08865070a0d2c62e424395d6149c46b421d8086011463240b78a26147c29188f7210223a200dcaeb043a1ccc46b87330e6a150c29d853500be01240238061048602dca44862d0b760d7c32c884f0092011c00d8043008a018c5b583db0756327c44d88a5086e34f2121c90b121a147c29186a111da531446e421d95d6087457582430a6a0124023806100c618dc2d185cf118a233a121d3c11f4d087629a85130092010c483890b0a4e211448886b7209620b43ed821d1f4e243210ec21d06765354434421d8e6a241c2d988c511f5085e1a18d2e84130d2c60640b78092011c316932a815b190402e806104d20a74056409da7aa34240c2817d1b01003636886371f7644e40069449042e108c26e8209189a01e4827845f013a02dc05d85f10ebd0826006913908463eec10b86d10c6e512426e9137189a01e422f846128b617c404e88c323e61a142c5400da2723eec10b86d10c6e51248b3800d0916137454341fda2723eec10b8777020231343f741f5853a0e0430586eb0c4a089c0fa86f90cda19c43ba941701321e743ee85e928ea109c7d041f5844e1894375882110321df43ee8f4325f651d4a2c809908d616120f8c38123f20ed433888910f51078617b82b2839b026c5768590837b4d1c3dd88d2835347140c9881e8033151c00c41698a1a057e27b812712fe1ccc5128a290a420d2c4f0933d127a4fac4df86f1085a504c624813921be285a093c23f024d04ae9e19108824f53d44f0411d8722142a08bca110a0e208a085cddd08063632074c42905dd035606e90e881a70eb400340ad8566001a050c5f920ad01fe09792c5220e03547be8f7109561d9203ecd370dc5016e20b8cdd0b3629b2029c25d04ae364432a400780fe348400380531cd6046c66080d5024239243e48e5c80a73974003807f1a42476c02992c52302330408c8e4880a7001c03f8d2116a612dc255859101363df466081190c1e3922003c05b000e39ac2a9853d00fe348402984b500fa35f4032846080fb001c735805309b614f473885531cd201f4737818d18b610dc731843b17da4a9c9774053800e39ac29e8e710aa639a403f8d21025201f4737804516a60c046be84e300a63304916810b004603842478e5d06520c7404d8e490e1201a416d8e5302c6045a034c9830a362652029c07f258a3482003c07f1a42001c66092c5000e330402d84cf00fa39bc0ae8bed087a01a2003c05b000e01f4267807f1a4201140298e710ab2341c739840f0142124c9498d7d1a6e3972050ce73081e031c03f8d21060235f4949849b1cca104c093922d021600941928c8a80a701fc6908007024e00b45a98541020a39a420580a11afa4c6406792930eae1d64249874d230248b40858023060e0c84713803f00a61d2c3b481fd1ce61d5470440539c4e2d4c02983e717c209a42178459122e078430d8e0903522142003ce49000e4c646be805b01e20b6c0a68e52814301fc69085230601001e02d8e49000e2fb43b0877f25ce39cc3ae876f00fe348409280bf0142108405640a1814201fc69081251c92001c5f6807d0ec21dfc9738e730eba00b42678b531cd2156420584d509260c04916810b1afa0094069804d1fc630046cf832d10f60cc42ee40d380fa39bc22c81631cca394c02084371932398c8d58d9e814339240038bed017e01fc690812500fa39bc3b0877f25ce39cc3ae876f0eae1d34074805509aa124c0508e6917c2498c916810b02c609a421b8023060e31f4731931b190e382448b8e26814302fc03f8d21024a10845798c7f043a389c0b48e08800f1d843bf92e70eba1dbc0508e7300fe34840038dbb0842049406380ad95e631fc10e8e271c120b748b640a180fa0b64737407d80fe34840038dbb0a9a15240a7816502c2059c7358d7d17da330472980ad02363974050875d0ea601f2050d431134a0b7c72492711c1101fe02d80a11afa01fc29b8c9680ff01fc73780d3198239a40ae811788762fb2069c0a11afa034c03f8e69022e39ac2ac840b0f62127c73284590312316a08bc0a11afa14f464b40a180fe39a40a58bed0876053c737407f8a8239c403f818f089a316a03fc5411ce2154c7358e65080201fc660818b029235f203fc49d014101a67318b53000e36ec09580691a4203548838f711efa1d940af84b9091240a472e841915e61f241ed81cd0df901a60038dbb029235f40c585231ce1016e6dd8007823a2fb40cb805b04fe36dc69081851ce2113c734800702aa10ec73740079982016c69081851ce2065c6db8681089e39a4034803d1896016c6908cc1023a2fb408b81971b6e0614738827f089e) (ReplayFast.packedGroup 6 0x16a41eb8613153a24cc3d594c914120a6c0df870512261b0c4da400d8a460fdc006442183e6422a1c7c5fb0be602f4043428d84620e3c1468ca4882714d4201c54b0a9e151c1ab41cd89ca125a00ac0150399006600a801887cf00543bc439b802a15a21c8c0150fc10d5e00a866a84e700541394031802a00c2007c015001d060e00a8182850f005414342ad802a0ab2064c01501910d4600a85bc869b00546684081802a0202045c01501150aae00a82aa8677005454041bf802a06fa198c01513310ca600a8e2086430054626431d802a2e5a18cc01513410bde00a92dc85eb005444042ef802a2d3216ec01508610b6600a8b4285ab005459c42cd802a143a165c0150d2d08ee00a823a85330054165428b802a236a13fc015165109b600a857484cf0054247408f802a023a128c0151621090e00a8b048467005457e421d802a2b8210bc0152555082600a826682d7005456f4153802a2b3a074c0150ba902de00a84f0815b00545624079802a2b0a031c015157d018600a8aba80bf005455c405d802a1ff2024c015156900a600a8028808f005403c4045846633f2021c6210b5e0d449138644803748849514017830a30f200ac017114a005400d8043008a011c1668043003600540248045098a154c4b840478aa214fc3bb401780c2005400d80170a9a018a00bc061002a017c00b805d02a603dc023801b0aae49da02ec01b00c2017400a80630aa6155c4678209016d018e021804512e1018600a801b0a7e09fa02ec0152661011e1cc8174802b05ac2828015003601240228217008e017426280610d6e1b0447140618036085c023816b0a0a018c6238153015a155c00a80610a3603a2030c04900864c44030805f06c201149ec80150e161a54388882b1e5a087443281450d060ea210ec1390696455c47881451131054e623833a81d3018c39a8049008a006c02e84c50272005447188df11b21adc3118145111a311c5ca833b10c502b6023816b0a0a085c03187350036155c024804500ba131409c801500be0184623833b08520d840568515114902b600a80e905de02b4679886a81d3012402284c50086238c431834b27b1018e00d805d0aba0534623870680bb15440a9404782d6011c28288cf0a0e229479988ac808f05ac09c80150036011c0a28477041223d40748914808f085c02e8493027200543858049008e010c623931120d61a0c615869b0d1a0ea440e851b008e38d414c87990439017602f805d00c2018c17a42178a3e05ac00d853f0a0a49dc46782098a0e22b20b5c16b003615040b582090036010c022853f1bed0826299801a82d705ac0228043139a006c02180450a96096a0b5c01500360124022814f0aa613144528049008a146c6ad8ef1093e3bfa0a9c243188e1c02056c049008a085a00ac8d72782005400d805f0086011403080630e6614fc2ab85510b9a054c9f5835f0159054e00a801b0aae14fc399805d0086011403082b3117e2da441f40ad82a6231a00ac8d702d60054056838b00ba018412882b30412017c9bf8527188e0d7c83086e2815b05ac00a8251041220549e0806100be0d5c02e82b3008e09b4056890710fe21ac4268385068207641c68e28815b018402f8357015a0e3441a8837070a0b72136c047122a2214438834110a60a6414e8e2284a30e7c145401582d620549e0805f002e0054022806104da0df41c9870906ae09444868169122a221444e887111ea09c41a08853210e051c473813b01fa339a128c16b04da0df41c9870927820944483887f112a21ac1a09127109a421c46f836b144509460b5826d0726006c2358709015a018402f83571ec2094416a8835106e0e8c6ff42d5808e010c5e6425186fa4f04022829b04a2092416c82d511ba21a41a080fd1a650b569e080610c4221545bb869f0d4e3c94481426d85aa20540b5826d0092011417b9087063200d418e838110ee223407e8d4f1ab2149c997431d8092011475c8d3b1d7a127c4524319802e0054022887f112a237c1c0831901fa051c477813b19d10bde9e0804705ee241c43f884d112a07641c08e3285ef02b441d838107463aca136c80b05ee0c741c0826c863b2454056885285ef0174030880b0566005c00a8043008a0c640a382f70e8e225414e883a8633010c0228521290d0bde00b8015028e360c09d88ef015a210a16ec047008a34ec719830b1cfd0b6643f887d10b218845ef427f8a8209fa166c541069909fe02187fe8487017c0318539048505ae23b801a816f01240228688803709fc46b801b016e0b5445f8aeb059a144c0b588ac85ab0b5428888ce85ab49dc46742cd8a3e2baa14cc853121a076444242098d9e0e74104428b853221cc345427f8a4e2baa136c83b015a225205bc0b70086012428984608487501c26f421d93b621dc0ec883a816f087400d8aeb0486149c05b891c8487010c02482cd15d601840318243214e235c9e085ca8487149c490421d8036010c0248fcd085a0874463910b119e3e64456421d808601241668631108a011c0308063214e172c2d3867f215d0826163905c82e3092c0b8401b84fe087400d8a230e6a246a00dc27f043a2bac00d82430a263fc44158fb3105a1f6c2a1853500be0124021804500c2147c291884504da245447a88e71f9a109c3029233027204ec44e909106c2)) (q (ReplayFast.packedGroup 6 0x24d42d491c32489039e1cc80e701df187c83e40e7806e0e6428886290d3e0cbc51180e7137649dc0fc88c50e624d243f1882d0fb64cd42d4882b1f660d241cb80ef1426425c50d40ef87321444314868704620de409c92770e625184197913901de109c10940e78a2249dc0fc832f26920e6428886290d0e19fc93b873103f223148de832f0c3e1bb40d2822d26d2074404b809501ce04e40a38c19029603740c8825f060a10d20c8ca23221620ac7d986870d0a19fc0c88c1305060cf413d842705e20faa141d10b10563ecc14180e305021e4c21386950a460fae01b8213a1ee13ba0c8c6870cfe10c2073c61f073214448de88c5034a4da4197927703f218a4343868504260fac21780e702ea03e40cb8191144510be11686870cfe0e6430f8f7d085e0a947b4825f086b2e8c19c442f845a1a1c33f861f250a4a1c218825e87d7084c0e88095045a1a1c33f8029085e097c15283eb02ea4a1c7be843087d71a1c33f85430aaa0ca40ce924907d6041c218d41500650fae342867f07d6130a217ca230d0e19fc1828ba3299a0ce4a5a80f9032e0642109c6870cfe07a49ca81c1042605d49438f7d0671084e51181970652492419c80f90323442c4188767006e064409d89dc83a308b48928265043207440118c1902ee084c0bc41a5865e288c288927703f21adc39888c5237a442c41687db117222f44bd8a1329aa16b40d285a91436277442d87f102820fca197c399102d0c9615f809b258a0cbc19282fe87774da43f8431386a6072437e426fa9ce278a11bc6d50ec9084e0ce80f6817b02f43a740138c5a11ec00941b59e2e3eba0d2c6a30d6e0dfc15b834b064e06dc3819213096e047c3d3880d036a0ed4a6a80b10b6e0a8a01bc03700c3283c0d28a0900c228341098037141e06940308237141906960308a0d034a00de0308a0d006e2174217897507260042030c399002300dc4eb8061002228342be8a050c5246f430f869f12ea282c1bf82b7069609bc50786b7121e467c25b8a09126606cc15494e484df004450680610c3e1cc43834011806e0044137885d141d09be01b89d7002209bc30c83810e663acc1d182a91f0100460088a0f085e25d4309831280230044137431384de00dc4eb8381153a24cc15494c9091d09be01b89d7070228241378a0f2732282a137ca09046e084e4998625042508de37a863d0dde2824305803713ae0e0450584ab254626d440f8819104a407c3ed8f430e8208da109c60b006e275c14e80e522621dec3fc8975032a191c0e985a906ba50045029353140d03961c0866880c3282c1098a0f00c224cc13789b50a0a00dc4eb88a901c909be9f58535101508de01b89d711165084502837f27e625d2109c50500c224cc01b89d7042620ac39e880501c9084e01b885d22163ef45038fd1218501860308213141d018611b920713ee018407242378a0a00dc4eb8a090df60392109c03713ae141431586b716da03962888a0c806f0e3401b8817006e0394a838a0e81cb282c385820312ea00dc1a580e4840700dc04d8511194500de1c68037141a080c04d90d326fe050410989b5266e283c1dd85f500c64e0c0e181e506362792109c20326fe05045c08a050582026c1188a0d071a00dc499830728c2282c030920d13ee282435780630c324e0c0e1825f20f6084a101c975040626d45068037126632bc4088a09034b06945074203941a0e3499b842f141d069690389f700c2282a01bc037141503965078a0b14121ab44878a04806f0e3401b8a0d01ca14442be8a050dc2282444b8a0f0e621c9a072c38d21b226d40728a0f14160d1401b8a0d0a2215f4502890f0dc22822072c38d21b226d41cf908d12ea0d0436d4037a1b226d41a2803712ea20441ac838528de283a01bd0d9136a0d1411b9091211a04f45078431140a243c50486330c3200dc15490cf0091018635088a71156124c35d8061141e039413789b510ba0d1486188111f5e03f487f82c1105a20c426884d31356407c3df87db0ece04e41898a89266a3cdc10181a50cf6066c39d84a528c21d342c7826903b909be5078493077503960308a0f09260eec42e8389102101860308011092d018624b862f092626d41a2836b01fa275c25c803709ae13944ba809b05824dfc1c4826f00c212b407283cc80c30e249bf82c1013618bc01b8d331ed64f2c8769185090a070c030843489cb0e1488490531e3d135e39984bfa1a6486225cc9b501fa124c1cf87330d65125e5048497097226d41b589d6892f1bd450484bf092e3e342558a0e897f124c25f83bb141d12fe49986a114121f0c8a589d689731aec4da8345097224cc1cf90d3287a25d225cc3450c161a84312829d241a32bc9078a05280625d225bc2b706fe19f445844ab90164fb439b44978b5216bc8e18a0689171aa43098a8a885f0e143548a0b0d6e10bc9ad89d6885f0e3486c8a9b12650eee4fb8faf10561cf41dd86a9070a184c37c43bb93ee3ebc41686c112ea0afc1dd837d0702275c9bf8b8110b6282c0a08a050c262e6c47f85a907e6281a1ddc48b140a0eec505939928ca28221ddd0c30e1610bc4ba86a9077510be5c0842e891715c4245448f940a122e2b6905510323c5c7d789f703fb0fdc291800d03fa1312218c811086210be4eb8381085d10c65c08810885f0e4c1ae90e527c6) (ReplayFast.packedGroup 6 0x176c0b58eba80cb0d1c00483012566052424984bd1d72052c5fa806518e2028c75e8401008233540168e7f192615040d78ebb023e176a004c52305e20cf475c8459067a3ae41cc8ebd065e375429182a5009a4b140044399867a3ae49598d831baa05fc1a4c45918e10cf66ea833d2566360c1a38e7f02fe4a646388eb3003a24641d98006868f148c178433d8a464b1475e84011baa010429182a500120bc68c08eb2801333540048ebc823f39fc10382f0801337540168e7f0766394c08f80091cfe08041038e331c2a069c7ba8eb285e30bc470a432f88160c462248eba84a7003c2ae424196f60904129845085e339fc5bd82010416083c7198e530b023b1a166c041009a0b1622c8eb8854b02cc052828d9d76113c63842899d82053c6c142838802101c75c83c31d6d084e1258bf504263aec21e854d1d81084e21c8bf483f300dc2838a1e83df1b4426f41ad8786112c2bc92d7035a110c2e441e58c82003a0f1c4e3006d07461409312839b31d40e6818d0316307a0e6cc2f031e33aa0e0c5250a56100c06d41bf8c42483a0d4c38529aa427478f410d800628b44c08385209a20647e9810d0b52284450191392a1906960018a2c8323145ca85410d821a26040018191144228b49858a2a8323000c51686ab23ca000c51686ab0322141ca6588191fa641e423f81698a4605a20c8c003145a182435585130322278c0b4847f0d36332c6ab41918a0e10a41c186ff10323f4c289813b09da11fc0b4c00d243d04364c086ab0c22000c5168507070a1bfc41087e5272206cc28383850dfe20640868a26826f0e349b9410d8c32141c27088390de608c41c6937304ca0abc15486990fe204e40ac814b146a5144a2940698a3201a2080c5170fd1005624394bb002903be9f680ef0e66040436686cb0e321c6c20187330e6227844ee89d503de141c7fe8036820303bc39987310202277c4ec8807135e27844ee86a11116203c39e92a321aa484411f8505006e149c04792a8820303bc39987310c7a1bbc4ef89af13c22774350834527e608fc4b684210352207ca4f89da81df04dc08680ef0926202c31e8003020206444f8803502d214841cd416993620d1407e849322d234cc0b491ff0d1e43b410d89cf278d0646a1b81478d1a41aa09bc10d023b000c4f9410d8dea040431e9364820304044f580ef13e6145c24982c48203278401b83c101df421c4ea40e79f22442a071c1e5189d020e1d48ddc80a321e416892910dc9000e9e280028067018c266400b86361bf2001d50701ce002c42d86410732187c0198051012e02540418629118a4be433f868728c2000c9b88cf7238e45540718fe700520f7c08040ad932e25f2001c0ad001600cc1cc80830c521a1ca30916b00a2025c84f814b0d3e039c46280950006216c0d983dd01de19042e292450c1a043423584610a263d44417882d0fca1f743ed85771196285435b8dd30db9043631188610fbe1fdc78b83d51f7a2962077c3050d0e19fc077928500522e8c03981018e1a4fea077c687004e070408040ad801600cc1cc80830c521a1ca30867f25f2231430f8051012a025c118885b01ce190437680ef1f560c1421f80ad2a42459a077d1551a023dfc0718fe70b4a0ce459681068107002c019805102b20a32028c00b10b6039c320803307321bb44c5915501ee471c118861f04ca086402380c50a2205ea019c00b0a224be41cc86290d0e19fc8b5936906b2187c0739509023a000c118885b0c821bb431f940d00924eec019810d0f06183402885430a76115c22984830b8a051c041898b053649143824083812e0544680813703c6011a028c00301ce188c005851125f20e649b480330f063e5441687db105e1f743f2860d2a1250349dd885b009218fc314869f0d0e19fc8b582310c82014404b814b1a023eac0d98305052a11542d392450aee515c50a405181ce188c9b487831f2a20bc3ee860d07320b34376898b0536192423590c30b8d00ce005885b281a012431f83990a2218a4343916b25f24da411880e70c82187c37685230a520a241f684430066262c15281bf065213742ad4033812e052c680855b03c613745a240038066020c0058231059a039c1cc861f0a2245ec4c0896b06b218a497c916b141e27043438a1914561af415a888b28c21594358880d00a206cc3c48a0326e2099400183110a460a1499d40338106002c118885b01ce19041cc861f29024da416383bb028203bc0c881b326e23c4c13291c722aa18a404b83df1fce19fc680803300521c34083419181de020c4c08a21143228ac1a58b56828f11cc212853b08c1040633f810100ea49241f693fa8203011c1fc810109ba148c52640ef81de002c118885b0c3e1bb495c80ac81df002c1dd8141010608c442d80e70c82187c37680ad22ce54841f940838d5a002ea83800b01de0e6430f907d141d002e07780e70c820e6430f81470a2249dc46287311302020c50c826f1456234418385650b6651dc1a5893f045a3afc0058a2123863c34622940f2582105c0df825e801751dc374800b0d7207320a3d50713c503be0a389df028e25f4077837f0fa200da0a3c14701df0e64077414781ce188c1cc861f006e051c2b286090b661a8c3fa882f0fca1f743c685772896232a0a3c0e72a1227644bb834728ee1a941a589b71126)))) (q (q (q (ReplayFast.packedGroup 6 0x2424182871300da02a452f80ad00fb0e1439b800480e701b411894b701521cdc90d825d03560de41b98b8f1b22095c379807300fa43b409890d906c2206c04d81c305ce19840a08029079611a203ed21b046252dc0368b8f04ba06ac1b983791a6e02a439b807d00e61bcc10790d9045e3e1c0e182e70282018c2c4422f801e05ea107d2d5073501ce18f92d521da0e6a036c231296e02a412b921b266e083c036868f0d9a1c6c3658379099601cc1178b8f21d908be3e7881b029224242e282138426297c0028385015b02b4670421382f23b0c637818f1a7105e65f3800680e708c40368257041e4cdc34783790d9a132c38d87cf00e64f2c242407380da095c107871b0dc501b612b820f266e09743e7823124361c940398379024a216c06a817900fa01b410981c901ed01b60a4806d01ea427c10bcc9b27b1084e12e921b04ae08c4a5b93371b22083c039837902f205240a0885b0426070c331802900c60f2c10b932708bd085e1908356842705e442d80f680e3427ca5880711abd05e63e7823104ba486c12b8d91266e083c03983790e4a04940bd881b276d035606a910702f501ce1b882cf058246cc0398725003203dc0bc420fa9464372105c12d27fd081e17d8303057e4b52100c499145907ee21b85731df907c6007856283df186413241ad8676533a0d0c563023215820b5c3a9074e18fca0a833902d635b20c4c2870abd05ae147928c824b1ccc20941218a8a1534007411f83221f543ec87eb0cf10466293811f02321444516411f8a6e14d429182868233143401b85370a2214d4291828702321adc3608a468233148c29b8535050e144450085050a261204862907881ff450c39f90790c2619bc33a911281f31c241d140ed8136196c63e40e38c62021a00ac6f1002901a6385806881c30a740f840cd8daa1b5a065c0f90685019622e8064805712cc01540bd8d463d7a059c709072102be39987d281531bcc4c540a78c060e3a051c22f01c500662a7801880ff046ca18407d825a31ea032c0bb04f9015e01f805680b70504014405985b6336202accdf05b63a9a026c2f502d61562025ce8b1daa1b6476f4041996a2f12004cd491b1a062c76e400580123af40028d3b009632ac24f8eb90692002475e80051a76012c24f8eb919560154020804b80123af40028d3b00223354066811116f61ec4076840b080e103c20082830eae3aec75b8ec71d7215e43b1844b01fe0c1c0d68e3306163acc73f80bd06a226e2020c0091d7a001469d801119aa033401e8cab093e3ae402092b1062101060028d3b00223354066811101da1d843bf80091d7a127c75c8cab09262dec02c84d9008237540258e7f2966082c1008e531c66114c02d8c8d04f2192a025c1fb0262012c763820d1ca6031420885410a6e3adc0328eba809704c40028d3b06a2105c75d8459042e31c45fa818908760a22020c19700123af40028d3b093e3ae46558459137100260208dd50012001469d801119aa00f44dc817d1b063acc4b08007009a312c0208dd5000a34ec0258ebb030a3b144dc83ff058901360ff820b040a38cc73f81a11c2901060028d3b0aa614f42a48ebb1d8a3b040c58d8302960102025cdd5000a34ec4dc8185089e3b12008c04b009a012c0088ebb000a34ec0c585411d890046008804a809b05246c1404b800a34ec6ea804d009600140aa8ec102a22fd44dc844f08763aea032c4371d8101360be8d8280970014222402b882a07bca804009816600ac75d4005800a37540048ec5292606047598d8312c201f2015c0b1015602947298bf5048231c2002c00500563aec008c16102ba0132002ccd500223af40158ebb08160014249804b2526360a025c011001200ac0a7855880570014008812500121534760802b1b0642ac0a58bf5087a3adc20c9200805700242a680050272036c76081e31d8900160048ec50602360c91680e1000a153476084fd03c500161808d8300123b14a488eb3060248b400e91690012004475e8ebb081615649628cd5023600b46c19181065a24640258e33000e00fc05a81650e8a00145fa40118a923b040048ec500560c046c184e3245a038427e80108057154c75d8549024a124c26d84b51d720ffc015805d000e02d402680bf042e2ac41118e331d8e190c2c784710f5e0fa2015ceb31cfe12d475c84db0a923b042a98ebb024a2dec03f8cd5023201340158216809b3b04020c43b17e900ae0fd806f16f601fc66a802d086e10ec75b8bf5005602d40548e53135a31c2015c3ff00821cec3d983bd25c50026004853d0055012e73f820b040e047c7298e1504263ada015c0090056012c5fa80af0099015605483108097012c75b800902ca3b0421b804d8a823aea025c009068e39fc032802b02ba360c66a80cf1d7a012c72993190ec21dfc09285411d7602a49738c711d8e10746f1404b99aa012c02a80a7016a0a32015cebd001200ac5fa815d00ca360c66a80cf068e39fc090804d1d720104200874b0416081c729824b1c2901360328d83019e002405f83471cfe04840928459065e01343a581fb041e2a9c763402b868e39fc75e8121001204940158eb9097a0cbc97892c5019633542248ebb08723adc166811f0e9500ae0328d8300560d1c73f8ebd0146140ca2640a3868e39fc00481250416083c08f8e531d8e) (ReplayFast.packedGroup 6 0x4ac29393eb024a24e406580370c264304a0940cb8d4204ec4f440a982760e0428b856f10324a8c2ec80ca80e302a4021c12b0a4e4fac00e81250e62010c514893d140218943068071006e10a408f40718c1a4fac49e829d05de1234a09842d027a287c038822b07c214b209ec1ed2705010e3058381057e4fac367863b255207d449d8931022e3c7c35d8037104220641779413085a1e5c3ee8f430272010c1b48937044a070c250412b8a4e1b3c00e81250e624aa409589e10c722754896803705de10b4119831b270504ae00e852727d624b4399873101bf27844ee89df285625b206cc13b006d032e2eb8f2881531cc43998a24814f264c4a78a5528ee27b200dc60b003500768a5801c80eb0cfc1be83af1865007600e8075193501161c5814901510076022801d0a86155c79080a71092206a053c13d029a08e415640798c7a3e4a022c0a7003a149c022807927b24b248a584ca814f011403c801d1b7e35fc0bf8c5e808b149c065801d024a011489f80a70ab64b2487981d6814f029c31d837a808b007496480790e66032c00e812501b22fc404285b5013e4c4ca588ffd00de156c0fb80351376011406f80fd14e204ac6978517129104ae07e8e2b1a5e145c4a540df928638ac51e40d9a2961c3a065d2a101b2149c9f584cb0e66007429385b50f9e0df4950807900ea1cc406f835708d6113406589fb13fa28044ff89730c4217fa065c0cb1a5634bc24d8d2681bf4fac9508733006a288c2678731137625ec4fe816d0256445206cd2a100f200748a9915101be35fc9e98dbe80f301d48a5835880eb434c00ec1250e3e0e741cf8075003a01e40bb838b01b105de092835902ee441c0b9926303b630b46c081871acd076e0ed8c390302318a0edc17f031a37120bbc359013903660bb817524c6441c4b84079867e007403a839f0e361c7c09286ef03b6026c160838b0cc650fc848888301b205dc03c849124c60f2c98841db873a326a00ec075073e0e7438d871d0e3e1ccc37785570aaa067c0ed92630f82027c2f88021003a117c874839f071a00441a691c703c20fe20edc55700ea1c7c42d838d23a20ab206ac18b031a308a054c2c11fb901d61b78075073e206c0cf814b0aae1c7438f873301520acc10c93f480eb04f41b78141028a04e41cf839d0e361ccc39880750cc611fc5c0820301aa28a449e8a25137e285c0e2c6a30d7a147206ac9e926d61a8450a40758e361c7c0928075251e4ecc0bd9263042d01d639983572962085c2358733024a1cc426580d5220e4054048807522aa48043868029006e07140f98b66838b0d64514893d144a26fc4bf8625053a492c0ed81c5142d085e1ac821684770aa493141718bf617ac58a8262822319048e340eb8d3a0c92006c52303fa3eec1fb800d294a118426291d507cd02de17e8223061100ae015823a80930444075402b80562e24160847719ca0de43338c1701361bcc02482ff259a129c2549056809304bc0aa84df094e157a015c171058200ac0aa909280570b0411d86f3013611dc2af84a702e2425406b8049004e00ac05b8490805705c411d82c10de6026c23b855f094e4254024802703ce08c47b981ab025e164411e802b1f9908f609791230bf1012606b8049058211dc0f382311ee606ac379809b094e04bc67f8b451f9908ee23b81a082e30b04181817121a60b0417f8d3712c20c0c12d811926dd002e379823705820de47b9800b03620504031422f8292273c10d82fe83cf087c0f3421386a60d54023420f86ba0c6487240eb807a00b407541cb99b20b7c70b41aba05a494c14286190d31069e1d38fef075105e6618818f19dd04de76b818f18e5014e11682630bde014a039ce131c1a0b7c73c404f846202a41bc937f00e60c5c027406d9e9a3c1c21b8eec809f013c9b8861d261e46fc09b80a923a208c41bc82cf002202540148003058e43a49bf868f0d3608ec0bc872500da417c17b858728f21c32036c69b0d1e131c03683bf00fa01a44c04179809e04dc00880030e6e1f3c2ab92630479013e11880a906f20b3c027937f23a2004404a80290d3605e41ee81cb07ae0ca20bcc42b079d013e054937f04620de416380ad0022474416780950052000c03986f30792091454f804f0e3a1cda056c1311e29013e008823101520de416380730de64744167809500520f241228a9f08964a9c343816526fe0f0c12c800321d202b4967804f0ab2161c1fa8212815b54842cb92348153052c008407380e6004202ac055000901ce0a5837680db0014056800680b7141c01b401180e605e4484823100221a3c1bc806d296e02a439b805a82f301b411894b701521cdc003800500221a3c1bc8073243609741d68bf30e6e001c00283ad0dc6053c753843d07ba3a3a056c3ad1d55016e0a486e2802301cc036825d046252dc0548257243606ac02d80ad060a1c4c2e2873702f20042056c66304ba070c9bf81ab00da08c4a5b80a9045d016e11894b704ae486c12e86f30b5202b4389859f060a069c04d937f0cc619841e5805a815b06ac0368231296e02a490d825d041e02b49bf81c30cc608be07a815502920504031873729a5083e03680a9046252dc90d807d14bd06ae11894b72436097412b807312120c1438985c500da02a40d5873702f200120d5c25d2436095c11894b700e6)) (q (ReplayFast.packedGroup 6 0x5414687210e461b3c043811f066a0d1403589ba823f1b3437786cb0d9e005414687230c261a843908087024a270c4e2829d023d049637786cd0d96005414687210e461a3c3678087024a28f405993391aae01144c341258d9a1a3c3c781bd292e0e1451789890a0e2e042608a36810f186423e808702490a3600a8d4a837b1a3c1c690dd0e3600120b4ca3f128a288c5c081bd147100360b4800c8513005483b42838c820364815427f9aa22a8c6a6427d82ba15242a9855504e109e6163837484e30e545fe425f8bde180c12f4017831e005a132c423026a011a100c26723a6070c8df8303114613fa001c003040101f6001807c83f3000c0fc42638006200212ec0031475095e0018498848b000c1df4241800610120b6c00302d908f60018a5a8473000c4b4423380064daa115c003231d089e00188f2844b000c4e442178006251a101c003148d07de0018a5483eb000c49e41ed800627420f5c0031481079e00189f483c3000c52141db800625720e7c00314a1071e0018a66838b000c4ab41c1800627ba0dfc003145106e600189be8363000c50b41af800628920d6c003143d06560018a008327000c4bf419180062782093c003024d036600180d881470b24051417f802a40aa044c089130205fc36680150a4a1ca20bfc00312fe25f44b1896d06d625ca044c97d0a02258a039c073011105a60b48fbb07ee148c0f5412b800604aa035c0030d4209a419f86410c160a7406c8007238e006c7eb93b506ba3b7c3fd89b70f9a15dc0d9806b07450406080825c82ef05046ab410d821a267203acc331c7e01d41d98e4a82bf14bc131413d8c5a011c2df81ac81d30b64a4b814509e603a2095c64101b1047e35c811e814f1ba4053412588ee40ec92c904e823f16bc0df410183ce0c2207fc519006d03968a692c502e5038611192d481bf146407f40db88e21ee43e384d4801f14dc00740d9802a1cda05bc3930009010e09d836c801f14c4007401da55a157200dc5a90b660d744db401580860074399873101b600544d7801b011f03bc496401b93c2277431c83450d7a182c31281c5053a037c9a089d8802b036c0218733024a1cc405b89bb137e182c35083810df220647a180e1006e148400d915712c6036400a89b280371a843e1892b01c200dc290813903823fcc01a808f0036258a070c60b02790056366848d00290366399804301b602dc4dd8731137e1a843e1892b0c7a0e0430586f9103215bc01b8521024a3cc4346872d0a42023a05bc0db0086007439981250e621bbc0708a2501b20df41bf897f013603341778037027603943518a170c3a43941ae81cf259602dc9f284670d1e351c08f80351402195c07e81010e3e33aa08fc525095d0396070897f0136289435e86eb014e280429280e521ca0d7496593e5095d039646688c905721af41a286eb2a22285c99a856507a503660708a25068a039406c815f12fe00dc09d90f50f361f6c0c98a1f02da50ba06cc63d0dde0e4c9f980cd142e0bbc06c90de81c30ae435e83450d420e041b582bb11aa1e2c3d4880f1512023418a83b5076e4cd410680b1081e06bc0be90591171036e021801d0e6604943988a23137a277c51480e10572182c095893b023e149436680db006e04f628384e681b73fec06d848702720b740f990b8825709c450e86350d962e2a08fc9ff023e010c4de801d13be1cc40708a29027a41ac177847f0d364fc42e981c303e5047e3998a23006a1cc4514860b003a277c02180e1024a149c50e8567137a27fc364811f025604f608b803682571234835941307f211fc34d91cf08e632441f3897d029a052417f411f8d92045c01b8ffd20d609fc177852d08fe1a6c2f9828f1922174c0d8897d0d4e071c50a40e5944a26fc4f094ab127903864ef838114510336161938303860bf410a8308814f0ae424085e3032212049fe4071a826156c40d832a80870074398807113c2007429393eb00e224b4398873300862774312829d13be18e406f85fd0d3a122405380368197500c4ec40a78a0e4f8c7cf85b313b101c6399873100e2289430987330a4e4fac03889390e6601c45118043014e22d2038c0430a4e1ccc3988071019603343059131027a25f2066c7310a4e010c3998071019625fca3b8a2881971cc43998527008601c431282270dd61bbc34e8037019628a40fe8a1f0ace16bc306842906b61652065c3810c160394070877b0f521fe419f8195281251d40e9819708d603341ab4071a7d601c42fe869d08fe24f449d80cb006d01c69f5892300e21aa430582b706fe42e4053c1390276070401b4071a7d624f2021c52727d6007439981250e6204ac375804300e2047c491837f056e05dc4c6815f12be1aec05386a50276145c24085e528160d9a0bbc0351276006e8e288191e860d9411485e106fe1aa430582b7217220943a0881f0f0a0d2c82483b5076e0b8c1028197256a0d5c3ae846b0ede006c2d981b8823f01c408f897d12fe04f635087c2823f00d440492a5032e1e743cf87eb06ae1f7439f882508d64714a3a898d02be175c0c880a680e3288c038811f134e057c52182b70d4a294435d87f2823f184c898897a80e32574493884b108e250c1c086a90696177c35d87a9101e0d3c1da83b729aa3c74058820d081e0a8a021c0710e66010c51185fd08fe) (ReplayFast.packedGroup 6 0x289c02b81af13ba005403b8f6113fa43dc0548a2280ef019c0c68a2680cf015c01581ae80af06bc511806700ae27f403b836b13b901de01b8057035e50fc00f897b0ba2289a02bc05700cf4fe401b4057806e26ec0338057144d019e4fe81af0002288c7d7882b0e7a3c7a032c0d90009015e36780b280a7372c6348eb0807b2fec9ec82db180d00e66088cb0805f00341be805300ae37741d78e8b005e05640a8803d007252d41258066807305440ac8b8d027e019465e83f1254e13e43c9402f80ae37741d78e8b00a60df4017817b007213d409f83f100cb03ac84c4039807202141be8057005e00f4029800d171a351ca7d833107e20934032403980ae37741d78e8b00a6026c5c68cbd020a219a017c0571bba2fe405583af1d16014c04d82d3001a03cc1798e1700ee0fec03f814300f607449898e37007200bc0898d4880ff014c079800d00fe4c4c88c94f880ff014c02b8ddd075e3a2c5fc82f31c2e03cc05582d300f731dc03d80930ea21db48b68e3710de32f203bc12d043e37745c68c2518ee061c15e8edc80af0df4006805302922f740a58bf9029e3b64194843b087a3b4420c8ecc80a7049c01ec00106fa434c01e8e8b26b208e201ec33f06fa4d6425f400d807a01dc1be8c551bba04c40068b8f06410036000807706fa31546ee803d17f2001c0438edd051a008476a8ed1205215642058cd9029e143408d8d8d048a015c03f800d1c6e0b4c0e580530421021e08c85411db210ec768403d813e026c169837d18aa377403b8007000202fc0108ed502622e340ae8cd902ca052c08d8ed91b1a50c406787610f4a021c76e81050a823524768803d016a10dc9588ecd041a0c6476f409f8002064c03b837d18aa3774000837f02ba072c0a580ad04f20642043c4e30a1101fe3ca915900fd01de0698e8a80df00048ad406d997a4acc085402583b609fa010c19f004215542a485530266009410e821f09b6106c13e8fe7040e092c5fe40258aaa00840028025024e01b40cf802102fe14f42aa85490aa604cc76e807706522ac41118f6b27061fb4037826707f901de76e807709b6108c5c482010fda0ff2037c133033e083c8dd85550aa6136c109808680db0094010817f0aaa154c1d48ca9045a01bc04f91ef237601b204fc021004a1554093800480db0084012817f075201bc2aa855319520e9c18f819f0a7a1524099819701360d4c109820109b6106c04f829124e618040f083fd00d9027e0cf853d05a901be0cf853d043e06ac16a4025804214f4379804f0462031410e821f09b649248e7827d292a081c42d91c7038609341654021826600841c98fe6804304cc0b8839302fe15542a98549071a058c010822d07523b4476c843b17f100862aa817f01c208541ac838d02c6028c2a981eb00de01dc0f1866702a6187401094d907523b7c68183d0804315542a9853d0a92027c1d482030042009414b82731f6e2ff2101c5550aa615241ed8bfc813f0a4c04f80211da23b641ed84371d9907ae037807703d5078e07081e300ee01bc10a839306b21b4c2d081eb8bd617ec0b1815282e30e4c1b040e18aaa154c21182f504464b4c070820904ca0bb40b8917d05ae173c369861d04c2180c1f1417f83d60a340bf827d0dde14f42aa8203043e086c98787250cfe1a3c34683030865080e2aa83290e12473a0f5c1e300ee05fc09984de83c70ca41c99248810f0a3404387ed072d07864b783ef03c630fa0edc72f087a10dc5ec41d9800200120e5c1cb000904de09b8d42831b00543844063932206244c74001831a000401b400b84621bcc11b800b0386018a000c0010057141c06f400180020df4015933721b21fc409c81db09f6063401b86f313d211fc2408237140500ae000838506fa0764015898101b2186442d82310de60334165402b831a00040ec803703b64dfc28384fb0272011401586130dee207c40c87db1fa640042898253099e28ac88a89c083b70e144c041d9803e00020e7c4752601071e1589010831b00041be825080030e04309800100b606344ef89e304ea00da065d211006d000606586190de214349fc8001063a1eb403840cb870227740e3818d047e0e044f1889701963e320e3c38113bd03ae378891301d506361c080ef81de06f20bccc73031a362206acc0f01aa05e20dec28d01f3005407c418f88ee32a20c4c477001905a682a909d0179047e2ef882b070619dc7fa8f2681670364a4540718a3e11dc3188bdb00e233fc04f406b802a02ca00fc2890d6a1b3436586cf00d600541468723073e047c1cd84cf006a51040b48a231376007c0ed81c7039e03f40ec83450f222a1200fc39b21e6007c0c44169851a1b3c36680150e46047c1cd90f3073e1b2c0158169050e02ba0b4c359047202749ec8961296205a484f401f803e03020b4c06f08c5049600a84771a36156208fc28d073e217c40d86cf0d9a45a43918015008a0d6408f8c9b1d56063c633411f86b2326c6994087808a440a015c38b005501ae035839f0d1e4512035c6ef0d1e1ad436686cb0d9e005414687230e42021c0358217128225144a180b30b5e06a46ab8045124901ae37786cd0d96005414687210e461b3c043806b0406271c5118169195e25f2035c6ef0d9a1b2c00a828d0e421c8c367808700d608940f5878f03c101ae37786cd0d96))) (q (q (ReplayFast.packedGroup 6 0x1bda004c1d7039a00242aa8047008a3b4c6c58ecf0816013c5fb815d19ae4c643ae87b5025611c411d80b51cb1013e02281d71722011c21d8ece808b075c02380090aaa04ac022818b1b0e013c6c2849d022a05fc2058d79016a036a022c1d7051a504c02380090aaa2e446758d411a7e01142058a0f0a364a4c64a815d08762f52027cafb03ae073405c800902560126089829301c5011e2ab8008808b138c5c840398d9e072a014c44704c9005e00b8c1f030e33f2013c29b02120ec469a401185b63a1a007cbcf20120f12005c01f004e4dfc0a082c1170208c41c68f7310b6002c1d58045019a00a40078223010a04ac0e4801102aa079496a8882802305ec07a804f0e1a520ca3c81f0801f009c9bf885b071a002c066804504623dcc16088e117020b4c379836302a2220c42b821b239e4b5412c824b042e2fac095820d000a033c3d1875b01e200e422884088017009c9bf8141287e08c41c68f7305a6216c37990d900160c4c489914d0046003c04b81510296498c023888310ae0fec125831b04b20044095806500722cdc00381ff05420ec40248d0a80231bcc10b400f8de6009ca1f937f0282002c011838d1226453418990d910b608c4008800f0226085a007c12b009e003c2c481e4809f05ec190827103e100461c6802706264dfc0a0800b21b250fc1188f7310b61bcc0a7814901da0f1c1e6804f02562ff41c6819f020a1504008404f84621bcc08980e902be2ff2013c231071a01f40e38113004e01e402780aa80f31bcc071861b284d013e0798078804f01f4013808d071a013c4be8093037e07cc04890d901be2534309862b015a122c52781fd274d024603e8027009e06fc049838d0151013e048808d0d6e05b403e838d04621bcc02780f30266088c86c8c9b01821464388882d0372064c80f87db26fa1b740e985a9052a068c14940c180fa009c01b404f80fa060c048808d0d6e05b403e802702260b1c6ab8139006e10a428c804f252e20b441588330a0a064c3ed8fb30e820d2c36f92330182133c0ca80e925e9024604686b702da01f4013838d0196206478b8091030603fc027409182da032c40f87db10421edc11190d90122326c36e85a9052611ac2208036811b02340d240c1832e447c830408d80fa0e340f994691456283c9088507103e206441287851fa61d0405482c71aae04e480089e90cf60232054cc9b06b2000473c801900090236118838d038e044c37982c721b2038c0008005011a3c4c05981b306960b82046c38d18d6061c6e783b90536418203ec38d003e02a403e80c1037e0f5441687db0d6e02a4a6a808d037e0b1c0bb885b0b5216bc1f981ac811b06fc06080a90d4a326c4498c9b018202a40469469006d02362dc85b30d6e1a9428c904b105a1e1480f87db0dbe06e415a9141061e023420f84d501f61f2c3d8877117920b92060c01f034902a60c9838d014704ac0ec404f858e525c885804f0127016c0df404f858e0e3486c94972216013c06f912f1299013e8978240806700cc09880c700420d440748093067e11cc190805d1562086c0548353031a028c027843f075218fca6c844d088e1314060825f000a0bac13780ff03b204f2060c19706fa0edc3d487a70e7a3c5c210824504c5028e051831c815300cc098832101260d6410d80c101521a3c7df81ba818324a4144868f117602161c98100806703a409080930aba0324019808506b2228c0604085812611e4239821304160302019c0e90242024c2ae813529a60c8410d847900d6062418f825b090a03042268085272a00ca0c4c35901820e9c1b78856828b016c122413d847a3c2a049c12b01d1004e08980130279009e0a281130fe2024c108402387260afc013802303aa070c9c183030646124417440658c82019202bc18900ad073e0e78056824b049402b41c7838e015a038c07100ad063e0c780568527125402b413d827a015a0afc15f00ad08ee11d805684a71904129400f8c82003a0f8c64103e107be0f7805680fb190403e40e381c6015a148c4c900ad048632081208027004c02b41a38346015a050c0a100ad02be0578056806300c402b428b88c6015a143d05700ad09fe2328056818b031402b41838306015a13ecca900ad09e68dc805684ef17e402b42758c9e015a139cc6100ad099e644805684cb305c02b42618f0e015a128c2ab00ad0936604805684872e2402b423fa746015a11cca7d00ad08de2c18056845f413c02b4225955e015a111c7e700ad08768908056842f0b2c02b4215a40e015a108c69100ad083e1458056841b19049b342098cca015a103c24300ad080e9ae805684034c8402b41eba62a015a0f1c45b00ad078681d805683b73e0402b41cb9fb2015a0dec7d700ad06be2e0805682ff196402b41718ca6015a0b1c65100ad054e3268056826718cc02b412d8c62015a08dc62f00ad044e30c80568217185402b41058c820aca079c2a900ad03ae32e805681d311dc02b40e1855e015a06cc65f00ad034e333805680e301c4a09808504ed013e1c6804e819f00041c340c58c62170a05fc015140502ce00a8980815b0004771400b8712002a055c01f037902a60a6822e813f00540d24093871a03a203cc39f00f1021e36086c480ff00548ff407b80024a8a03bc0151fa9019e00a908680af019c513801f00ce) (ReplayFast.packedGroup 6 0x824017406f801601b60c88047032600a41bf82b700da1adc3528327036e0d2c9098673096e1e043d3880d05c60ed45eb80d10162081420794f30fa2089a036c37f00521f440fb4047806e000c0238029001613a40c8404780da00dc028800b0002000c0378047103101b6015803680cf138411581948007007400583930006244c00e80070016000c1c98313040e007400380670016000c15f820f04ba184402d809f0726024c01b81910d6e01b441788e517c616a414981f480db1adc9d280368007016c0014067803a016c003800b072600dc0148191000610a428c813b12260c4c899820709de09f43d081f480cb29bc027c01d00b5005600a804e80670054019405f802a019202ec0150289014600a8a2a809700540864003802a000a023c0150ad5011600a8278807f005413d4039802a0e9201ac015074d00be00a83a8805300540d24025802a280a011c0151441008601083e5139900860a6816701a900560038028801b00e401a8007025a15442a3853b002a00bc011801d001a274c012800b022608b40798095004209340978129007e0a3c023815701020112023c17514d6030c04e82550766051441e4045806a001c01c8cff005e14ec2a38551025a274c01280f30226008409482930b52093404a80150046002c1d3801d0b0e003426781571a8e0a640b586b5008a091463c40458c26016c02282f9103227fc0da8a2a807f069c6b64039806a0054011800b07510096012812901c900d601180070052002c0c783a8805f161c2a985550a7a0ca400380c48047161c00380e90046155429e80c50651008e0038cff005e00d429d806d0046063c84f4035805e0fc40178cff000e03a4096800d0a8e274c00b81d7213e001c012815701e601d2017c00701d233fc2c38129255a338c96284df084600bc11780a10472151c11d872a805f001c08c853b11f20782011c1d70a7615fa006c023026a003426f841b000e4b342c38f87013608dc96a801d0976133c00a945d012607e402d825d013e065405e916f00c9008e09a800d09be106c00392cd0b0e3e1c04d823725aa14ec00e84bb0aa2005419f84cf050e517421380370046027c0d68be90329008e0118037019600bc40f80871e461f6c36f8a2a805f27e44ff89fb000205a2011c233008e06c200fc5ef0bee0362006c007026a4b342c38cff264e12ec26f80d30836304c1af801d001a2ff4125801f013608dc18382d30522044c00980d90bee008c0de802f03f2097471c81fb16e900be70f8e3b1506077a00fc24f01a5003609a84df000e4c9c29880c4800f002c00e8007007e007c0038001001a03fc548401b92ce07f44c7400d803e001c00086a9006e1f444b64007803a00dc00f8623104e20ac796800b000e06448fd8192800f06fc1c9801f07aa04ac41780050fba00e400683ad000e006c2374007803e0e4c0958005001a0cfc1d68007075e0f5441787dd00161c2c189846f0b5200d48e183a90106044402f804a801b007c01c83930256001444b83d5105e1f7400681b903620afc136829b08dd003600f8039072604ac002889707aa20bc3be800b01361c2c2d4801b006a0d7448991c300e20ea40e283d9001a3a2c0178b8d0132044402e80508073002c1838256803f00e400f803f8726028a00fc067003e002c03c82b90072182c000807b0d52471489885df06823f3c85d9361103e1e2c3d484eb0332066c0be85e104521e141da802d061a4524458829f007e1b1c2d881dd14c61d34236873a80f7007c183808880f3019c00580ee80cf002c4f189810072182c005826f0d520adc85c813b003a283a01cc00b0071013e00e82448073069401c801d006d00e60338079011e007c00e8195009e00e203cc18d04d20e8c146406780ce03e4964407781d209fa038c1c1121e079a035c55f25660682032c493006709148854025854e171c0c28024804304ac12684de803b0084835868d0d361a1428f850d091a4cc40a1813f085a431ca3480650de204ac00e83f10292053400281271fba383c0b74021a0d61a34144869b0d0a10b4863831d0a1a51a403293310a3e1bc409583a9074e07a400e833929ae00cc010401d8e2a0072032c42d0de21434863820900e100860108558806b16a41ae823c803f007c00a80ab101606e200fc029002a182c0ec8035003e02ac03d880b104a1d04032819700d5019600a81d900020edc1c98c9a806b00a403293f90069019600a93e90a420534129404f8a2e04ec24086bb0572029c07e8d1d0f161ef4251401f8506007c02789eb002a27fc01c81d9072607cc4be87c30bbe25343c5880b2212272a027c03913fe000408b403983ee18ec00a807700d6149c0c689ff22d24e6c0f64029803e149c014804f042a005414690c900720e8c1428124805300a400a828d0a6e153401c827d0745013e01480150236013c2a6823e809f00a40ce804f0a4e00540748558809f005410a85532246034a014c527042a00540278039073643cc014806501ae53e412d4065802a00e41cd8029042a43cc1468971025e0e8c142824309bd00a610a801500720e6c879828d0dde01944b883a3050a00a41044065842a005401c839b21e6087434790c9051a01942c392d505fe326c9ec896101d20a2a032c15b015d013e08d814700fd005e00b8694808f1a843e2404583e6)) (q (ReplayFast.packedGroup 5 0x3408184db01ee094400f80210176498c5e94021800e004c00684b5096208ba00fc007096a008c25885450a8e028200bc2d328bd004e00f802100260b4c7f3819d007e521408c8016803f001c01980130042087c01180bb035603cc024909f003e2e142a78119004d00860038023003300cc0214013800e008c00980190066034a00cc00701d2001c00c80bb0026008c00f80488027001c0098019001200cc017802102e2054c2f6833318060cdc14087c0805f001c01180428027001c00c8023002600bc0ad8159006609ca017c0230032004c01a811903ae001c005802f0526152c1124013800e002401181190042009c2a6854f02ce0594009829103dd009e01f81d6804325840e88332803300e400c81190042009a00cc039003200fca424039803200e401e85430a9e04dc01fc007001603cc0174039800e067400c85410a9a081c01080d5043200e201ec007004609dc03b80070032004c0118291023200f40a68716807b001c039815d03dd004e0038023003e09dc0cf819d0012044c0058225002600fc60d4019800e008c00c803d0a82150c069403d800e008c00c8035004203540a480550aae080201ac0070a9a153c0694019803200844e6802792e2055401e4019800e046400c8247290a315c0118df70766009c29f8b1906de099c038401990ea370a004c00b000e00cc011829305a60d6464d803500323a140048513003a01b4000850700ca0184415811f225e24b201cc14900e500d600580070066008c14980388013002400580348013006401982d319360d645f7800902a2055c01982d306b2008c022824b008101160038043825a07aa004c01900660b4c64d83590046010c00e8d7f1d0a3a2474380091d02060402e9107081a36fc2498cc30aaa4a4c7414043800e0a4413b80748033002c16980190066326c1ac8023000e034c0228e8a8067001c0744023804616a401986a90086141c9088f23103e0e840284043804600cc2d4800b003a01843608813035227aa019c023005200cc28a85a900860134005811c809b015c8854033804616a400e80290d8207dca6a916f00bd008e00380e905a6008c0bf82210066148c02681a10846137461284610b3a096a026c00702fe058c291822101d204b40ce819f065201340188693039e059c34c85ed040500ce2d4801d00f600cc4ff407b8b5200944ff93a7035100ce014803300af45bc5eb4023800e0074074812d0b52002c11f807b00ae01b401182d303e6032c40f87db00b6184c0568bd701be293a011c05100461ae40d4407b803a01b416981f30196207c3ed89ff17ae02fa03cc02f1db101d600f826080e3) (q (ReplayFast.packedGroup 4 0x2b401580628013001402380088017001c29180e9025a002c08581e30062076c0d78de3033e1d0c0d04003806e00140068029274e019c00a93a51056064c7d9800320f10036000802b022e0092005c00b09ba0032005c007033a003c002801112fa004c00580b3002e000478f88191e2e00741838fbd0033001403485190035005e00080e71e3d004e00e806e8017002c008c01d008d003e07481a080170014004c00b0111001600e806f009e001c01180190026008c00b8009000a001c0cf819d0226002c07980e1007e081c5c2804900f2001c5c281530a86007476b808b02f100162a7816702c200fc00280591d1500260098009001e00fc1698f7d0232005c00882d102b6014c60582db18bd004608c850d00221bcca7d88288023001c05d802304ea0122007c013002e0b4c0048f7d0232026401f82d102b6014c0078ca705b636fa007c1870022335a004c01f001200fc6c494631bb1002600e80070026005c004801f0042002c019806b02e2054c0138123021e0374011808b296a2aac5d58b19159a092401d80a504d600b4007402780260374011810725e2124c00e8a9901162d8c5558bb516322efc05286d9118221b2010c0070ab603ac2ae401f800e004c00480f3017600cc931909f0ab653ac0b94009800e004c00482d30252) (ReplayFast.packedGroup 1 0xe800300de000400380b7000a000c037800700120c1c309805b12fa07cc00680610016012a006cfc3003208d2003c007000a184c02381f30166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29383 : (runProg 6 (evenMask 217) (s29383,get4 s29383 0) p29383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h38 h42 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u102 := (R u38 Z1924 38)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29383 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z5759 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R Z6873 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z7497,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4358 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,Z5974,Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z7023,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R Z7699 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z529,(R Z4683 u124 124),Z529,Z529⟩,⟨Z1338,Z6274,Z1338,Z1338⟩,⟨Z2346,Z7196,Z2346,Z2346⟩,⟨Z3205,Z7844,Z3205,Z3205⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5381 u42 42) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 Z1504 32),(R Z6578 u31 31),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2602,Z7350,Z2602,Z2602⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z5782 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6912,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2807 53),(R Z7566 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R (R Z4553 u42 42) u106 106),Z334,Z334⟩,⟨(R u32 Z1202 32),(R Z6066 u31 31),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2207,Z7070,Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7726 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4732,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1375,Z6354,Z1375,Z1375⟩,⟨(R u112 Z2430 112),(R Z7237 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3255⟩,⟨⟨Z811,(R Z5409 u124 124),Z811,Z811⟩,⟨Z1597,Z6638,Z1597,Z1597⟩,⟨Z2661,Z7400,Z2661,Z2661⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4220,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1105 86),Z5809,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u38 Z1948 38),Z6940,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2859,Z7635,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4577 u42 42) u106 106) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z6130,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R Z7117 u64 64),Z2235,Z2235⟩,⟨(R u57 Z3011 57),(R Z7765 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z633 78),Z5280,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1395 32),Z6450,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2489 112),(R Z7260 u31 31),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3339⟩,⟨⟨(R u86 Z891 86),(R (R Z5472 u42 42) u106 106),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u1 Z1666 1),(R Z6698 u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2704,Z7438,Z2704,Z2704⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4275 u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1125 86),Z5859,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2025 103),Z6988,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2907,Z7665,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),(R Z4610 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z6206,Z1310,Z1310⟩,⟨Z2295,(R Z7172 u64 64),Z2295,Z2295⟩,⟨(R Z3077 u64 64),Z7797,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z5312,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6518,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2505 112),(R Z7291 u64 64),(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3420⟩,⟨⟨Z942,(R (R Z5549 u42 42) u106 106),Z942,Z942⟩,⟨Z1765,Z6787,Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z7464,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z5764 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6886,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z7511 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4381 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,Z5998,Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z7031,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R Z7703 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z543,(R Z4698 u124 124),Z543,Z543⟩,⟨Z1343,Z6306,Z1343,Z1343⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z7200,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3209,(R Z7851 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z716 15),Z5386,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u86 Z1531 86),(R Z6592 u31 31),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2610,(R Z7366 u31 31),Z2610,Z2610⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z6916 u64 64),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2819 53),Z7578,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4558 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1212 86),Z6086,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2217,Z7076,Z2217,Z2217⟩,⟨(R u57 Z2953 57),Z7730,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z5207,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1379,Z6374,Z1379,Z1379⟩,⟨(R u103 Z2438 103),Z7242,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3260⟩,⟨⟨(R u65 Z843 65),(R Z5415 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6658,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2666,(R Z7414 u31 31),Z2666,Z2666⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4238,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1113 86),(R Z5815 u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2008 103),Z6944,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2883 u64 64),(R Z7642 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4581 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1276 121),Z6150,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z7125,Z2239,Z2239⟩,⟨(R u57 Z3015 57),(R Z7769 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z679 78),Z5287,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1404,Z6474,Z1404,Z1404⟩,⟨(R u112 Z2493 112),(R (R Z7264 u31 31) u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3353⟩,⟨⟨(R u86 Z901 86),Z5479,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u65 Z1698 65),Z6716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2715,(R Z7443 u64 64),Z2715,Z2715⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4296,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,Z5865,Z1129,Z1129⟩,⟨(R u103 Z2029 103),(R Z6992 u31 31),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2911,(R Z7677 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z440,Z4620,Z440,Z440⟩,⟨Z1317,Z6222,Z1317,Z1317⟩,⟨Z2318,Z7178,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7812,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),Z5325,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1471 u31 31),(R Z6530 u64 64),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7298 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩,⟨⟨Z954,Z5557,Z954,Z954⟩,⟨(R Z1790 u39 39),Z6818,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2736 53),Z7475,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R Z5774 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z6900 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R Z7522 u31 31),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨Z228,Z4398,Z228,Z228⟩,⟨Z1175,Z6018,Z1175,Z1175⟩,⟨(R Z2131 u106 106),(R Z7036 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),Z7713,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4708,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1364 u31 31),Z6318,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7221,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z5393,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u78 Z1536 78),Z6606,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2634,Z7385,Z2634,Z2634⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5793 u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1914 117),Z6928,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7587 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4566 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u86 Z1224 86),(R Z6100 u64 64),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2222,(R Z7081 u64 64),Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R Z7738 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5268 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1387,Z6406,Z1387,Z1387⟩,⟨(R u112 Z2481 112),Z7246,(R u112 Z2481 112),(R u112 Z2481 112)⟩,(R u112 Z3293 112)⟩,⟨⟨Z859,Z5429,Z859,Z859⟩,⟨(R u32 Z1620 32),(R Z6670 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2672,(R Z7425 u31 31),Z2672,Z2672⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4246,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1117 86),Z5833,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z2013 103),Z6971,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2898,Z7650,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4585 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1282,Z6162,Z1282,Z1282⟩,⟨Z2250,Z7132,Z2250,Z2250⟩,⟨(R u121 Z3039 121),(R (R Z7786 u31 31) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z683 78),Z5298,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1418,(R Z6490 u64 64),Z1418,Z1418⟩,⟨(R u112 Z2497 112),Z7279,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3375⟩,⟨⟨Z914,(R Z5506 u124 124),Z914,Z914⟩,⟨Z1712,Z6736,Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z7450,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4308,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1151 u31 31),(R Z5869 u124 124),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z7000 u64 64),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u57 Z2918 57),(R Z7686 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4640 u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1327,Z6238,Z1327,Z1327⟩,⟨Z2322,Z7185,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7827,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),Z5339,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1485,Z6554,Z1485,Z1485⟩,⟨Z2560,Z7304,Z2560,Z2560⟩,Z3495⟩,⟨⟨Z964,Z5582,Z964,Z964⟩,⟨(R u103 Z1802 103),Z6837,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2740 117),Z7480,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R Z5778 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6905,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7551 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z281,(R Z4412 u124 124),Z281,Z281⟩,⟨Z1181,Z6038,Z1181,Z1181⟩,⟨Z2193,Z7048,Z2193,Z2193⟩,⟨(R u121 Z2943 121),Z7720,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4722 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1370,Z6336,Z1370,Z1370⟩,⟨(R u15 Z2417 15),Z7230,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3243⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5404,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6622,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2646,(R Z7394 u64 64),Z2646,Z2646⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4198,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5804 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1937 38),Z6935,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2845 117),(R Z7611 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4573 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),Z6114,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,Z7107,Z2228,Z2228⟩,⟨(R u57 Z3001 57),(R Z7753 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,(R (R Z5273 u42 42) u106 106),Z599,Z599⟩,⟨Z1391,Z6422,Z1391,Z1391⟩,⟨(R u112 Z2485 112),Z7255,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3317⟩,⟨⟨(R Z887 u22 22),(R (R Z5468 u42 42) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6682,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2683,Z7432,Z2683,Z2683⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4256,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1121 86),(R Z5854 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2021 103),Z6979,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2903,(R Z7657 u31 31),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z421 65),Z4592,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,Z6186,Z1299,Z1299⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z7144 u31 31) u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3072,(R (R Z7793 u31 31) u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z687 78),Z5303,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6498 u31 31),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2501 112),(R Z7286 u64 64),(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3413⟩,⟨⟨Z935,(R (R Z5545 u42 42) u106 106),Z935,Z935⟩,⟨(R (R Z1760 u102 102) u106 106),Z6758,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2725 53),(R Z7457 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4330 u42 42) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,Z5958,Z1156,Z1156⟩,⟨(R u112 (R u103 Z2065 103) 112),Z7012,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u57 Z2927 57),Z7693,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,Z4674,Z493,Z493⟩,⟨Z1334,(R Z6258 u31 31),Z1334,Z1334⟩,⟨Z2336,Z7191,Z2336,Z2336⟩,⟨(R Z3180 u64 64),(R Z7839 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5377 u42 42) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1498,(R Z6566 u64 64),Z1498,Z1498⟩,⟨Z2598,(R Z7334 u31 31),Z2598,Z2598⟩,Z3536⟩,⟨⟨Z969,(R (R Z5755 u42 42) u106 106),Z969,Z969⟩,⟨Z1815,(R (R Z6855 u31 31) u64 64),Z1815,Z1815⟩,⟨(R u117 Z2744 117),Z7486,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z5760 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6878,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2750 117),(R Z7500 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4362,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,Z5978,Z1162,Z1162⟩,⟨(R u57 Z2100 57),Z7028,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),(R Z7700 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z535,(R Z4684 u124 124),Z535,Z535⟩,⟨Z1339,Z6278,Z1339,Z1339⟩,⟨Z2347,Z7197,Z2347,Z2347⟩,⟨Z3206,(R Z7845 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u15 Z710 15),Z5382,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1507,(R Z6582 u31 31),Z1507,Z1507⟩,⟨Z2607,(R Z7361 u64 64),Z2607,Z2607⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5783 u42 42) u106 106) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z6913,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),Z7567,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4554 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1205 u22 22),Z6070,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2212,Z7071,Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z7727,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5198 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1376,Z6358,Z1376,Z1376⟩,⟨(R u112 (R u103 Z2432 103) 112),Z7238,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3256⟩,⟨⟨(R u1 Z814 1),Z5411,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6642,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2662,Z7401,Z2662,Z2662⟩,Z3601⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4224,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1107 86),Z5812,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2004 103),Z6941,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2878,Z7637,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z6138,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,(R Z7119 u31 31),Z2236,Z2236⟩,⟨(R u57 Z3012 57),Z7766,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z634 78),Z5281,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1398,Z6454,Z1398,Z1398⟩,⟨(R u112 Z2490 112),(R Z7261 u31 31),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3341⟩,⟨⟨(R u86 Z895 86),Z5476,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u65 Z1689 65),Z6702,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2705,Z7440,Z2705,Z2705⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4280,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1126 86),(R Z5860 u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u103 Z2026 103),Z6989,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2908,(R Z7666 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R Z4612 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,Z6210,Z1311,Z1311⟩,⟨Z2299,Z7173,Z2299,Z2299⟩,⟨(R Z3078 u64 64),(R Z7802 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5317 u42 42) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1447,Z6520,Z1447,Z1447⟩,⟨(R u112 Z2506 112),(R Z7292 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3422⟩,⟨⟨Z944,(R (R Z5550 u42 42) u106 106),Z944,Z944⟩,⟨(R Z1787 u39 39),Z6789,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2731 53),Z7465,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z6892 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R Z7513 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4382 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1166,Z6002,Z1166,Z1166⟩,⟨(R u121 Z2125 121),(R Z7033 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R (R Z7704 u31 31) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4700 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1349,Z6310,Z1349,Z1349⟩,⟨(R u112 Z2377 112),(R Z7201 u64 64),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3211,(R Z7852 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z718 15),(R Z5387 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u78 Z1532 78),(R Z6594 u31 31),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2611,(R Z7367 u31 31),Z2611,Z2611⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5787 u42 42) u106 106) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6917,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2821 53),(R Z7579 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4559 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1215,Z6088,Z1215,Z1215⟩,⟨Z2219,Z7077,Z2219,Z2219⟩,⟨(R u57 Z2955 57),(R Z7731 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5212 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1381,Z6386,Z1381,Z1381⟩,⟨Z2439,Z7243,Z2439,Z2439⟩,Z3261⟩,⟨⟨(R u65 Z845 65),(R Z5416 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6660,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2667,Z7420,Z2667,Z2667⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4239,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1114 86),Z5816,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2009 103),(R Z6945 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2892,(R Z7643 u31 31),Z2892,Z2892⟩⟩,⟨⟨Z387,(R (R Z4582 u42 42) u106 106),Z387,Z387⟩,⟨(R u121 Z1277 121),Z6154,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z7126,Z2240,Z2240⟩,⟨(R u121 Z3036 121),(R Z7771 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z680 78),Z5288,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1407 32),Z6478,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2494 112),Z7266,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3355⟩,⟨⟨(R u86 Z903 86),(R Z5485 u124 124),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u65 Z1700 65),(R Z6722 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u124 124),(R Z7444 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4300,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1130,(R Z5866 u124 124),Z1130,Z1130⟩,⟨Z2030,Z6997,Z2030,Z2030⟩,⟨(R u57 Z2914 57),(R Z7681 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4628,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,Z6226,Z1319,Z1319⟩,⟨Z2319,(R Z7179 u31 31),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7814 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z5326,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1472,(R Z6534 u31 31),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7299,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨Z956,(R Z5563 u124 124),Z956,Z956⟩,⟨Z1793,Z6823,Z1793,Z1793⟩,⟨(R u117 Z2737 117),Z7476,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z5775 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6901,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z7527,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4406,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1177,Z6022,Z1177,Z1177⟩,⟨Z2189,Z7038,Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z7715,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4714,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1366 u31 31),Z6326,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2401,(R Z7226 u64 64),Z2401,Z2401⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z5395,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6610,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2635,(R Z7387 u64 64),Z2635,Z2635⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5794,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1917 117),Z6929,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2836 117),(R Z7596 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4567 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1233 u96 96),Z6102,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2223,Z7083,Z2223,Z2223⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7740 u31 31) u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5269 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1388,Z6410,Z1388,Z1388⟩,⟨(R u112 Z2482 112),(R Z7247 u64 64),(R u112 Z2482 112),(R u112 Z2482 112)⟩,(R u112 Z3298 112)⟩,⟨⟨Z864,(R (R Z5464 u42 42) u106 106),Z864,Z864⟩,⟨(R u32 Z1623 32),Z6674,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2677,Z7428,Z2677,Z2677⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4248,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1118 86),Z5834,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2014 103),Z6972,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2900,(R Z7651 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4586 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z6166 u64 64),Z1288,Z1288⟩,⟨Z2252,Z7133,Z2252,Z2252⟩,⟨(R u121 Z3040 121),(R Z7788 u31 31),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z684 78),Z5299,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1422,(R Z6492 u64 64),Z1422,Z1422⟩,⟨(R u112 Z2498 112),Z7280,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3376⟩,⟨⟨Z917,(R Z5507 u124 124),Z917,Z917⟩,⟨(R u38 Z1724 38),Z6752,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u53 Z2722 53),Z7451,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4310,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1153 u31 31),Z5871,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z7005 u31 31),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u57 Z2920 57),(R Z7687 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4643,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,Z6246,Z1328,Z1328⟩,⟨Z2323,Z7186,Z2323,Z2323⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7829 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5373 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1495,Z6558,Z1495,Z1495⟩,⟨Z2576,Z7305,Z2576,Z2576⟩,Z3498⟩,⟨⟨Z966,(R Z5584 u124 124),Z966,Z966⟩,⟨(R u103 Z1803 103),(R Z6838 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2741 117),Z7483,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R Z5779 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6906,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),Z7553,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4414,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1182,Z6042,Z1182,Z1182⟩,⟨Z2194,Z7050,Z2194,Z2194⟩,⟨(R u121 Z2944 121),Z7721,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4724 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1372,Z6342,Z1372,Z1372⟩,⟨(R u15 Z2420 15),Z7232,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3244⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5405 u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1590,(R Z6626 u64 64),Z1590,Z1590⟩,⟨Z2649,Z7395,Z2649,Z2649⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4200,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z5806,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u38 Z1939 38),Z6936,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7629 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4574 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),Z6118,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,Z7108,Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R Z7758 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5274 u42 42) u106 106) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1392,Z6434,Z1392,Z1392⟩,⟨(R u112 Z2486 112),(R Z7256 u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3325⟩,⟨⟨Z888,(R (R Z5469 u42 42) u106 106),Z888,Z888⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6690,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2693,(R Z7433 u64 64),Z2693,Z2693⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4258,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1122 86),Z5855,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u103 Z2022 103),(R Z6981 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2904,(R Z7658 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z422 65),Z4598,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z6194,Z1300,Z1300⟩,⟨(R u112 Z2273 112),Z7159,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3073 u64 64),(R Z7794 u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),(R Z5304 u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6502,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2502 112),Z7287,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3415⟩,⟨⟨Z938,(R (R Z5546 u42 42) u106 106),Z938,Z938⟩,⟨(R Z1762 u106 106),Z6760,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2726 53),(R Z7458 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4346,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,Z5962,Z1157,Z1157⟩,⟨(R u112 Z2073 112),(R Z7015 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2928 57),Z7694,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4676,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1335,(R Z6260 u31 31),Z1335,Z1335⟩,⟨Z2342,Z7192,Z2342,Z2342⟩,⟨(R Z3181 u64 64),(R Z7841 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z5378 u42 42) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1499,(R Z6568 u64 64),Z1499,Z1499⟩,⟨Z2599,Z7340,Z2599,Z2599⟩,Z3538⟩,⟨⟨Z970,(R (R Z5756 u42 42) u106 106),Z970,Z970⟩,⟨Z1818,Z6860,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z7487 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z5762 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z6880 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),Z7501,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4364,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,Z5982,Z1163,Z1163⟩,⟨(R u57 Z2102 57),Z7029,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R Z7701 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4692,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1340,Z6286,Z1340,Z1340⟩,⟨Z2348,Z7198,Z2348,Z2348⟩,⟨Z3207,(R Z7847 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u15 Z712 15),Z5384,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 Z1513 32),(R Z6588 u31 31),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2608,(R Z7364 u31 31),Z2608,Z2608⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5784 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1865,Z6914,Z1865,Z1865⟩,⟨(R u53 Z2810 53),Z7576,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4556 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1209 86),Z6074,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2215,Z7072,Z2215,Z2215⟩,⟨(R u57 Z2950 57),Z7728,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),Z5199,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1377,Z6362,Z1377,Z1377⟩,⟨(R u112 Z2433 112),(R Z7239 u31 31),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3258⟩,⟨⟨(R u1 Z825 1),(R Z5412 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1601 u96 96),Z6646,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2663,Z7405,Z2663,Z2663⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4230,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1108 86),Z5813,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2005 103),Z6942,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R Z2880 u64 64),Z7640,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),Z6142,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z7122,Z2237,Z2237⟩,⟨(R u57 Z3013 57),(R Z7767 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5282 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1401 32),Z6462,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2491 112),(R Z7262 u31 31),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3351⟩,⟨⟨(R u86 Z897 86),Z5477,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u65 Z1692 65),(R Z6710 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2713 u124 124),Z7441,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4284,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1127 86),(R Z5861 u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u103 Z2027 103),Z6990,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2909,(R Z7672 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z431 65),Z4614,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1312,Z6214,Z1312,Z1312⟩,⟨Z2302,Z7176,Z2302,Z2302⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7805,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),Z5318,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1469 u31 31),Z6526,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7295,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨Z945,Z5555,Z945,Z945⟩,⟨(R Z1788 u39 39),Z6791,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2732 53),Z7466,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z5766 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z6895,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z7518,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4388,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1169,Z6006,Z1169,Z1169⟩,⟨(R u121 Z2126 121),Z7034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z7709,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4704,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1362 u31 31),(R Z6314 u31 31),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7209,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u15 Z720 15),Z5388,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z6600 u31 31) u64 64),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2613,(R (R Z7369 u31 31) u64 64),Z2613,Z2613⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5788 u42 42) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6921,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2833 117),Z7580,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4560 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1218,Z6094,Z1218,Z1218⟩,⟨Z2220,Z7079,Z2220,Z2220⟩,⟨(R u121 Z2977 121),(R Z7732 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5225 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1384,Z6394,Z1384,Z1384⟩,⟨(R u103 Z2441 103),Z7244,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3263⟩,⟨⟨(R u65 Z849 65),Z5417,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1617 32),Z6662,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2668,(R Z7422 u64 64),Z2668,Z2668⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4240,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1115 86),Z5828,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2010 103),(R Z6958 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2894,Z7646,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4583 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6156,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R Z7127 u64 64),Z2241,Z2241⟩,⟨(R u121 Z3037 121),(R (R Z7775 u31 31) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z5289 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1412 32),Z6482,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2495 112),Z7268,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3357⟩,⟨⟨Z905,Z5495,Z905,Z905⟩,⟨(R u65 Z1703 65),Z6725,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2717 u124 124),Z7447,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4302 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z5867 u124 124),Z1135,Z1135⟩,⟨(R u38 Z2042 38),Z6998,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u57 Z2916 57),Z7682,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4632,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1325,(R Z6230 u64 64),Z1325,Z1325⟩,⟨Z2320,Z7182,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7816 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z5330 u42 42) u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1473 u31 31),Z6538,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7301,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3491⟩,⟨⟨Z958,Z5564,Z958,Z958⟩,⟨(R u103 Z1796 103),(R Z6828 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2738 117),Z7477,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5776 u42 42) u106 106) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6902,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2780 117),(R Z7530 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4408,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1178,(R Z6026 u64 64),Z1178,Z1178⟩,⟨Z2190,(R Z7044 u31 31),Z2190,Z2190⟩,⟨(R u121 Z2941 121),(R Z7717 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4716,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1367 u31 31),Z6330,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2413,Z7227,Z2413,Z2413⟩,(R Z3237 u31 31)⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z5396,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u86 Z1544 86),Z6614,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2637,Z7389,Z2637,Z2637⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4192,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),Z5802,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1928 38),(R Z6931 u64 64),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u117 Z2843 117),(R Z7602 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4568 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),Z6106,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z7086 u31 31),Z2224,Z2224⟩,⟨Z2999,Z7745,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5271 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1389,(R Z6414 u31 31),Z1389,Z1389⟩,⟨(R u112 Z2483 112),Z7253,(R u112 Z2483 112),(R u112 Z2483 112)⟩,(R u112 Z3304 112)⟩,⟨⟨Z879,(R (R Z5465 u42 42) u106 106),Z879,Z879⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6676,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2678,Z7430,Z2678,Z2678⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4252,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1119 86),(R Z5835 u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z2016 103),(R Z6973 u31 31),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2901,(R Z7654 u31 31),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4587 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1290,Z6170,Z1290,Z1290⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7136 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3041 121),(R (R Z7790 u31 31) u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z5300 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1423,Z6494,Z1423,Z1423⟩,⟨(R u112 Z2499 112),(R Z7282 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3378⟩,⟨⟨Z922,(R (R Z5542 u42 42) u106 106),Z922,Z922⟩,⟨(R Z1736 u42 42),(R Z6755 u31 31),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2723 53),(R Z7452 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4312,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1154 u31 31),Z5923,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2062 103),(R Z7006 u31 31),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2921 57),(R Z7688 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4644,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1329,Z6250,Z1329,Z1329⟩,⟨Z2325,(R Z7187 u64 64),Z2325,Z2325⟩,⟨Z3158,Z7837,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z5374 u42 42) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1496,Z6562,Z1496,Z1496⟩,⟨Z2581,(R Z7306 u64 64),Z2581,Z2581⟩,Z3500⟩,⟨⟨Z967,Z5586,Z967,Z967⟩,⟨Z1805,(R Z6847 u64 64),Z1805,Z1805⟩,⟨(R u117 Z2742 117),Z7484,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6907,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7562,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4416,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u32 Z1191 32),Z6046,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2196,(R Z7052 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2945 121),(R Z7722 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4728 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1373,(R Z6346 u64 64),Z1373,Z1373⟩,⟨(R u112 Z2428 112),Z7234,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3246⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5407,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1592,Z6630,Z1592,Z1592⟩,⟨Z2659,(R Z7396 u64 64),Z2659,Z2659⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4214 u42 42) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),Z5807,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u38 Z1942 38),(R Z6937 u31 31),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2847 117),Z7633,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4575 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),Z6122,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,Z7110,Z2233,Z2233⟩,⟨(R u57 Z3003 57),(R Z7762 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5275 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1393,Z6442,Z1393,Z1393⟩,⟨(R u112 Z2487 112),(R Z7257 u31 31),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3331⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5470 u42 42) u106 106) u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1659,Z6694,Z1659,Z1659⟩,⟨Z2698,Z7434,Z2698,Z2698⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4273 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1123 86),Z5856,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u103 Z2023 103),Z6982,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2905,(R (R Z7659 u31 31) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z424 65),Z4604,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R Z6198 u31 31),Z1302,Z1302⟩,⟨(R u112 Z2275 112),(R Z7162 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3074 u64 64),(R (R Z7795 u31 31) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z5308,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1444 u124 124),Z6510,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2503 112),(R Z7289 u64 64),(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3417⟩,⟨⟨Z940,(R (R Z5547 u42 42) u106 106),Z940,Z940⟩,⟨(R (R Z1763 u102 102) u106 106),Z6781,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2727 53),(R (R Z7460 u31 31) u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4352,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,Z5966,Z1158,Z1158⟩,⟨(R u112 Z2076 112),Z7018,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2929 57),Z7695,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4680,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1336,Z6262,Z1336,Z1336⟩,⟨Z2344,(R Z7193 u31 31),Z2344,Z2344⟩,⟨(R Z3182 u64 64),(R Z7842 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1500,(R Z6570 u31 31),Z1500,Z1500⟩,⟨Z2600,(R Z7342 u64 64),Z2600,Z2600⟩,Z3540⟩,⟨⟨(R u4 Z973 4),(R (R Z5757 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R Z6862 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R Z7488 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R Z5763 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6884,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),Z7502,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4368,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1164,Z5986,Z1164,Z1164⟩,⟨(R u121 Z2121 121),(R Z7030 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),(R Z7702 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4696,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1341,Z6302,Z1341,Z1341⟩,⟨(R u38 Z2356 38),Z7199,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3208,(R Z7850 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z714 15),Z5385,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z6590 u31 31),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2609,(R Z7365 u31 31),Z2609,Z2609⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z5785 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z6915,Z1871,Z1871⟩,⟨(R u53 Z2817 53),(R Z7577 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4557 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1211 86),Z6078,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2216,(R Z7073 u31 31),Z2216,Z2216⟩,⟨(R u57 Z2951 57),(R Z7729 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),Z5204,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1378,Z6370,Z1378,Z1378⟩,⟨(R u112 (R u103 Z2435 103) 112),Z7241,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3259⟩,⟨⟨(R u65 Z840 65),Z5413,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6654,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2665,Z7408,Z2665,Z2665⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4237,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1110 86),(R Z5814 u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2007 103),Z6943,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2881 u64 64),Z7641,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),Z6146,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z7124,Z2238,Z2238⟩,⟨(R u57 Z3014 57),(R Z7768 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z651 u79 79),Z5283,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1403,Z6470,Z1403,Z1403⟩,⟨(R u112 Z2492 112),(R Z7263 u31 31),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3352⟩,⟨⟨Z899,(R Z5478 u124 124),Z899,Z899⟩,⟨(R u65 Z1694 65),Z6713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2714 u124 124),Z7442,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4290,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1128 86),Z5864,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u103 Z2028 103),(R Z6991 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2910,Z7675,Z2910,Z2910⟩⟩,⟨⟨Z436,Z4616,Z436,Z436⟩,⟨Z1316,Z6218,Z1316,Z1316⟩,⟨Z2316,Z7177,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7807 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),Z5319,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1470 u31 31),(R Z6529 u64 64),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7296,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3465⟩,⟨⟨Z952,(R Z5556 u124 124),Z952,Z952⟩,⟨Z1789,Z6793,Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z7468,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R Z5767 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6898,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R Z7521 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z4392,Z225,Z225⟩,⟨Z1172,Z6014,Z1172,Z1172⟩,⟨(R u121 Z2128 121),(R Z7035 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),(R Z7711 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4706,Z546,Z546⟩,⟨(R Z1363 u31 31),(R Z6316 u31 31),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u78 Z2384 78),Z7220,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u15 Z723 15),Z5392,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u86 Z1535 86),Z6602,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2623,Z7380,Z2623,Z2623⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5792,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6923 u31 31),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2834 117),Z7586,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4565 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u86 Z1221 86),(R Z6098 u64 64),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2221,Z7080,Z2221,Z2221⟩,⟨(R u121 Z2979 121),(R Z7735 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),Z5234,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1386,(R Z6398 u64 64),Z1386,Z1386⟩,⟨(R u103 Z2444 103),Z7245,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3292⟩,⟨⟨(R u65 Z851 65),(R (R Z5421 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1618 32),Z6666,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2671,Z7423,Z2671,Z2671⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4242 u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1116 86),(R Z5829 u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2012 103),(R Z6970 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2895,Z7649,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4584 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6158,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z7128 u31 31),Z2242,Z2242⟩,⟨(R u121 Z3038 121),(R Z7784 u31 31),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z682 78),Z5290,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1413 32),Z6486,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2496 112),(R Z7277 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3373⟩,⟨⟨(R u86 Z908 86),Z5504,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1706,Z6728,Z1706,Z1706⟩,⟨(R Z2718 u124 124),Z7449,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4306,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1136,Z5868,Z1136,Z1136⟩,⟨(R u38 Z2046 38),Z6999,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u57 Z2917 57),(R Z7684 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4636,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1326,Z6234,Z1326,Z1326⟩,⟨Z2321,Z7184,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7817 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),Z5334,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1476,Z6550,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7303,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3493⟩,⟨⟨Z961,Z5575,Z961,Z961⟩,⟨Z1799,(R Z6830 u31 31),Z1799,Z1799⟩,⟨(R u117 Z2739 117),(R Z7478 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z5777 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6904,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2781 117),(R (R Z7538 u31 31) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4410 u124 124),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1179,Z6034,Z1179,Z1179⟩,⟨Z2191,Z7047,Z2191,Z2191⟩,⟨(R u121 Z2942 121),Z7719,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4720,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1368,Z6334,Z1368,Z1368⟩,⟨(R u15 Z2414 15),Z7228,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3242⟩,⟨⟨Z758,Z5403,Z758,Z758⟩,⟨(R u78 Z1545 78),Z6618,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2645,Z7392,Z2645,Z2645⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4196,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),Z5803,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1935 38),Z6934,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7604 u31 31) u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4572 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z6110,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z7091,Z2225,Z2225⟩,⟨(R u57 Z3000 57),(R Z7747 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z595,(R (R Z5272 u42 42) u106 106),Z595,Z595⟩,⟨Z1390,Z6418,Z1390,Z1390⟩,⟨(R u112 Z2484 112),Z7254,(R u112 Z2484 112),(R u112 Z2484 112)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R Z885 u22 22),(R (R Z5467 u42 42) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6678,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2680,Z7431,Z2680,Z2680⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4254,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1120 86),Z5837,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u103 Z2018 103),Z6978,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2902,(R Z7656 u31 31),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4588 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,Z6174,Z1296,Z1296⟩,⟨(R Z2267 u48 48),(R Z7142 u31 31),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3068,(R Z7791 u31 31),Z3068,Z3068⟩⟩,⟨⟨(R u78 Z686 78),Z5301,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1441 u96 96),(R Z6497 u31 31),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2500 112),Z7284,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3412⟩,⟨⟨Z926,(R (R Z5543 u42 42) u106 106),Z926,Z926⟩,⟨Z1741,Z6756,Z1741,Z1741⟩,⟨(R u53 Z2724 53),(R Z7455 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4316,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1155 u31 31),Z5954,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u112 (R u103 Z2064 103) 112),(R (R Z7008 u31 31) u64 64),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u57 Z2922 57),Z7691,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4648,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1330,Z6254,Z1330,Z1330⟩,⟨Z2334,Z7190,Z2334,Z2334⟩,⟨(R Z3179 u64 64),Z7838,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5376 u42 42) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1497,(R Z6565 u64 64),Z1497,Z1497⟩,⟨Z2582,Z7333,Z2582,Z2582⟩,Z3505⟩,⟨⟨Z968,(R (R Z5753 u42 42) u106 106),Z968,Z968⟩,⟨(R u103 Z1808 103),(R Z6853 u31 31),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2743 117),(R Z7485 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R Z5781 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z6908 u31 31),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7563 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4420,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1200 32),Z6054,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2198,Z7068,Z2198,Z2198⟩,⟨Z2946,Z7724,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z564 4),Z4730,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1374,Z6350,Z1374,Z1374⟩,⟨(R u112 (R u103 Z2429 103) 112),Z7235,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3247⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5408,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1594,Z6634,Z1594,Z1594⟩,⟨Z2660,(R Z7397 u64 64),Z2660,Z2660⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4216 u42 42) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5808 u124 124),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u38 Z1945 38),Z6938,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7634 u31 31),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4576 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),Z6126,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,Z7112,Z2234,Z2234⟩,⟨(R u57 Z3010 57),Z7764,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5276 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1394,(R Z6446 u64 64),Z1394,Z1394⟩,⟨(R u112 Z2488 112),(R Z7259 u31 31),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3337⟩,⟨⟨(R Z890 u22 22),(R (R Z5471 u42 42) u106 106),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u1 Z1663 1),Z6696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2699,(R Z7435 u31 31),Z2699,Z2699⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4274 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1124 86),Z5858,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u103 Z2024 103),(R Z6983 u31 31),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2906,Z7664,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z427 65),Z4608,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z6202,Z1305,Z1305⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7169 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3075 u64 64),(R (R Z7796 u31 31) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z5310 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6514,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2504 112),Z7290,(R u112 Z2504 112),(R u112 Z2504 112)⟩,Z3418⟩,⟨⟨Z941,(R (R (R Z5548 u42 42) u106 106) u124 124),Z941,Z941⟩,⟨(R (R Z1764 u102 102) u106 106),Z6785,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2728 53),Z7462,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4356,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,Z5970,Z1160,Z1160⟩,⟨Z2083,(R Z7021 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R Z7696 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z517,(R Z4682 u124 124),Z517,Z517⟩,⟨Z1337,Z6270,Z1337,Z1337⟩,⟨Z2345,Z7194,Z2345,Z2345⟩,⟨Z3183,Z7843,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5380 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1501 32),(R Z6574 u31 31),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2601,(R Z7344 u31 31),Z2601,Z2601⟩,Z3550⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6871,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),Z7490,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29383 ok29383)
