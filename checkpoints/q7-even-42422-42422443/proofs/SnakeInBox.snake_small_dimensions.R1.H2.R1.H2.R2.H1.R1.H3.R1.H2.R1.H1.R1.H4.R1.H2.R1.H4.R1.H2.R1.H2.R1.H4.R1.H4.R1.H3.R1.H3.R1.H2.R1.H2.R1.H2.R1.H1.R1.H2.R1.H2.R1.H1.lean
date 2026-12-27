import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s33457 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522847) (lf 1044953871544025176) (lf 90117)) (node (lf 56628003266595) (lf 16107217008) (lf 56628003266595) (lf 56628003266595)) (node (lf 1441185969646010416) (lf 8855464088253328293964) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003056068993060733092) (lf 140748226920460) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7379454317793767374980) (lf 3490125) (lf 8191327243009885143088) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 117659287601196) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 9298239996915272777818) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 7969849201842958352398) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3539315) (lf 8560262142076933308496) (lf 14161191059)) (node (lf 99517816152213) (lf 1080989262411497518) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 1022431474689376278) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 7674593214670058078230) (lf 811091) (lf 811091))) (node (node (lf 12684894363) (lf 12483338298) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559963) (lf 12214452278) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 1044959920468590648) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 1153035864151556122) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597575) (lf 3522861) (lf 8560118002699601379364) (lf 1597575)) (node (lf 2751782949) (lf 918828887084220460) (lf 2751782949) (lf 2751782949)) (node (lf 55531042021443) (lf 1135024762163740750) (lf 55531042021443) (lf 55531042021443)) (node (lf 8781695141208057757862) (lf 7674512145478718750734) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3424599) (lf 8191291218610912624696) (lf 1155085)) (node (lf 61027123585063) (lf 9372080991117006307372) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388872717) (lf 139654083887216) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 1153003977911222292) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 3506559) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 7527109350565335220276) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 124807321747518) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 7674692293861860409366) (lf 1728691) (lf 1728691))) (node (node (lf 846764701211852940) (lf 117656804573262) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570860085) (lf 9372026953419035902006) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604059) (lf 1022424880303865918) (lf 8523604059) (lf 8523604059)) (node (lf 141304359002353) (lf 882796797167697958) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1105927) (lf 3309881) (lf 8191201136722760400934) (lf 1105927)) (node (lf 15637749925) (lf 98967589650476) (lf 15637749925) (lf 15637749925)) (node (lf 56630687883331) (lf 1080981565829988436) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080992019110461608) (lf 828750301896310798) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 1153035866433257532) (lf 81605370723237347941498886)) (node (lf 97318323159184) (lf 1144014369366392878) (lf 97318323159184) (lf 97318323159184)) (node (lf 15906480269) (lf 1022439170599796748) (lf 15906480269) (lf 15906480269)) (node (lf 1974385) (lf 7674638249566820237332) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 9060335662) (lf 5972893719) (lf 5972893719)) (node (lf 135802505322663) (lf 981883680853704756) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 1022431475628900388) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 1153043560464629782) (lf 8523800631) (lf 8523800631))) (node (node (lf 1335331) (lf 126452897726548) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 1080966172667183162) (lf 16980091053) (lf 16980091053)) (node (lf 14967062742) (lf 1044959922079203408) (lf 14967062742) (lf 14967062742)) (node (lf 3547567) (lf 972878685319921720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3547567) (lf 7010609521500759752752) (lf 598057)) (node (lf 837764100167843978) (lf 9371864818334892130348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5973286983) (lf 8855419057754612645974) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 7010555459613533536270) (lf 1958125) (lf 1958125))) (node (node (lf 10805715085) (lf 3391851) (lf 7969930296323065118788) (lf 10805715085)) (node (lf 12550856883) (lf 138546787237934) (lf 12550856883) (lf 12550856883)) (node (lf 5436465169) (lf 846758100450377748) (lf 5436465169) (lf 5436465169)) (node (lf 141303419314353) (lf 7969687076654419230742) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6107127827) (lf 1080962875541815348) (lf 6107127827) (lf 6107127827)) (node (lf 101717040857256) (lf 8855464075059188760628) (lf 101717040857256) (lf 101717040857256)) (node (lf 5973401685) (lf 846773493613166640) (lf 5973401685) (lf 5973401685)) (node (lf 2056411) (lf 1153018271965249562) (lf 2056411) (lf 2056411))) (node (node (lf 88255274378863047984037892) (lf 14630469639) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 9298239979323086733370) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 720658413146783756) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 999903581619077182) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 140753058922600) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1144046255808168048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175925887434800) (lf 9298239989218691383372) (lf 175925887434800) (lf 175925887434800)) (node (lf 61029942616103) (lf 8191147079233580695564) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2885787659) (lf 3490127) (lf 7010609525898806263864) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 9298140892434703007788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 9372081016405773746266) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 7674728318260832927758) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 3219847) (lf 1153049061915164752) (lf 12013756563)) (node (lf 134702591025317) (lf 15435874350) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586627) (lf 140752723296278) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 6936768487716607623190) (lf 2023669) (lf 2023669))) (node (node (lf 1269909) (lf 1144016568994218042) (lf 1269909) (lf 1269909)) (node (lf 105015911211163) (lf 1035927976699134006) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698569931) (lf 882808887701962812) (lf 14698569931) (lf 14698569931)) (node (lf 141304358953151) (lf 747687708834709540) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1153024869706203172) (lf 1335443)) (node (lf 3288670245) (lf 981879282806931500) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 14630469710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 6124994650483552600078) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 1153043562746331192) (lf 9887797105876965343236)) (node (lf 1450033) (lf 1026919677798285358) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386380) (lf 124807724097604) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 792721505279934484) (lf 8523751535) (lf 8523751535))) (node (node (lf 5838921751) (lf 837764097616855084) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091763) (lf 8412553066105004310580) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 124808529707088) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 1153024868766679062) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228079631) (lf 131950321729614) (lf 4228079631) (lf 4228079631)) (node (lf 8389107757) (lf 8043699252721969889338) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 1022425980218163268) (lf 778327) (lf 778327)) (node (lf 141304291885296) (lf 828759099197292592) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 581639) (lf 3440955) (lf 1153025969352065062) (lf 581639)) (node (lf 8560118009301034123428) (lf 837764093925867564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821735768226848774) (lf 1144034160575987796) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992018976014504) (lf 972865489972428814) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9597698182) (lf 3457381) (lf 1153043563014766652) (lf 9597698182)) (node (lf 131953274978448) (lf 1135009369000722478) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232238784527) (lf 846754801915494414) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510795824) (lf 1153022669609173012) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893333) (lf 1089582) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 12080234548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 140752723410980) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 828750302701617178) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 139646433132549) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 8043744288718243676218) (lf 4228341807) (lf 4228341807)) (node (lf 6376071249) (lf 140752723837016) (lf 6376071249) (lf 6376071249)) (node (lf 3227913) (lf 855787294031331388) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384583) (lf 3227973) (lf 1153024870511509552) (lf 1384583)) (node (lf 26941055082509) (lf 1035922479140945964) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 8486529212276024311894) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 6936804512115580141582) (lf 1941675) (lf 1941675))) (node (node (lf 14027071633) (lf 3285391) (lf 8560262135479863541828) (lf 14027071633)) (node (lf 12550824083) (lf 131948912214062) (lf 12550824083) (lf 12550824083)) (node (lf 7583965201) (lf 1022431474555158548) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014896) (lf 792721505414152214) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738707979) (lf 12080701492) (lf 50031738707979) (lf 50031738707979)) (node (lf 101716906541208) (lf 9371981916323250487348) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564376776) (lf 1022425978875985968) (lf 14564376776) (lf 14564376776)) (node (lf 14020088513050675347516) (lf 1153022670011826202) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565667) (lf 15301910628) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341879) (lf 963882476215320652) (lf 8523341879) (lf 8523341879)) (node (lf 57731139018789) (lf 738678309214519308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 972885282389688388) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 6936768495413189017636) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 16912539772) (lf 127005875314855) (lf 127005875314855)) (node (lf 13624713411) (lf 9372081008709192351820) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1153025967607234572) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3342673) (lf 8191201146618365050936) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 126455380754476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 138553766936676) (lf 13758980291) (lf 13758980291)) (node (lf 16175177957) (lf 8191291195521168441358) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 16912449582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 124805576917028) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 7010591492808599076886) (lf 2007219) (lf 2007219))) (node (node (lf 12684894357) (lf 1080976069815566412) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150619963546) (lf 119858981978166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1022431477239513148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204310388927) (lf 855774099891798052) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 106501) (lf 3309873) (lf 1153049058962374692) (lf 106501)) (node (lf 7046832169) (lf 1144008871808188460) (lf 7046832169) (lf 7046832169)) (node (lf 125907840344261) (lf 15301640270) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282128667113555558440) (lf 8191029986742780477454) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11610988683) (lf 3490139) (lf 8191237177614407335996) (lf 11610988683)) (node (lf 7583703087) (lf 1144013269854748718) (lf 7583703087) (lf 7583703087)) (node (lf 13758980293) (lf 124805308317708) (lf 13758980293) (lf 13758980293)) (node (lf 7449927759) (lf 972865490375082004) (lf 7449927759) (lf 7449927759))) (node (node (lf 819738705199775878) (lf 11543814188) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091735) (lf 918833285265195060) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 17181728928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 1153025968278323222) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375530511) (lf 138547391594574) (lf 6375530511) (lf 6375530511)) (node (lf 12685107381) (lf 102260219166778) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 1044959921273897028) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 936845490254381104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3244349) (lf 1153040263003439142) (lf 1630343)) (node (lf 3959808043) (lf 102266124582956) (lf 3959808043) (lf 3959808043)) (node (lf 963880284776317062) (lf 15435874388) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 892971) (lf 6493992582353198022670) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3457383) (lf 1153035866567475262) (lf 5435957263)) (node (lf 3959857203) (lf 13690830894) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465358) (lf 1022431474152505358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363537) (lf 1153025968144105492) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805780629) (lf 139647037456430) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 1080962874132299828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1022420480646676518) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 972865490777735194) (lf 16577781943) (lf 16577781943))) (node (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516151) (lf 8855419042361449857082) (lf 516151) (lf 516151)) (node (lf 23623090256) (lf 140753059471464) (lf 23623090256) (lf 23623090256)) (node (lf 3178765) (lf 972880884343177276) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384581) (lf 3162439) (lf 8191237171017337569328) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 1144008871808450604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 131955757547606) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1153022669206519822) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3457393) (lf 8191291226307494019142) (lf 1543675923)) (node (lf 33538930286613) (lf 981902372551442478) (lf 33538930286613) (lf 33538930286613)) (node (lf 131955422757064) (lf 1022407285433204758) (lf 131955422757064) (lf 131955422757064)) (node (lf 9445818463007429755056) (lf 882793497961725974) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 1080963975053443126) (lf 12550627467) (lf 12550627467)) (node (lf 34638576050203) (lf 139650057355316) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311374549144) (lf 140752723509296) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436585663037500) (lf 1153024869035114522) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 125906229502117) (lf 1144039658604183652) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650796044470) (lf 1135019264605536332) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076771388835266596) (lf 846764700271607820) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 972886381901316166) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 8560081973902582349860) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1144052852743716988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161633475) (lf 139646433132622) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 8191327223218675843084) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624270987) (lf 3473749) (lf 1153025970560024632) (lf 13624270987)) (node (lf 26941189316623) (lf 9298239971626505338924) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504331) (lf 138553901154406) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 8560289127390813863950) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981059645284720644) (lf 3359103) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424645268) (lf 819754093462863924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 124806919094328) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 8191183113528157863958) (lf 2056419) (lf 2056419))) (node (node (lf 1548449) (lf 1135019265209892940) (lf 1548449) (lf 1548449)) (node (lf 4094124085) (lf 125356540198966) (lf 4094124085) (lf 4094124085)) (node (lf 16913219788) (lf 1044959920737026108) (lf 16913219788) (lf 16913219788)) (node (lf 9445881521099734106302) (lf 140748495519780) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1155205) (lf 3424567) (lf 1153018272770555942) (lf 1155205)) (node (lf 12416524455) (lf 810742496564248620) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878448541828) (lf 1144046255204073550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404873) (lf 7969687072256372719630) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3408225) (lf 8191246184813662093372) (lf 1171471)) (node (lf 7583703057) (lf 963870381587218478) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323589) (lf 846753702403866636) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 6493992585651732906004) (lf 7449731119) (lf 7449731119))) (node (node (lf 963870385950048390) (lf 98964972404782) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669463) (lf 112162266251316) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 846766896543399972) (lf 122610110881991) (lf 122610110881991)) (node (lf 138554908639412) (lf 8191291199919214952470) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1288081174635429902) (lf 139646433083399) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 16980091067) (lf 12482887738) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 1022439174492110918) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 846777895753318456) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 3375425) (lf 7674674293757002055728) (lf 335889)) (node (lf 12550774955) (lf 918828887621337132) (lf 12550774955) (lf 12550774955)) (node (lf 1035945575395639430) (lf 1144046255204073556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 8191102044336818536462) (lf 811083) (lf 811083))) (node (node (lf 9731956877) (lf 3260777) (lf 1153049060707205182) (lf 9731956877)) (node (lf 12282405043) (lf 119852807864366) (lf 12282405043) (lf 12282405043)) (node (lf 5436465229) (lf 124805308383252) (lf 5436465229) (lf 5436465229)) (node (lf 141303419347153) (lf 1153040261795479572) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14563942553) (lf 98964972617780) (lf 14563942553) (lf 14563942553)) (node (lf 11511025036863824265240) (lf 8412697181293080428596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 1022431475763118118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 6789140494130157486106) (lf 1007707) (lf 1007707))) (node (node (lf 55528894275619) (lf 1080983766262743130) (lf 55528894275619) (lf 55528894275619)) (node (lf 1040447) (lf 125356808634426) (lf 1040447) (lf 1040447)) (node (lf 811075) (lf 720657313635139596) (lf 811075) (lf 811075)) (node (lf 3293453) (lf 882809991307231294) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646737) (lf 3342663) (lf 7969930285327948841008) (lf 1646737)) (node (lf 103915460059277) (lf 1135001672419541036) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399365) (lf 9372081014206750490710) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 8191201123528620867598) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3422773267) (lf 3359091) (lf 1153040265150922822) (lf 3422773267)) (node (lf 93091568025196665124454420) (lf 1026940568519524398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131955422724240) (lf 846759199962005526) (lf 131955422724240) (lf 131955422724240)) (node (lf 958515) (lf 999887088273571862) (lf 958515) (lf 958515))) (node (node (lf 120409073868939) (lf 102263641718842) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 9371783759039157452854) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002698) (lf 1022421581366280248) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445872513900345131196) (lf 1153025968546758682) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526040113556504708) (lf 15436144742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228358201) (lf 8855401037858544992332) (lf 4228358201) (lf 4228358201)) (node (lf 134705543946405) (lf 936836692819181580) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244315) (lf 999913477223727184) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90119) (lf 3359011) (lf 140751985180760) (lf 90119)) (node (lf 56628540203047) (lf 16107233392) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926021685304) (lf 125358016593996) (lf 175926021685304) (lf 175926021685304)) (node (lf 9003074083391570215076) (lf 8191093036038052151308) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1138699) (lf 3359055) (lf 1153040263674527792) (lf 1138699)) (node (lf 103915460010125) (lf 9298122878036193493036) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 9372026973210245202010) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 8191210130727875624974) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3252619) (lf 1153040265822011472) (lf 10403111059)) (node (lf 103916265447589) (lf 15301640238) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933443) (lf 1022435872735952918) (lf 5704933443) (lf 5704933443)) (node (lf 811059) (lf 8191102048734865047574) (lf 811059) (lf 811059))) (node (node (lf 1319067) (lf 1144016568389681157) (lf 1319067) (lf 1319067)) (node (lf 103916399583387) (lf 1135007169977630774) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070931) (lf 140752723574840) (lf 14967070931) (lf 14967070931)) (node (lf 14093884496544365527102) (lf 8191327230915257237530) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3359023) (lf 1153022670682914852) (lf 1204363)) (node (lf 3288670247) (lf 94563234857004) (lf 3288670247) (lf 3288670247)) (node (lf 55531042054213) (lf 1144031961552699470) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 8191020979543525720078) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 42334217674763) (lf 3473751) (lf 1153035866164822072) (lf 42334217674763)) (node (lf 91277957943850287122169894) (lf 98961281417262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 9372081028500401651824) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 7010456383720266088468) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 837768491972378676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 138001461280830) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 7969840199041750106134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127759) (lf 119855827861582) (lf 1812127759) (lf 1812127759)) (node (lf 68723570860077) (lf 138550679928886) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 936853182742134846) (lf 778331) (lf 778331)) (node (lf 141304291885296) (lf 999890387479543846) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 122887) (lf 3326265) (lf 8560136018197622521894) (lf 122887)) (node (lf 12416589993) (lf 9297969755648862617644) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 14362001492) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 846764700405825550) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79174434898054) (lf 3539297) (lf 8191327249606954909756) (lf 79174434898054)) (node (lf 131953275011240) (lf 1026922976333217838) (lf 131953275011240) (lf 131953275011240)) (node (lf 8707800064226900869260) (lf 1044959917515800588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 8191147083631627206676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410069) (lf 119855693643822) (lf 3825410069) (lf 3825410069)) (node (lf 135802505322647) (lf 1026919677798498356) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 1022435873675477028) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 1153049058022850582) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 1089620) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 12482936890) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139652943790294) (lf 140752723771472) (lf 139652943790294) (lf 139652943790294)) (node (lf 3383707) (lf 999900283084193848) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 3359043) (lf 7674692308155511570480) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 94563637772332) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 119861129461846) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 7674638246268285353998) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 3457387) (lf 8191291225207982391364) (lf 11879456909)) (node (lf 12282388643) (lf 139646433083438) (lf 12282388643) (lf 12282388643)) (node (lf 7583965261) (lf 1022420479438716948) (lf 7583965261) (lf 7583965261)) (node (lf 132506789224625) (lf 1153006177068728342) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6107127819) (lf 12080021509) (lf 6107127819) (lf 6107127819)) (node (lf 101717040857240) (lf 125356405981236) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385289) (lf 1022420481317765168) (lf 5973385289) (lf 5973385289)) (node (lf 2056379) (lf 6936804518712649908250) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 14630838362) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 138550948364346) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 1153003977374351372) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 1044939577892864062) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 6789149506826970382372) (lf 548875)) (node (lf 88859811120685952419553286) (lf 16912449541) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4765294659) (lf 9372026965513663807564) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 1153018271025725452) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1812062219) (lf 3539279) (lf 7305757431078695960632) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 8855464070661142249516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107537483) (lf 126459138850916) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 8191237152325639897102) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3375485) (lf 1153043564893814872) (lf 14161240211)) (node (lf 134702591025301) (lf 16107044910) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586579) (lf 124805308432410) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 7674638250666331865110) (lf 2056437) (lf 2056437))) (node (node (lf 1269901) (lf 112159112151116) (lf 1269901) (lf 1269901)) (node (lf 102816351084699) (lf 12214501430) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569883) (lf 1022424880169648188) (lf 14698569883) (lf 14698569883)) (node (lf 141304358887647) (lf 792723705108496420) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1153025969217847332) (lf 1597587)) (node (lf 3825541157) (lf 1080958476085477420) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 1135026961187029070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 6936651389728249266190) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 1153049060304551992) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 1080962874132037678) (lf 3288719405) (lf 3288719405)) (node (lf 12249124496039062568972) (lf 1022395190134030348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211023) (lf 828750302298963988) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546404981246148614) (lf 94563234840583) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 102266661453876) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 124809066578008) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389566517) (lf 7674701301061115166742) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375563279) (lf 131950455947342) (lf 6375563279) (lf 6375563279)) (node (lf 68723570810925) (lf 8855355991966666555450) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523604047) (lf 1022431477776384068) (lf 8523604047) (lf 8523604047)) (node (lf 17249059056) (lf 846773497706807344) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1171591) (lf 3473723) (lf 1153029267886997542) (lf 1171591)) (node (lf 1400875) (lf 837764094328520748) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 1035953265466703956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909421) (lf 999887087736700942) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3506533) (lf 1153049060572987452) (lf 1187857)) (node (lf 1080961228892078224) (lf 1144016568389681198) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 61029271330887) (lf 1022421578547707918) (lf 61029271330887) (lf 61029271330887)) (node (lf 13577312604388730732592) (lf 7969840197942238478356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780631) (lf 1105966) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651925142) (lf 1135006070466002996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 1022413883576811558) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 846764701211131930) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 139646433132551) (lf 12013838499) (lf 12013838499)) (node (lf 516155) (lf 117660227125306) (lf 516155) (lf 516155)) (node (lf 193520355442768) (lf 1044959923018727518) (lf 193520355442768) (lf 193520355442768)) (node (lf 3260681) (lf 882808891795603516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646727) (lf 3260741) (lf 7674701315354766327856) (lf 1646727)) (node (lf 33538393350157) (lf 1080958476085739564) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973352521) (lf 8855464093750886432854) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 7010591488410552565774) (lf 1958115) (lf 1958115))) (node (node (lf 14027202705) (lf 3375473) (lf 1153040265016705092) (lf 14027202705)) (node (lf 1482805) (lf 688174) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 1044959918052671508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 828750302433181718) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404369013426299748362) (lf 1144013270325116980) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 1022431476434206768) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065756220) (lf 7674692296060883664922) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 125906229436579) (lf 15301640199) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 1035940071326990412) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 747685508469276684) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 1044942876427747396) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 7010555471708161441828) (lf 1138821)) (node (lf 127005875298467) (lf 17046741118) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161584323) (lf 131948912214094) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 8191237151226128269324) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624254603) (lf 3375445) (lf 1153024871048380472) (lf 13624254603)) (node (lf 26941189349415) (lf 9298194935630231552044) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698520779) (lf 139653278580836) (lf 14698520779) (lf 14698520779)) (node (lf 16980517101) (lf 1153035863346249742) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182836929063844724740) (lf 3473789) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 17046683694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569923) (lf 124805711134758) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7305739397988488773654) (lf 2023651) (lf 2023651))) (node (node (lf 1319061) (lf 13690830853) (lf 1319061) (lf 1319061)) (node (lf 9224218816401005428890) (lf 9298140897932261146678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794253) (lf 972880880249536572) (lf 1794253) (lf 1794253)) (node (lf 140204310257855) (lf 891802896910827556) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 172037) (lf 3424565) (lf 6789194543922755797030) (lf 172037)) (node (lf 7046897705) (lf 6862999537914772619308) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 15435874382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282160193960348811304) (lf 1153003977508569102) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11611021453) (lf 3539291) (lf 8560172059089269456956) (lf 11611021453)) (node (lf 3288703017) (lf 837769590141796398) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 1022407284762116108) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 999887088139354132) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 1135001673023848492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505339063) (lf 8043699249423435006004) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110882003) (lf 1022408385884373028) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549861) (lf 8191246163922941165590) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375858199) (lf 138547525812302) (lf 6375858199) (lf 6375858199)) (node (lf 139100906021045) (lf 981886979388588090) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376087639) (lf 140752723673156) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 972874287273410608) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204807) (lf 3277117) (lf 1153043561538371622) (lf 204807)) (node (lf 3959775267) (lf 9297996777246626889772) (lf 3959775267) (lf 3959775267)) (node (lf 1035937878814244998) (lf 1144040757645852756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909411) (lf 6789140487533087719438) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3539303) (lf 8191327250706466537534) (lf 3288473613)) (node (lf 3557187619) (lf 1135019264605519918) (lf 3557187619) (lf 3557187619)) (node (lf 100949364644900102929432590) (lf 140752723230734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363505) (lf 8191246162823429537812) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393365) (lf 819754097288069172) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 12080283700) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1022421580158320678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 999887088542007322) (lf 16577650871) (lf 16577650871))) (node (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 119859250413626) (lf 8523341879) (lf 8523341879)) (node (lf 23623041104) (lf 720654015100207116) (lf 23623041104) (lf 23623041104)) (node (lf 3195149) (lf 999902482107449404) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646725) (lf 3211591) (lf 1153029268558086192) (lf 1646725)) (node (lf 97318390292645) (lf 963864884029325356) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 9298239994716249522262) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 7010609502809062080526) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 3482023) (lf 8560226107782356140102) (lf 1812111379)) (node (lf 31339638464533) (lf 1080981565829988398) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912656949392) (lf 1022408384944848918) (lf 114912656949392) (lf 114912656949392)) (node (lf 974965) (lf 891800697216483350) (lf 974965) (lf 974965))) (node (node (lf 14698111115) (lf 12214902838) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 9372080995515052818484) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564262040) (lf 140754334122032) (lf 14564262040) (lf 14564262040)) (node (lf 17249050869) (lf 7674701303260138422298) (lf 17249050869) (lf 17249050869))) (node (node (lf 6641602578041397330052) (lf 1144039658738401380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044470) (lf 1080976068271833164) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644037) (lf 855771899526365196) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293463) (lf 999907979665588294) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1153018272636338212) (lf 1138823)) (node (lf 1035927981128999046) (lf 1144052852273938439) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8338874188302428700867) (lf 981902372551442510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1153040261258608652) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476885643) (lf 3490133) (lf 1153029269094957112) (lf 11476885643)) (node (lf 61026184060967) (lf 9372026947921477763116) (lf 61026184060967) (lf 61026184060967)) (node (lf 981896882577490058) (lf 139653412798566) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676941) (lf 1153043559927758862) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876947) (lf 3383707) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 819754093865517108) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 103364831240252) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 1153022669743390742) (lf 2056403) (lf 2056403))) (node (node (lf 1220749) (lf 1144026464464650316) (lf 1220749) (lf 1220749)) (node (lf 4094124077) (lf 126456051843126) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 140750105632828) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 828753601639153702) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1220741) (lf 3473719) (lf 7231952430489609371686) (lf 1220741)) (node (lf 15637749927) (lf 7896017206044386557996) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649892996) (lf 16912449614) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404841) (lf 1153006176531857422) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3154255887) (lf 3440993) (lf 1153030368875036732) (lf 3154255887)) (node (lf 91882494582086001678942224) (lf 981884780365135918) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724033677) (lf 1022420478901846028) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 1153011674492731412) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 102263507337262) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 9298077846437966217268) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653084887) (lf 1022420480512458788) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 1153035863883120662) (lf 2023543) (lf 2023543))) (node (node (lf 1288081174635397134) (lf 139647037456462) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12685058221) (lf 1135009369000886330) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 1044959921408114758) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 855785095008075832) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598033) (lf 3408193) (lf 8191183127821809025072) (lf 598033)) (node (lf 11611234443) (lf 8043699245025388494892) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 16912449620) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1153012773601722382) (lf 811051) (lf 811051))) (node (node (lf 10805715087) (lf 3309929) (lf 7674737355146901635140) (lf 10805715087)) (node (lf 12550840499) (lf 126450682937390) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 1022407285298987028) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347121) (lf 1153043560330412052) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14564139161) (lf 981883683739484212) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974313) (lf 8855419039062914973748) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 1022435873809694758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 6789194537325686030362) (lf 1007675) (lf 1007675))) (node (node (lf 55528894308389) (lf 1080983766396960858) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341815) (lf 9371972912422530613306) (lf 4228341815) (lf 4228341815)) (node (lf 811043) (lf 7231790286609372577804) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 891817190561988670) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384601) (lf 3375437) (lf 8191291214212866113584) (lf 1384601)) (node (lf 103915728511141) (lf 1144008871808499756) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 125358956118106) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 8560136005003482988558) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3391859) (lf 8560289158177139441734) (lf 10134659219)) (node (lf 103916265447603) (lf 1080983764853276718) (lf 103916265447603) (lf 103916265447603)) (node (lf 1080978823225868432) (lf 1022420479572934678) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974947) (lf 1044923084547358742) (lf 974947) (lf 974947))) (node (node (lf 981886983751221386) (lf 981886982274367546) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124557991190806554) (lf 8412634131997808754742) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844703002650) (lf 1022424879901212728) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089087) (lf 1153029267081691162) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113757855876) (lf 1135033558995271782) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228358193) (lf 117661435084876) (lf 4228358193) (lf 4228358193)) (node (lf 9003074085041039229124) (lf 972865489838211084) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359007) (lf 1044949473497514064) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3457315) (lf 1044957170078908510) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1135039056419192944) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926021685296) (lf 126457528238156) (lf 175926021685296) (lf 175926021685296)) (node (lf 1892455) (lf 1153011673955860492) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3408207) (lf 1153043562209460272) (lf 1006739467)) (node (lf 130303739076749) (lf 8855419034664868462636) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 138553095848026) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 1153025967741452302) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3449251) (lf 8560289163674697580624) (lf 12013723795)) (node (lf 103916265447573) (lf 1135032458745249838) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 1022439171270885398) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 1153012774138593302) (lf 679987) (lf 679987))) (node (node (lf 10403094669) (lf 1144016568860000314) (lf 10403094669) (lf 10403094669)) (node (lf 105015911276715) (lf 963870381587464246) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070923) (lf 855787289937690684) (lf 14967070923) (lf 14967070923)) (node (lf 115457101795695841518534718) (lf 1153040262198132762) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3408175) (lf 7969840206738331500580) (lf 1335435)) (node (lf 3825541159) (lf 94563637510188) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 1026940568519524430) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1153002877996924942) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217707533) (lf 3539287) (lf 8191327247407931654200) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 98961684070446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386436) (lf 139654889193596) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 738678309751390228) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 9060335621) (lf 5838675991) (lf 5838675991)) (node (lf 93694038668630720082395158) (lf 837768492375031860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232775721031) (lf 124807724400708) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 8191201127926667378710) (lf 2007157) (lf 2007157))) (node (node (lf 4228079639) (lf 125353251864654) (lf 4228079639) (lf 4228079639)) (node (lf 4094074925) (lf 139650191573046) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 1044959920871243838) (lf 6376054863) (lf 6376054863)) (node (lf 141304291885296) (lf 1044926383753330726) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 188423) (lf 3359035) (lf 1153024869840420902) (lf 188423)) (node (lf 15637815465) (lf 9371756731943835041836) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 1144031961552699476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 855771899660582926) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79174434898054) (lf 3375461) (lf 1153040264479834172) (lf 79174434898054)) (node (lf 1080961228892078224) (lf 1080966172666970158) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232238784583) (lf 140752723214348) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992464) (lf 1153018271562596372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893717) (lf 119855827861550) (lf 5972893717) (lf 5972893717)) (node (lf 135801968320663) (lf 1035926877187457076) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 1022439172210409508) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 738678310154043418) (lf 7986798647) (lf 7986798647))) (node (node (lf 87650737709102135901454371) (lf 688135) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564735) (lf 1135009369000935482) (lf 1564735) (lf 1564735)) (node (lf 17047478490) (lf 1022439175700070488) (lf 17047478490) (lf 17047478490)) (node (lf 3178761) (lf 1044936279357980728) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187975) (lf 3178821) (lf 7969840213335401267248) (lf 1187975)) (node (lf 24741897609229) (lf 963864884029276204) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 9298140915524447191126) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 8191147080333092323342) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 3506539) (lf 8560226106682844512324) (lf 14026940557)) (node (lf 12282388627) (lf 117653516222510) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 1022424877485293588) (lf 5436448785) (lf 5436448785)) (node (lf 141303419117745) (lf 738678309885607958) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6107389979) (lf 12080685108) (lf 6107389979) (lf 6107389979)) (node (lf 833265998702641304) (lf 9371972909123995729972) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973385241) (lf 1022421580829409328) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 7010591495007622332442) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063587) (lf 1144034161180262490) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228309039) (lf 139650460008506) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 720660612170072076) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 140750240350270) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 1153012775078117412) (lf 286739)) (node (lf 88859811120685952352403462) (lf 16912523388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97322144410151951708749891) (lf 138552156323916) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 8191201122429109239820) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3178833) (lf 7674692312553558081592) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 125355869110316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107553867) (lf 9371981942711529554020) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 1153029266276384782) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 1153049062452035672) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1135039055815114798) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698602707) (lf 846761398985261082) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 1153018271696814102) (lf 2007267) (lf 2007267))) (node (node (lf 1548443) (lf 112159246417996) (lf 1548443) (lf 1548443)) (node (lf 9224227824150620029098) (lf 1144014369366638646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698504347) (lf 891816086956720188) (lf 14698504347) (lf 14698504347)) (node (lf 141304358887615) (lf 828752502127525924) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3522863) (lf 1153030367264423972) (lf 1597603)) (node (lf 7046766629) (lf 11543101484) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 1144034160575987790) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243881) (lf 7674521152677973508110) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270128132100) (lf 3440987) (lf 8191210156016643063868) (lf 9887797121270128132100)) (node (lf 62125695688749) (lf 12080021550) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082885) (lf 1022399588180606988) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 846764700808478740) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782161559) (lf 981879285692973100) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 9297996781644673400884) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 124809469231198) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 7969849206241004863510) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375858203) (lf 1089614) (lf 6375858203) (lf 6375858203)) (node (lf 11658900734477227950124) (lf 112162668904506) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 778319) (lf 1022435875822960708) (lf 778319) (lf 778319)) (node (lf 17249042672) (lf 855780696961564720) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1237127) (lf 3506491) (lf 8191291208715307974694) (lf 1237127)) (node (lf 3154485291) (lf 7896044227642150830124) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 15301640276) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 1044923084010487822) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3359079) (lf 1153030369009254462) (lf 1140973581)) (node (lf 1466419) (lf 112155421147182) (lf 1466419) (lf 1466419)) (node (lf 52232104501263) (lf 1022424877082640398) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192074449) (lf 8191201126827155750932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393367) (lf 138547391594542) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 1144013269854961716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 1022418281623388198) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783927) (lf 855771900465889306) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476983971) (lf 139647037456468) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 9298122885732774887482) (lf 8523341883) (lf 8523341883)) (node (lf 193520355442768) (lf 140752723886174) (lf 193520355442768) (lf 193520355442768)) (node (lf 3293449) (lf 891816091050360892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187973) (lf 3293509) (lf 7969849220534656024624) (lf 1187973)) (node (lf 33538124849165) (lf 11543363628) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047094345) (lf 125358687682646) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 7674674275065304383502) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 3408241) (lf 1153049061109858372) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 138546787287086) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579145) (lf 140752723279892) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107209818288) (lf 846764700942696470) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627475) (lf 1144013270459334708) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 9372026952319524274228) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564376728) (lf 1022435874480783408) (lf 14564376728) (lf 14564376728)) (node (lf 1711436586065690684) (lf 7969840201240773361690) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 99517413531813) (lf 15301927012) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866551) (lf 1080976068271784012) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280612) (lf 792721504743063564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 140750643003460) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 7674638258362913259556) (lf 1204357)) (node (lf 819747502366670982) (lf 17046683655) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13624729795) (lf 688206) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 8191291194421656813580) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403045515) (lf 3391829) (lf 7674701319752812838968) (lf 10403045515)) (node (lf 34637904994347) (lf 9371981911925203976236) (lf 34637904994347) (lf 34637904994347)) (node (lf 13758980235) (lf 9372081021903331885156) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 8191327224318187470862) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182981044251920580612) (lf 3506557) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 1144052852273938478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569875) (lf 124806382223408) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7674674279463350894614) (lf 2023635) (lf 2023635))) (node (node (lf 12684894349) (lf 13691297868) (lf 12684894349) (lf 12684894349)) (node (lf 9224227823600260169882) (lf 8486529194683838267446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072795) (lf 999902478013808700) (lf 2072795) (lf 2072795)) (node (lf 140203773386943) (lf 972867690203643940) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 303109) (lf 3522869) (lf 7674638259462424887334) (lf 303109)) (node (lf 11342766245) (lf 7527082324569524437036) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 16107044942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 720660612304289806) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758734477) (lf 3318163) (lf 1153029269363392572) (lf 13758734477)) (node (lf 7583703085) (lf 918834384642424878) (lf 7583703085) (lf 7583703085)) (node (lf 13758980237) (lf 1022413881831981068) (lf 13758980237) (lf 13758980237)) (node (lf 8523735119) (lf 1044923084413141012) (lf 8523735119) (lf 8523735119))) (node (node (lf 7896026202252887867526) (lf 1144008872278605868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 8412634130898297126964) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 1022413883442593828) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 1153030366324899862) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375858191) (lf 139646433083397) (lf 6375858191) (lf 6375858191)) (node (lf 12685107373) (lf 1026922976333381690) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 1022431477910601798) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260675) (lf 999895885037682736) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204805) (lf 3309885) (lf 6936804530807277813808) (lf 204805)) (node (lf 3959775243) (lf 9371783753541599313964) (lf 3959775243) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 16107044948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 7674584203072756809742) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3178857) (lf 1153040264614051902) (lf 5435957261)) (node (lf 3959873587) (lf 1144026463994478638) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644899552838074382) (lf 140754333843470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507191877809) (lf 8191291198819703324692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877013) (lf 837768495663366196) (lf 14563877013) (lf 14563877013)) (node (lf 3825655861) (lf 1144013269855010868) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 1022424878693253158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024123) (lf 1044923084815794202) (lf 1024123) (lf 1024123))) (node (node (lf 29140078338083) (lf 1144031962157006934) (lf 29140078338083) (lf 29140078338083)) (node (lf 516143) (lf 9298140900131284402234) (lf 516143) (lf 516143)) (node (lf 827491) (lf 7674485122781442850828) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 1044938478381236284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253521) (lf 3227975) (lf 8191246178216592326704) (lf 1253521)) (node (lf 97318390292621) (lf 1080958476085788716) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 138552827412566) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 7674692289463813898254) (lf 2056363) (lf 2056363))) (node (node (lf 5570207763) (lf 3506545) (lf 8191327255104513048646) (lf 5570207763)) (node (lf 33538661720085) (lf 14362001454) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823225868432) (lf 1022413882503069718) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958563) (lf 936836693490270230) (lf 958563) (lf 958563))) (node (node (lf 14698373275) (lf 12214919222) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 846777891659677752) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 7969849208440028119066) (lf 17249050861) (lf 17249050861))) (node (node (lf 8412490009117514285188) (lf 1080990363466727526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17047216314) (lf 13690896460) (lf 17047216314) (lf 17047216314)) (node (lf 134705812644005) (lf 882793497290637324) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 140750777221190) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 6936804524210208047140) (lf 1204359)) (node (lf 1035927981061849222) (lf 1144052852877934716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 1080981565829988430) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1153043559793541132) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 3359063) (lf 7969885253729721565240) (lf 13624369291)) (node (lf 34637904994319) (lf 138550008840236) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 9372081023002843512934) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1153049057485979662) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925139) (lf 3408255) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930791) (lf 7896026217641687826484) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063486623812) (lf 124807187529788) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 7010609507207108591638) (lf 1859795) (lf 1859795))) (node (node (lf 1548437) (lf 1144026464598868044) (lf 1548437) (lf 1548437)) (node (lf 8389107771) (lf 131953610063926) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 140752723607612) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099197104318) (lf 846768000148668454) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1351813) (lf 3522871) (lf 7674674288259443916838) (lf 1351813)) (node (lf 11879653541) (lf 8043591158634331406380) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 17046683726) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 747685508603494414) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3154239499) (lf 3473761) (lf 7969930291925018607676) (lf 3154239499)) (node (lf 132503030833321) (lf 12214255662) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432077) (lf 1022424876948422668) (lf 14027432077) (lf 14027432077)) (node (lf 17114734831) (lf 6789194534027151147028) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677910037) (lf 112159112134702) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 9371864822732938641460) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 1022424878559035428) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 8191327228716233981974) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613441822734) (lf 117656804573268) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 139100905971885) (lf 1144016568389845050) (lf 139100905971885) (lf 139100905971885)) (node (lf 8523604047) (lf 140752723689542) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 882806692772347960) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335897) (lf 3473729) (lf 8560118009296671146032) (lf 335897)) (node (lf 12550758563) (lf 8855355984270085161004) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 17046683732) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 6789194530728616263694) (lf 614443) (lf 614443))) (node (node (lf 11879456911) (lf 3342697) (lf 8191246189211708604484) (lf 11879456911)) (node (lf 12148170915) (lf 131948912164910) (lf 12148170915) (lf 12148170915)) (node (lf 5436465225) (lf 1022413882368851988) (lf 5436465225) (lf 5436465225)) (node (lf 132507057660081) (lf 720660612841160726) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161576596) (lf 1026919680147488820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107974297) (lf 119858847760436) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1044959919260631078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 6936768489915630878746) (lf 2072827) (lf 2072827))) (node (node (lf 55528894341157) (lf 14630469637) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 126456320278586) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 8191020978444014092300) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 936853186835775550) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646745) (lf 3391821) (lf 8560226095687728234544) (lf 1646745)) (node (lf 97318390243469) (lf 8486466138791496826924) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 126458467762266) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 1153024868229808142) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3424627) (lf 1153049061244076102) (lf 10403094675)) (node (lf 101716973740197) (lf 14630469678) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1022424877619511318) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 140748227002390) (lf 974931) (lf 974931))) (node (node (lf 10805797013) (lf 981886982408585274) (lf 10805797013) (lf 10805797013)) (node (lf 105016045559987) (lf 112162400469046) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696389844702937114) (lf 1022431476971077688) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529118) (lf 7969930273233320935450) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368103) (lf 1144040758115811430) (lf 1368103) (lf 1368103)) (node (lf 4228325425) (lf 8855419052257054507084) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229092) (lf 999887087602483212) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408159) (lf 140751448309840) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 140752387833950) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1144046255673950320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926021652528) (lf 131955086458956) (lf 175926021652528) (lf 175926021652528)) (node (lf 65428391796839) (lf 8191102043237306908684) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1812045835) (lf 3457359) (lf 1153049059767681072) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 139652607492186) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 7305793436785970806798) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3187075) (lf 1153043564356943952) (lf 14161207443)) (node (lf 101716973625493) (lf 1144039658134208558) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 1044959918186889238) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 6789194535126662774806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684845205) (lf 1144016568389681159) (lf 12684845205) (lf 12684845205)) (node (lf 105015911276699) (lf 1026920777310175286) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070875) (lf 1022421581634715708) (lf 14967070875) (lf 14967070875)) (node (lf 141304358953183) (lf 1153043560733065242) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597579) (lf 3440943) (lf 8191201135623248773156) (lf 1597579)) (node (lf 7046766631) (lf 963864884029014060) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 1080983764853276750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 720658413281001486) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3342681) (lf 1153040264211398712) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 981883680853491758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 138001326563388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 747685509006147604) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838659603) (lf 810742499852582956) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407855654) (lf 8043618184630142189620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 124807858618438) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 8560136009401529499670) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375563287) (lf 126452897726542) (lf 6375563287) (lf 6375563287)) (node (lf 8389107765) (lf 918836583800078394) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 140754334236734) (lf 8523604055) (lf 8523604055)) (node (lf 17249059068) (lf 140748629737510) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 319495) (lf 3391803) (lf 7674701309857208188966) (lf 319495)) (node (lf 15637881001) (lf 100067101294636) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 14630469716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 936836692953399310) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9664848006) (lf 3424613) (lf 8560289152679581302844) (lf 9664848006)) (node (lf 131953275011216) (lf 12482723886) (lf 131953275011216) (lf 131953275011216)) (node (lf 44535523106831) (lf 124805308334094) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 8191183112428646236180) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 131950321729582) (lf 5973155865) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 1080962874132250676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631447) (lf 1044959919126413348) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 792721505682587674) (lf 7986667575) (lf 7986667575))) (node (node (lf 11208532131) (lf 1106004) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 1144016568389894202) (lf 4228341815) (lf 4228341815)) (node (lf 17047478486) (lf 1044959922616074328) (lf 17047478486) (lf 17047478486)) (node (lf 3211529) (lf 140749837697080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253511) (lf 3195205) (lf 8191201142220318539824) (lf 1253511)) (node (lf 33538393350181) (lf 981879282807193644) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286981) (lf 9371927891819419615318) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1153018271159943182) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 3539307) (lf 1153035866970128452) (lf 11879587985)) (node (lf 12550824099) (lf 125351037141038) (lf 12550824099) (lf 12550824099)) (node (lf 7583965257) (lf 1022425976996937748) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107210014928) (lf 747685509140365334) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738707987) (lf 12080021511) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717040758936) (lf 126455917625396) (lf 101717040758936) (lf 101717040758936)) (node (lf 12691760790363645214744) (lf 1022424879364341808) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436586065756268) (lf 8191183115727181119514) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 99517413499043) (lf 1080989263820882020) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672815) (lf 9372080998813587701818) (lf 69823216672815) (lf 69823216672815)) (node (lf 59930430971941) (lf 7010456379322219577356) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293461) (lf 936856485370658884) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 6789194542823244169252) (lf 548883)) (node (lf 127004935774371) (lf 16912449543) (lf 127004935774371) (lf 127004935774371)) (node (lf 13356277955) (lf 139651667968076) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1153024868095590412) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3244369) (lf 7969840217733447778360) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 9371972904725949218860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107521091) (lf 131956697071716) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 1153030365788028942) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1144046255204073518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134467) (lf 1022424877887946778) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 6936804516513626652694) (lf 2007251) (lf 2007251))) (node (node (lf 10805747853) (lf 1080976069681348684) (lf 10805747853) (lf 10805747853)) (node (lf 9224227824150620029082) (lf 117659958689846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 936852083230507068) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358756543) (lf 846766900637040676) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 8560226089090658467876) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1135001672419229740) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 1080989262411497550) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807456308923179341512744) (lf 7969669057857863204878) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797121270329483268) (lf 3473755) (lf 1153025970828460092) (lf 9887797121270329483268)) (node (lf 3288719401) (lf 1135006070465789998) (lf 3288719401) (lf 3288719401)) (node (lf 14027432139) (lf 1022401787203895308) (lf 14027432139) (lf 14027432139)) (node (lf 8523735143) (lf 855771900063236116) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145171) (lf 1080958476085460999) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 9371783757939645825076) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 127558583844968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 8191210135125922136086) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228046863) (lf 1105998) (lf 4228046863) (lf 4228046863)) (node (lf 103916399665325) (lf 9371864826031473524794) (lf 103916399665325) (lf 103916399665325)) (node (lf 1040479) (lf 1022439174357893188) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 882802294725836848) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3522875) (lf 8560226090190170095654) (lf 1368199)) (node (lf 3959791659) (lf 8855274919476792344620) (lf 3959791659) (lf 3959791659)) (node (lf 127008023044291) (lf 1144039658134208596) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 140748226936846) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3424615) (lf 7969930293024530235454) (lf 3288473615)) (node (lf 3691421747) (lf 1080976068271767598) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 936826794463068174) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 1153024868632461332) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877015) (lf 139646903238702) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651826838) (lf 1026919677798547508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 846767996055027750) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 936836693758705690) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013854883) (lf 981902375571374166) (lf 12013854883) (lf 12013854883)) (node (lf 4228309039) (lf 8412697184591615311930) (lf 4228309039) (lf 4228309039)) (node (lf 23623090264) (lf 140754334498910) (lf 23623090264) (lf 23623090264)) (node (lf 3326217) (lf 936852087324147772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253509) (lf 3342661) (lf 1153025970023153712) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 1135001672419491884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047159881) (lf 126458199326806) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 8191183109130111352846) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3441009) (lf 7969930297422576746566) (lf 1204243)) (node (lf 33538930286629) (lf 139646433132590) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579089) (lf 124805308399638) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464106941382832) (lf 855771900197453846) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698111123) (lf 100064618463286) (lf 14698111123) (lf 14698111123)) (node (lf 34638576115739) (lf 138550545711156) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311374549144) (lf 1044959919931719728) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 8191201130125690634266) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692598437) (lf 1135032459349426276) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819316918) (lf 13690847308) (lf 12819316918) (lf 12819316918)) (node (lf 107598678058756990325784612) (lf 828750301762093068) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227927) (lf 936857584882286662) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 8191147092427720228900) (lf 1335429)) (node (lf 1035920284480454790) (lf 17046757502) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14161600707) (lf 138546787287118) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 1153035863212032012) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476787339) (lf 3424597) (lf 8191210153817619808312) (lf 11476787339)) (node (lf 34637904994343) (lf 131952938975276) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504387) (lf 131956831289446) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 1153040261392826382) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 7527091336166825705524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 981902380672499858) (lf 138000521756720) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 7969822184643240591382) (lf 2023603) (lf 2023603))) (node (node (lf 1319053) (lf 13690830855) (lf 1319053) (lf 1319053)) (node (lf 1548349) (lf 8855464076158700388406) (lf 1548349) (lf 1548349)) (node (lf 2072781) (lf 1044938474623098940) (lf 2072781) (lf 2072781)) (node (lf 9445881521099734106334) (lf 999889287967916068) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 565253) (lf 3408183) (lf 8560081975002093977638) (lf 565253)) (node (lf 11879653543) (lf 810742496161595436) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 1135039055815114830) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659657) (lf 7674539167076483022862) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 7969885255928744820796) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 100060793061422) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027432133) (lf 1022418279878557708) (lf 14027432133) (lf 14027432133)) (node (lf 8523735087) (lf 140748226986004) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870386017198214) (lf 1144008872412823596) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802102669479) (lf 8855355988668131672116) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1022418281489170468) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 7969930271034297679894) (lf 16443547829) (lf 16443547829))) (node (node (lf 1288081174635429910) (lf 139646903238734) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 139100906021037) (lf 1080966172667134010) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376087631) (lf 1022435875957178438) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 140749300826160) (lf 3293443) (lf 3293443)))) (node (node (node (lf 204817) (lf 3350935) (lf 7010591507102250238000) (lf 204817)) (node (lf 11611234467) (lf 918828887218683948) (lf 11611234467) (lf 11611234467)) (node (lf 1035945575462789254) (lf 1135039055815114836) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 1153011674090078222) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 3211625) (lf 1153043563148984382) (lf 5436219409)) (node (lf 3691405347) (lf 117653516173358) (lf 3691405347) (lf 3691405347)) (node (lf 1712209) (lf 1022399588717477908) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 8191327227616722354196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416458905) (lf 918833288956182580) (lf 12416458905) (lf 12416458905)) (node (lf 31339772813353) (lf 117659824472116) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 1022425978204897318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 140748227035162) (lf 1040507) (lf 1040507))) (node (node (lf 55528357404707) (lf 1035947770123173978) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341871) (lf 8855464078357723643962) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 1152999579327774732) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 140750106132540) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384593) (lf 3293511) (lf 1153030368069730352) (lf 1384593)) (node (lf 95119232770189) (lf 11543412780) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 139652339056726) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7969840194643703595022) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 3539313) (lf 8560262136579375169606) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 1135024762163740718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131955422757008) (lf 1022418280549646358) (lf 131955422757008) (lf 131955422757008)) (node (lf 958547) (lf 972865490509299734) (lf 958547) (lf 958547))) (node (node (lf 120409073868947) (lf 1144014369970962486) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 9297996782744185028662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909905947) (lf 1022420481854636088) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249050813) (lf 8191210137324945391642) (lf 17249050813) (lf 17249050813))) (node (node (lf 8412526037914533249156) (lf 15436128358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17047216310) (lf 1144026463994544204) (lf 17047216310) (lf 17047216310)) (node (lf 128108474179749) (lf 891800696545394700) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 972891879459455056) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 8191183121224739258404) (lf 1335431)) (node (lf 1384489) (lf 810742494416715820) (lf 1384489) (lf 1384489)) (node (lf 55530505150531) (lf 14362001486) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 720657313769357326) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 8191246182614638837816) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 138554572243056) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 720658413683654676) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147957909) (lf 3473791) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930775) (lf 100067638165556) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544308436063486623764) (lf 138001327063100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 7305757412386998288406) (lf 1859763) (lf 1859763))) (node (node (lf 1548429) (lf 9060384846) (lf 1548429) (lf 1548429)) (node (lf 33539064504365) (lf 9298239977124063477814) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087631) (lf 140754334220348) (lf 6376087631) (lf 6376087631)) (node (lf 9408965512754617893054) (lf 855775199403425830) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1613957) (lf 3277113) (lf 8560118003799113007142) (lf 1613957)) (node (lf 12416524453) (lf 8855247897879028072492) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 1144052852273938510) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080992019110461640) (lf 792721504877281294) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301985295) (lf 3490145) (lf 8191291220809935880252) (lf 5301985295)) (node (lf 132503030833297) (lf 1135007169977434158) (lf 132503030833297) (lf 132503030833297)) (node (lf 13758931085) (lf 1022431474018287628) (lf 13758931085) (lf 13758931085)) (node (lf 17114718439) (lf 6936768486617095995412) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410071) (lf 8926117934) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 98961684283444) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 1022425978070679588) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1153040261929697302) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805772432) (lf 119855827861588) (lf 10805772432) (lf 10805772432)) (node (lf 16980091061) (lf 1026922976333430842) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612375) (lf 1022435876628267088) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 936849888300892216) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598041) (lf 3522881) (lf 1153022671488221232) (lf 598041)) (node (lf 12550758539) (lf 112161729380396) (lf 12550758539) (lf 12550758539)) (node (lf 5436416071) (lf 1144052852273938516) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 6936768483318561112078) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940559) (lf 3359083) (lf 1153030369411907652) (lf 14026940559)) (node (lf 12148170899) (lf 639022) (lf 12148170899) (lf 12148170899)) (node (lf 7583965263) (lf 1022418280415428628) (lf 7583965263) (lf 7583965263)) (node (lf 141303419314385) (lf 7674539171474529533974) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 9298140896832749518900) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1777753) (lf 140752723427366) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 7674638252865355120666) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 14630821978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 131953878499386) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 1153002877862707212) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 972881983854805054) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646761) (lf 3457357) (lf 1153035865627951152) (lf 1646761)) (node (lf 130304007577765) (lf 8855401020266358947884) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564335817) (lf 131956025983066) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 7674701296663068655630) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3506547) (lf 8191327260602071187536) (lf 12013707411)) (node (lf 101716973740181) (lf 1135026961187029038) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1022425977131155478) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 6789140491931134230550) (lf 974899) (lf 974899))) (node (node (lf 10805797005) (lf 1080966174076698682) (lf 10805797005) (lf 10805797005)) (node (lf 105016045559979) (lf 9371864823832450269238) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 1022435875017654328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 8191291202118238208026) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 56628003282983) (lf 1144040758250029158) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094107697) (lf 119860458373196) (lf 4094107697) (lf 4094107697)) (node (lf 8707908163813707907236) (lf 1044923083876270092) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490079) (lf 999917875270238296) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p33457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c3fb519fa33e018a470c8e1121e2212420c8b5108114c62838530a48b186432252438f86206a920c717071948fe354877c91c7238c32f523d8d7a1e5a91dc1291e8148e68ff8768a46f1d2c3cb51e58ec61c8417382e923ca164291ac7b9121948ce26d86c8a463122c890522d8d4648b290cc91d0f7222ac3ac9218a45f09641da922d816a0a32912c91b1151476e3ac857d0af619548ed520f8eae1e0a8e6c76304be05e41c948bf917e47342ca8b5ca39b22fc8fe8759241e2ce4245911f239a22fc8fe88a911561f0c3dc88b7123a48945b584e30ba148963d08b7107b2414c5a4511f89161d641dc91fd22ae2d8c3438b53223e109445487c310f6129426c8b48a41f165c45f50538d6a1e0a45fc8bf23fa483c829521da4362d72907c183200d414e45f8b6f23fa1d8c803819921920ea4520825907260b9c1708b1f06c242a41ff908501ce465c0df90530296483a90ac6bd0f3922fe3b19215078a22fa90acb6f242a48743d387ad0f1a2ab49159225148148ae3aa868d07520aac3b69229880a489e486890f10b548968fe876312d2259412c83b50d2e0e4c38f82e705d219e424a848716722d2405f86b909b21344911c5d12296220a90ed21523fa1d8c3d387ad0d7a3f843cf871703320e3a90ad1fd242a48740c18fe0a44304a4797521f8e821e0290dc755123224743e187b9121622ac90d521da42a1d8c45fc7a70f5a0f4435e9111163d1efe3df88bea43715f42bd864f0dee1d9a90ac3c502be2dbc8fe8aad242a481c3aa9219a3fa15f490bc48d1691485645587b90ffa06e4909c0bf169148460818138a41b0aac906520f86423d02906c3b5148115b62b085308ad315a403e856c858f091416042c3858e01dc161520ba3fe1d9a904c76d0ece0ea43938a41238a2d8a903c17516b9156e45487c311d61b222aac55b0e2a15521f3c6b70eae1d041f3877ea40b1d5c3b3882d24071d5c39e86af0efd480615886c8a3ff1ca45a947718d161ca43b851fd8b5a2d228fdc7a10f3147e611d82350bf947de2ef85e3042d47d63e188df0cbd47ce32f82a311c2243c41251f18cbe242c48d88de91631efc45851ef8d1644f62da875723da1d9c48587c31152246489e51ed8b6a123435a87570de61bdc3be84f70af147ae48788aaa3d312648f251e7813a05dc8f2c497005d125624a8491005d13de27b88aaa3c71c8c8f0c09d0832042c01751df876e1a8414451dd856a1b1a8edc6fd0ef947662f085e3005d475e48991d591e621fa8e9c6c723a3243448788eca39f1a8c8bf51cda23e2d4a8e5c7570efd472615a86c8a38f177439986990bf947162ee869d22fd470e05a828a905b469c48c47c18f8220b2467c905119d470612882a2a37f093415682a286c70d8c32f46138886184a8dec0e3059146ee32f88af11e6238a8dcc0b5051d46de16a8372a36b197426851b3829e04c2297c4ff0a5d1df63ab877ca36322a448d887aa35f056c1b451ad8b7a2d228d5c25105620a8a8d4c8a9234f246c48551a591e620a28d1c0c9018e008c03a8132a34303ec0904215809e08528cfc8e90f9546761728723020e0d2a8cdc40f08a518560278615042d466601e8235038e07da18cc037028a146c08c430f861e1c4418c5197809e08dc10a40ff820203fc391519585b60e328c9c1310ea604ca7f8c2d9069514ee38b87210aa514ce299853b0e453fbe7f78ff108be3fda8c8d191200211b47fb519188de11ac7fd4fef88c211ac7f7518f8076054c040518d838e07d40f987370625462e0e381f4a30701448c15189809e095c10b51879fb6118c7f15185a2fe19e43b0817aa30308dc11a82889fd746047f584651ff5460e20a8450a30311b42348fe6a2ff1d8c12c86788003002c000851b084d45f619783eea2f7013c11c8080a2f3124c33c51778a961514391517580a211dc0405173a0121b0c7fe51719d6e1e3c759516f8bbe1d7c3a48722a2db05f40c08316a2d7120436f8646901324244045167846a459a8b4c157037d459e02781c7043145960278237043521c64838870a2c71f0c8b0c90b0edd457e3aa8845109a1f0c3df890b116215ec2be86f70c9e1dba8aec3df017e06e28adc7050afd456612c828f03160e4a8abc75d0d321ccc3bc51558eae1d041f48784a2a712040405151a2a21dbc48587c3108a23e41b9865b0e0d454632686510e0e0dcc8a7c8fd120a2122472c8810cbe1efc472514d923621128a5c91b116d13de3dc891c89e313c403c84f6a227444c2c8514989b21742897c5d50e5e1a24897514786aa100a8a2c2db062d450e2b085ca8bf717742fd51418ea61c8a89fc2a904dd44f63ab86b5091a1df437e857890bf1f0442f513b82ca0dea89cd117116d44de09481b6a26b1cac34683ab0ed144b61ba86f9225944ce48e8847921e211a898c2d106e544be0ee85f0a25b0ddc3288768a25711f432351298eae22a445587c30f72242c48e87670c961df2893c2590721449617083f6a2471d5c3c0891d0f7222ac245868f22461c042bc51238eae1adc126877f0cbe24741b1c90f11c10d861b1807b06c144863ac911f8a0215e288ec75902ca0dda88dc2ab0d6e0f5c200877f2233216488bc91b1231445634683a90ed9444e2898515005d44463a6879ea21f16942448443099d190603a807b059518fe31f807f0c81) (ReplayFast.packedGroup 6 0x40ea933c6bb0c3d49968a68858915322a448d88b70b95498e1708348a4c30ed4147525d8b8a401a464c8f31191495e3af876307e91f2648187c900c54546031915103bd49564638905122149060a680808fd7241c3f548fb921e23ec38347cb8f96018a3f0c9090fc148e603180a724131f4c3e352018b3a167c2d08c22a3fb319c2d28c2c9837169c2d58c1a9073241441c48fd920a23f438347dd920e1f723e9c9090fa547be0ac80e7010146b60748080a2a320243e347cb8f96045447487e4a2970afc040480b9206202a893c9f113e602027bdd1190801258e0ad808092334484394864f0ecd237e1bb87a30b012346286841708a1228607481bf00fa13e2444c3b5224d21fe17482e7092920ee3ac82d502ca44ec2bd87a3909e2184459469f8ebe1d2435f879886df452c4544265849e094c0ef40a381460dbc595826516ba1e8c5b7869f24011e8e1328b5d0eb20dbc59591fd0cf6199c3309209121a243c45c87a28f7b19043dbc0e7037d1e8e5a492550ba11e0e9208798894f2414450426586de2cac334826486df0dbc5b7869f1672129c2448b48894f0dbc5b786a11482093c34c8b630baa1a7c59c869316d61d6c33d8b490d56136c32f88df1236231443d88eb0d922d4c39684250be209a4253477f91822222332c0eb01011416430884e86df0dbc2828a410d46495c486890f1172166c59c914916910dbe2828a410cca2dc492b890b123624641b7877f16ba1e0c37f839d079a49823c1c69716d61aa492e477f8d461dfc59c436f8a0a290434b8b6b0cca2dc43518b3924ae242c48d89191222241447e86a90d3a2d8c39380a306de2d743bfd1ef16910dbe27e8b630baa2ce43ad89650a1a144c5ab8b5308721cfc212877f0e0e0dbc2c58f7a8ccb0e74332477590761dbe47988d08ccb141452080a30cca19843cb87150e9a2c7c16a923716ae1cec3ce83c50d3a2d8c393875b0cf6199c3b791511216141c48d8b5d108a498c2c845058eb619ec1d19239049e0e8c3ad8823108a24642828b7107c60dcc37f91ad0f01141612780a30cca19848db8b1f0e9a1e641e28aad16921ae405f82ab0549028e3ba87bd16de028c52086970f45140e48c884503af1d5c3bf86ff06e5028e3de8b710f062cac12783a324ae24444828897122623cc43f88c90cf6259c4b18b530e52499432a86530d521abc5b586950d222ce45b18425094a17ac2f884ab01aa11b411681d7014618cc46d88b50f9a1edc03185650a3a140c2828010a4cb242c48d88450f7a2dc43c18b2b0eae499437f83e306e5499648c87bd16e21e0c595925d8eae0f343bf47bd8f7a1dd45b747bda4ba2d2492a859b0f7a2cac3dc9256a4bb1ef4595925d16ba0e743ad867b0cca19849328b1f22220f14556825124ce211491cc91b2471499e3ad867b0cce19941bb837302be1be42c887690a1a24345ab8b53121e16a42b088b90b9d49963ad82d507b6498427e850d16ae2d4c3a3872922a1498e0af8374a4c31d6c33386650b22057c92b837524bf4534485525d8f7a2cac3ba8b6f24ae496e485925992362114454839d22b546de3ad83c7236d456e3ad83cb02ca220c1ba865d22b5495e3ad867b0ece1db439383a316c61a7452052538a0e16742bc511f8eb605942d1857c917f03ac27d807f0595220e1e5911c8f7b19a41328b5d16921234333888316de1d5445f878f23fa19ec3309255223e1ef42be511f8cce19a44418b6f0eaa47f433d866502be0e441cb87b90ed91ef6454891b0f79220e1328b5d0eb21e0c5b888bf23fa1d8c1dc88830d3e1a4c59c8b6b0916138c88f878f0722057c2be87c391521f0c928c8b70ba1220e1dc878316e222fc3b192510f1e1e2c44152518b2e480688f8b38a21f1d8c3bc87110719220e33c871f07191eee8ec867884cb09942ca8b6e899f243c45c4265a4a2494c9008b4924aa19ec33386610eaa47f41328b6b099e2ce434d8b630e4e1d9c3dcc90d0f7222e42e844cf8f062dc445f85bf16ae2d248fe848924ae1f0c44184cf221e10f45b387490f75495e3aa87bd921648223ddc61d0c4e1b1447587c31106134405f8aac84cb1e0c5b888bf1692495433d86610eaa16fc5ab91fd0d2e1a543488a4116722d8c24485d50e4e1d9c485891112261f0c3dd87bd1106237c463887f099e443c32f84a9087a2d9c13287490bda189c30e525589be13645b586951671494e3c18b71117e16fc5ab8b490ec625a42ef85e10e3e2d9c22c84431b7a1e3c2c38394a40349443c18b71117e16fc5ab8b4923fa1d8c55680bf24a619e435e86bf16d62d9c33f84df0886134c44187c311d64802929c585117d49465a486b91559493e485924d9236220a309c5d70c25492e39e86af0ef948e648592388c1f110c30751dba436476a3c1c7831559492606e80c4a43318a436352078c8220a612183688f071d5c8fe86b707ae1e0c41483970eae24341dc83b516de29043469238905320a490c92068f071ee448e8782a43320a40af83d70d6e1d5c8fe92190f05491e1d4921785561012905c47d010120a68fe83d70d6e1d5c3c1891d0f7222ac4148b5d16a6140490b857890530f5c35b8757117e47f42c2859516de1e0c48c891f0f861ef4485882924161d8c328868d0cfe1a145208b6b16c609648e283930d760b845a48b67163e02fc10182a68fef)) (q (ReplayFast.packedGroup 6 0x4a9606f80c6a54714e42b852878f7e172a936c48b0af1494e88c921fa44a22dc2e75205847a07ea8fdc2450c8546fe2468578a373147444b88aca34f040c09851a38d1648128c6c4250bd54566128837aa27717742fd85ff0e161cdc11e867904e607ca898c2450c8d44b606e80c6a23709344635115a0a2183487c4127824a049c889c7af0f69246e3b19286923300c493648df8eb6237a487c23f06c924263b191588187012c061483b87b620ea483c755123124163b09112920700f48c649018eaa44b247fc7572235183e3a1860e8f071d7c3c148f98eb644ea479c75f234d23c63ad913084cb00d413248e98eb2494a473c7552229238e35691be91bb01348d148db8d4646e246cc75f23f523363ab921e8003119c00043778eb60dda2f5c5d50bd5044e019811283c300d40f041e3806a078a0efc03503bd10a601b8428884f00dc213442b806e10aa055c031015502b601880ac814f00c405340a9806202a2057c031015d04ae022812a822f00cc08b40c180860302103c047040d08260238208840b011c102420d808e083208cc033023110b601b842c8417011c105411580660452223c049088d11160248444889701242254449809211223c0c7570f0121f6487887c912b243c44a47cf92361f3a206c91b08191f3648d87cc9183246c466489d923622723fdc91b0ff50046474801090d723a4435480d91d220323ebc8e90fad21d647488d88f67240c3d94869920621a240ac90310291fbe48187ee8fc7240c3f14861920621d241ac86110692086430882090032184400489b9182226a440c8c111011ffe46087fe918f23cc47141c591e6071245ac8f311e120ce4828832912f241444b486f920a231a42bc85710dd229e42b88dc9123215c453487990ae2242433c85710f1218e45a88da90ab22d442a4831916a20c240bc8b5102d203e45a880e8f6324243d848119212219a3d7c9070f5d201648388108e0f2404383480391fe1c1a3e7c8f90e0d197e473865e881b218c20641c5900a07123e6c8030389018e3e780628f8f1f3403147c58f8e018a3dac7c500c500463da80108f671ecc00847b18f620042950c4250d0e1cb425580a1051e074c2f848ab8b720f8c0b283750e0a1d5c1bb865d0dfe195c3c2891d121e22ac2c050538eae414a1b9c75b06e50dee3ad837a86eb1d6c1ba43798eb60de23b3c7550ecd1db63aa876c8f0b1d5c3c2457d8eb215f22c0c7590b0115e63ac85788af71d642bd457f8eb215fa2f6c5d50bd917be2ea85ee8be317542f8528b80a24a2a944c04b2511490e2f09242a36701348d9503b8ebe40ea924c04b2491499e2ef9266a45f1a8c91748d180a22342444c763111148563af9214a47b1d7c91e52378ebe48da8c9c04d2325185611b8614a53f08d410a51f98bba47e28d0c03b2341466e028919aa3bf09648ef5211809a48428cac7632329462e11a918aa2d7091c8b54217809e085a10cc04f04310876027821c88ab014422a445980a21162229c05108a51146028845088af014422b479b8ebe1e6a3ccc75f0f311e763af879c8f2f1d7c3cb479f8ebe1e7a888c75f2221086e027821a83eb00f40fa43958ec60e522c8c7610b2107462f181d08837178420d40c980960322312c5df0c4904ce0268132826b013409a4139809a04e209bc04d026d031e02580c6818b012c06240b7807202da090c03b024104c602681308bfb17742fe46018bba1802311c5df0c4518862ef86208c3f177c30f461d8bbe18720f9c03d03e507ee01e81fa83ef00f40fb41f9807a07e221ac03f086910ce01f8432887300fc21c4437807e10da21dc03f08750e363b1838c871f1d8c1c743918ec60e421c9c763072544d63aa91348bff17742ff46038bba180a3bcc75d0ef14a36025928ca40700f490151f7809e47da470c8e10cbd381613582671c091ebe3d780108187030c04b80990cf14a7603181130fc21f1a54cca9905620ad45174a99961a0aac54c529b96220ac464f529988aa178420b8722a52f1c8c0869290a52b19cc12f825d0e464a4e2878511005d4a463398671013e4762947c02b0046126a946c0df25114a2e20a8452a51302640625287892616441c48678a50b1a240ee826ea50701442aa52818912136426850ed9d0a0a64824504ba09643b2921c47508f6106a901c069003e07da769ced51c46131c7695163809a013c1a8484f909e2184901490d8eaa458a308c5d70d661d1430844cf899e2432308c2030c21140e3aa8502908b490c42251618e4e1a143aa9160a4ff1c9c34287698eaa1da240fc8f3103d49f68148ecf05e6424a88cc48d2241402e01d803d19c634ec1798d7691a74464201483d879e0b3c1aa85d50d661d14101900b064e189c41e861110c2234a93dc251236d1dae3aa876aa263094489852798d761ba28d3c3ed2075140e3b491a70a05221e4798886a4ef0f5c1e6893aa4e7161c0bd5163a2c6211286fc91710be100229ac5350e45412e825860d21bd20760ee881ca407248c90147758eea49ca935c039007a49aa93ac24f073646da40ec72f0baa1a24155824d074a17b413788c7120a2072939c2cf06aa0c9a938c66f0dd9453e8a787069047246c411526f84423572904d20900c549b60319209015d49ae12c9260a4d301b403882c0a0771af43cc500b807a00fc805903f0bd2) (ReplayFast.packedGroup 6 0x22b4443883907ca057c2cb83b915561e3c1c89377071e222412f8361059a0c9259bc5cf160231c2192c2c307a203245858b3706aa415c735829903460c92580c56118a92aae1dc9157115a20cc4578b9d0eb22fb455587790e221cd4966839304be03241dc88af110e2c045858e7d166e0e945358b51a6922972555c6690cf61a841c982cd05b62aac4438b3706aa4ef46098c2f14d62d449c453bd910e4d246008a5d0baa446a1f2c3e517394ee694a838c87cb0f945854b018772455c4568833115e221c58087790e221c9439a92cd161602fc59b8c2f14d60d541679388960322b441988af110e19a43508393059a0b6c55580bf166e304c6178a6b06aa1cc49c44aab960228ac555872f06aa4e261d29388a76f1a841db8778a67f059499f53b387b24eaa9b2c68b0ed931ae0818132906b31ac41a9364a71b173c44ec89d116d31ae6358835271931ae9d98c6b07b20f545874c6b906a31ac9d993b702be4ee29ddc6fd0caa15e29dcc2e1259a2a5c9158b0aa76f15ec28091db18b14ece63582e107da4ecc0af83950cde1eb49b553b587aa48aa9d9c83526e131ae2ba8c6a906b15d49d687ad10694ec61ea824d26a54ebe12c83b507194eb63bd85c4a757248448a920f0f02192c3798766920305941e58900a67f0e741e5933e97572edc26c8baaa6d71d341f6879897c319bc1ca483599424dac41a4901873a240241ac835158b05945ef4835916224544598801158a20d45e08c1322ba2ba2562cc3717c2457458648358e521dac1ce8bb7158a0f5441a536b8aea22b4253936b270e2e746358c570a6231ca9b5c5750e964dac6358c9ea6d70b841f6936aa7531a843bc539d85c21c8a9c5c8b311621414490939c96c31404918938b0af52d463988b6116a14e9e2418648a74b077439785ec96c31cb45b048cd87d223329d1c65d06f54e860b29384a6cb4d9461b539f87d61e029cec3e3241e1e0432b86ff06f54e661f59398a7370e8447853998d6e483a9cbc7290ed54e5639a8778a7270b8c10b48f987be094447c53918e6e1c8a9c7c16506f14e369b88165178244645db538b82ca2eaa9c4c1dd05ed4e1e1f682e10e9a4dae9b58798a70b14042bd4b37966e4d245a3531f8e524c7a9c1c4250be14e060f88316a6ff0fdc9bb537d876246529bdcb3709b22d1a9bcc18903063aba9bbc3b126b54dd624a91cea6e70b6c94a919498d731ac5ce5147874e451a927d24f26914d36955876b074e2cda971c1bb25c61352635c3d10b3231ac5748add0e524464458891511ce1d9c3b58a2b0d0a0e5c1d3825911b62c040f88aaa89ab123435c84d498d74d3c9a64c4198821ca4473876714fe1a148e28c6aa6e315ec2be8501091a304a32fc7c10cbd4b0639b92c0a6df1d9c41687808f774a541c9479d8f361e7438b87baa6db1cdc2fd536b8cde0e540c6838ca6d3023401753678e561ca45a85365a232315a9b1c1651781455635a9154a6c30524098535f83e217f29aec18907254d6e16d838ea6b3486c3c0511b8d72446a9abc6270c3d2fb6246848b17d94d56395876a87cb0f9441a8c34a6a702fc35c82a4a6a304e49088105071d4d3e3948c54a69b315461a8907017e446435c8825116224543b386510d1a0a9454b82a9245d4d2e03f807b0ae54d2605f86b925014d1e09487470adb13fc2b653458cee0a32298c1290e8e15842985343891a02fc35c84d0a6830b541ba533fa2be0dd299ec14f026d20d624680bf0afa06e440088b28e0f20d4383421b8472086a3ddc66f071905e60bc817707121eea8f1c78d0f12478c8bf533b82b215cc99cc079037d4cde32e8580a66b0aac2005333a35215f2998c15706cd4cbe03a84faa65b0b6c189532b8b7a4ca61ec9052a59b0ed49665327829604c2992c5af22914c8e3f087c4a64307c434e8602a63f1a2c9539230a63b193c3b3531b8736093c1bb531989fe147298bc73f0ac24c563c091390b9d4c4e12c838ca6230b6c39152ed87964bb2987c7290ac24ba6974876aa61b1a143938766a43f487c959530ba43e48c2984c09701914c1e12c9194a60b079c14452fb8a024bea97ec7290e7e158497e85cea60710942525301882610ca97fc7490d7e1e5a894c68d07521da23bed1290af2193c32a8767105a1df297dc729120e44a42bc891d25f54bf645c88b7246a445c3b3864b0ef94bee32a877ca5f322c42bd52f382ea0e4a8fcc61d0c4619848fc92f304294bde4168768a5eb072c0f9489b91362452979c1c70bf94bc62078450a5df4aac26c9287a50e2452976c76925d7497c1ba52e9922a1efc2e752e78d0e158439684ff084a147425291d511314b9635f87490c4a187411d8648a5c710f4091855881db062c07652e19ffa3fd42638e4ea5bf08ec10a52dd922a1d9a96dc72925554b66213885700c54b5e1dc83f288631a6c21885fa900722c440152b98d324ae28dcc42523714b5608192d3829a04c2968c15b0ae54b3e1238642a59b09641c952cb848e191a964c3b107254b1e121835ea58b4afc2be52c3812a03228c6c687231946e68dc9230a58307c418852bfa3521da295ec68d0ed1241e8f59235120d4aee212856109fe1cb428e52b98e6617ea95bc09524914ad604a80c4a567122c47452b189b243c2957c5eb255b147444d88caa5571a2c3b352a9a3521daa953d1a90ecd))) (q (q (ReplayFast.packedGroup 6 0x1f543e888610fba03040d581b11eae3bf40c481030a823adc8d98ff506620cfc2248fc71f4e07fc0a187c88c5b07840ef862906aa082225cd2ff246e1a9433786610e961e6c842907f1f6e137c27484e309ce172484181971c1606640c98183051a3b1425c813d02863c3482f833107de46cc0828392897318b40cc8193030641a47628f61074a03cc04384b9022518b6534892b14ae24642cb862d14de298c39491d38cfe474a9f9c4630f914fc64508fb6a7df03ac27c93ed80fe0b229f5c6c10b5a137c80388a1220d4fa68a3922727cf19fc39583a70ed14f9618d8129185e3cfa9f1c6670cee0a221a7c22b006a011409f919e868f0d3c38b8346a6f3051407885290255081e402820681b303649bc410982121c8a9f0c0df01894f7e0788114a79b4f347f053dd839607da9edc5f503ed4f660898009014d4f5e2a08132a7ab0ce419687229fb30cf4391480f901e1f62030cfd91fbe018422d85729fb717dc21b4fd988ce3f6422d84611fb6103c2358fdd27a712dc21953d181e604529e7c54d08a101860308fdf08ce3f642308fdb081e116c21980611fbe119c7ec846b096e3f728c3c1e30412201440347f3901e1f9a366c3210386082225ccc13015101860308568895b01d4279406180ea116c03084f31fba117c2328fdb1fb2103c2194061a7a23f64291814f1dde055475780f102b63eec02f806108b612b47ee845f08da3f6c7f1840f233610dc30c85e50bee3e7c7c8832103860bcc09581e3101e1fca256d3d11fb2056c0a7807500f6116c25684b909f24f3c8c3853f081e466c21b86cd0d76187c9e981cd00ce01bc03d87110bfa085417282d9005e096c0f953d3839a0d2c10a53d180ea116c23484651fc63f7427c93cf8dbe3f92060c08501814f360d88eee8d9b116c6908d2309f213cc34a86790d9a1aec2299186a797023406c80c483af445c8a681d6a7931c7c389834ca78f1d6c9e388c71096247c0eb53c78df61c0c9e2d1cb22660dca9e1c23d03ed474e8e98766a7830c5c9dfc23f03e94ef6167835505ed4d662d09358a76f039c8b4520b807e482a9c6c5f708754e263b183e50ec61d749c48b2d965a0e6c52153898ec61d749c1c3a50732294a9bcc08d016d4dd62868556a6e315846264c838e5a1cbc5a94c7398e6320a9b3c64b23954d8e37f8372a69b054c1828368a653088c10545038d6e0944281530382a60c5a927cdb71ab618346e35223866204da89cc07700ea0da27a7c331029a0d9a751cc73153a320e1ce8a5098e70ea41cd8be298af4a4c2ab42a584a20a92605c08d0189302603e836697f3070c0ef4a3384fa07d24edc0dd05810f961d4839d074e28ca192cbf90b2a0c942c9858707ca276c6048c370d6a13641ec8b0da41e28ae89c85d093b74d9c62b891d246a4d321f2c2db259a315c48f891d110e48d458688e714550c965fc85930b2a0f941928ca31816276c3df85d109b230e2169c25905a64eda630c76305c245025a8c259072128ae5358b5114550b4e388839283ab0b4c0ea82f898af4e649948adc98830f447f24b0d961a30da28fc4ff0a3d30be0a58136984f036c0634bf987ca171241cc1130fc21fb21f2c3e50b2a20e244ec1a31c8920e61928c7e87cb1eb41f285930b7e16142c39387173a20e461b8c7318ae302409487470ac213642b6889d0b9920e69c38b9d07a220e451f81991fc920e63ca8bf902521d1c4ec883897f330745fc8c41249e2bca586cc0926922c325fec4d917f12d6e170834a87cb0c9464083e517fa1e3c6178c61173a0f440948c2711124ddc5428b5b11ce489c8a34c27830648447774bfd98c24e1c5ce83d10252309c6418bfd1509320e12c83b507260b6c1748b5b02720e9c7944c278306484477e49d98ac24e342b643e5864a320461383e50f1e27645ce8c2f85c24ebc57d93b515092766192874b184e0f943c7878b1906239c54289d911124ebc46181830e221c8442f8c2e99070f441928c2707ca1e3c3c589150f7e27645fed22b15f50f969c38b9d15f60f4405f922b150a320c1f28bfc99070ed412c922f11b608f416480e701ba393a617c76307a2451c690931116b52d8655587771069276e48a93b31906164c62c92db1815276619285bf13b2276c5428c270ba222249d784d902da1c7c173937517f92ba639492bc95570b841f68be126d528fe1c783910e2e19bc3cc483585c20fb41c74325906a0c942cb8a3f15562d849b14a3f864a2b1451f4a758ac2173a51fcae9064a28fc1e58bde947f22cc2828801106a165c1928a3f14ea1e3c5ef931b151630ba6f3c687270530be0dc81b71bce3d340c59379185e37ca6f3c1930306065c7518de7185f03c409e80cd010a044c0538c138fae1f9251fc8b30a0a20d42cb8325031a0f041df819918264c6c5458a3e94eb22cc28288af23aa455c5ef931b14ea1de439a8b6b15170b441cc837494eb1a8452e848b0cf61a8453a8a5d14d62a2c26c9302982713c45d58f4e97e701d41644bed882e145a59bc48b09550c961928ae98aea1712555c57d0af6122c2808bf2864b20d43ae832505c21d341f683b9270e0e3c3b9815f03124dc491288b7166e0b841c686730e46458c94a854700e200f4037834b062e0da2192c835064a165c5f685790a0220e65748bf318260f969a484d924450c965ce8835115e) (ReplayFast.packedGroup 6 0x1e3c3d5548f8bba178c12081f6a55f1a1c21292aea91b36cc28d8dc8a917349428d8d2aa91317742f08436a90f218c3e3548585322de2a41c35308011dd63a283cf0c22080c3ba5481864233baa38c03b28e151fe6a38ceb05e63602a3ec3cb1a4151ee69b85e91af551e607284f2a8ef085c1a65475847e07da6e2c72f0bd20bda6dccd191a220bcc66c4d059b7237142948d04a8e708dc10b547181fa023c8ec546d916614141ba54018f4248f29afc4810dc603ac27c416f82e605bc017519d878e49d4932840493d71cdc9af49c588ee4672186c045061a38ca4b3d19928d6186e34e85fa861b0124747861b12ce1cdc6698e97138a11dc2388e9d061a3a324e2c737008e396c0248e8f19aa3a348ce8e9d061b27ac4e28e570a360c34712496780923a3c4b38cd31d2d259e8d08e2500923a3c4e2851b1d1a11c48d08e2500923a3c2078966a48b03a4279519d847649124f5c5e913d53356207843692cf186c0238e5b280239c44e289670a360bcc7468e570bf210da669c14f0a8211d42b7461b9c9e052c0238e5b00923a3c66a8cd3233a51b430d946fa80e04c2a36c0471cb601247478cd519a64c9c0158029020a08642a8807f08a94676727814b008e396c0248e8f19aa334c19f8345067a0cd48ce81330aa315242a887229fb3464c7ec8130a34305248d0546b838e07ca173c2e704ba0e3296fc62525be1872a34c603048217ea566c4e309be2b32a33c69b085e180aa32c6a3051d518e706902704d2419aa30c0e301d6130aa2fc0db25691b7636e86d50cf1479639091e4a8bb19dc12e825f1209516e1f691108bd710942f55459848e055c1b45457805207da3bec69307664e52383c73f0a0e1df2378c1dd0e0d1bbe37886610ddd183e2eb860ea8ab052c09954538ece46a48df5451915246faa27d12923a24772a26c74d2739512e26f867f0f731ee43b354498b7e1e7aa23c47308ad51160948ef8a887053409b51e58b2212648f254418d3a0a329cec763273950fe3d08778a87b08f4160543b8b46173aa1cc2b504dd50de170838ca3bb1a0c8ee5435894a135c37354338c6a1aec37353bd8d7a48da383d3bd059e1c1aa18c8c9115d17ae2f584a5285f2204465542d848207eaa15c47d087550a68d4857aa84f1d7c3a6942585b21c8aa11c24f06e550863a88722a83f091c1b3541d8e2e0c42a0dc159283303a40df5417a22e472aa0ac2df023a0c4aa09c291051a079c12d802ea8231caca07c3a10ed14d7e34e935ea6e71d8c9b9540d8e521d9aa05c29f0409502617981dea80f041c0828722a7af053c9eb44c18cc219b426144b5898212d433c540585ce09741c9540388ba102c08a8beb084d50060a68239066a0d929ffc03101aa1ed2000c00101514ff61838120a7f7120c32286030c8e4fe63488644a7ef1cdc30147f590ce1fd29f8c10f05e6146c18a8b4ea21b1afc3cf4b798f8e20c415d44e787ae0f241e78b788973139c25c9006840f081c4035109884e13a642b87da897316b427482b1097244225f9c07f181113a627386c109d212742718bf31ffa18b47db4bf380f201fc1648fb68c5b03ac27d44e989ce12e4360862d09d1205688a910c8c5b3edc07193ef1ffa172480182c900fe01ec2b544e989ce1b0431684e91f6e4fbc7fe462d89ce12e436093f10c5a393c0d581b11eae3bf40818133101701ec5f9462d89ce380406e86c10592090c11b823d048a087c161826309ce02bc3ea90091f323e9c7e3880b102a070c31653f189ce3eda99ccbeb022944262d48ad695e305640df44e795e2139c56c84b92212039c9f882b10b522bd2884caf109ce2b6497f91c30d8206fc8b4819900f6191c164910927e21b0c86083ff21452bc625c856889cf12e427387bd82b24ce457844e789ce2b6488384e30d821ef49f882b115a11ef607382c90332064c121823d21920c3c76d90a905e22ce2273cad909721b0427382b10ad2295c9f844e78f7a098c24e8ad9097215a42c980b509ce441c8858e1d09be13a405787d50fa206640c981830fc61f748648edb1f0e03040a280f31d36044c06d82f122d242a29fac47708ad1ef625c85690f79442688485c922191ef656c84b90d821ef49f882b527d6440c88584df0b5229929f8d0852106172483f53eb94ee158454051c380fa06fa5f5c8570fd12bc60ac857095b31b0445044e789ce16742d28ad889cf2bc42cf8ad68973139c25c82b505620aa491b866f0cc22fac9f58a2297d706640cb828c9257453442c840289cf12e491b866f0cc2139c49582b505620aa47fe917309be138c1208a2323862b32495c4e709724bfc3608ffd200e45cc2e490030906191a273c4b9056a0ae4158874b0d8213c424e900709ce13e406f80e51c9e380404280ab0fa21f742d680c089cf401c239847f0aa6143457e859f15bd12e636084b927de4fc225cc6c10972139c06584e9059224ac7fe44e789724fac36084e709c6295c7fe44e789724bfc91b866f0cc21d2c273879a94af039c164892b80f606fa273c6c10586139c0738199032e0b2411e828e89cf1b041618263200e3ff42e484e7200624ac164821f0486091411e82371f8e40247cc8fa70386011c52b81431d6e0674534c19b051d295e01a82630f8a24644048e0103c202d43148bea9257148c07180dd1c02393c01880af0086)) (q (ReplayFast.packedGroup 6 0x17c2aa1c4df017e3a4a04fc25b013d43d674a90ff098e43d2aa0c6bb0c3954fe0ee9010a7bf04f49ef553d8a9a04caa9dc14d066204c2a9cc02b08a112ee25d80b68213042c0845535810a54d2a95c29f2a5554de03d8077037d54d606680a8aa6709dc33c4445898a1112a98c86700c554be24e80a8aa5b1b04278552b8c1a082aa94c53d0ad14a8e23a81592545549e04380d524125432a92c02301890a460ac8572850f0a1c3348290aa47120c2b947f582561fd422354218052085410b82e5284154862fb8644aa3f056c1b3551d88fa10daa8dc0db0189186e0f9861b03ed54660ad9517890615baa8ac47708a1544e43884470a4604da9c8c2d92721544620784710865543e23d856aaa1b035425080a8aa17021c054444588be1112a84c2470101541e0ac80db037d5416a038132aa070cec1a18722aa0303ec099432986660ca439154ff848245d2a7ec74d0f3553ee1238368a7e701249f954f9802a007404054f78026006c04054f586120bf439153d98fa64f62a79c07500f215ca922c47f248953c62088434a9df0bf40fb430b848e191217fc12105fe0c2c39140918122024c33c54ed88fe053c29e856aa9d717dc21a4fdb88fa3f6aa35c23528d51f2e01987ca8157021425080aaa9d30e641e488f09ef71d041e983551ef6472a5fcc4130871203e056880f17f1539e07982f3022553962fa9198a9c7053c29e8132a9c3205c10454df80f201dc21b94dd805a07daa6dc547020e04caa6cc1032365535e22b845900f2535601380c4a9a7091c11f85fca5e311c4978515381d6454aa68c03708ce467aa66c47927a552de39a873303ed52ae04a91d88c5719cc31554a3809a013c9e454518a0251428c0d49d1a6e35dc17a8cde8c570a3ca5c828c8a331b0c694431999b20514695400f8d421c341e087790ce617742f082630b2e10e4007862b1a4a0c640cd828d19621f9c69486e509e10c661e0862b1a3a003c350870d0b2a165c3bc8cd90a320c6417582f505e23444a3a8d188a3317742f084391a4a19cc2ef826302be062c1468cb10552530469787e71a521b9428c47e78942035405743198c5633642ee86a10e1a0f042cb85e1087234943bc86730bbe342c0d080f301620c64697863f0dbe530469482891a2a11948c0824101ae344c32280470446120c695814529550c6631583c1034202c42ee86a10b2e178421c8673297a1d9438e871f06321f9c08691d919a701ac03385728fcf15a438f85df0bc61c34026814f19a614f48ec85731a4e34b4097807f08fe0d9c10c8d290626344c262860d16890c666858cd91a4a347438e871f0bba1c341318d2b29160c643f38855075a0db469089c723b20434a518d11062e17a45a754a384fa34541ff8d1928fb08fc7a7462b8d421c341e086730e3e065c0c9828f051a52e407391690625003e350870d0782165c33994bd0ef217742ef82630eca1f543ec87e310aa52dca66828f051a08f4a6094b9001e060c315400f85d653342ee85e108721c7c2ef870d1a3a34946588d0b1a5e0eb40c4846919b20c4ca518095198e0334a3e8119001e522c250815b0ae611fc694547d827a33bc7a7947ca9475344089813d294633baa68c0ef01e247640268ceea99b062c0cb8d0aa96f1f543f186a107821d94a6681970162066c68e8cd901e652dc68c94cf85e2050c08954b782be19cca5e94cf28ea52dc14454cf99b203cc68e87d910aa1f543f1871f0e1a098c175831703da0eb4089836d027a34847a78ceea99b53340af86a1078219cc1468cb10c574edc31554cd82be1a841e0867301420a3c14694b90c560c1c9db81a08c571a8433983c1051a0a3ca5c85dd0e1a1de411e871f259a165c2f08439297a0c4ca0a8193023e346468e83f91a4218ac94880dd059246463d083f48c5719cc146828f047a01ac032857323220b22007c0af0faa1f8c4348113000a003c48c84290c563012a65c15b299311fc2b94519a99217742ef94a1191631ec6018c8f0a321a9c245857f0942128c2ad54c98bbe52842128c07298f18a460254c58bba2d8aa5bc71d0e3e090c1b48067029a04348ec54b5a96a36c42328dc0a4df52dc9378d46a9870bd45fc54c18dc218fa8c0c673297a1c7438f85dd0bbe178c386804f230208648cc91d906260cd408654bf8fca0452a5ec03d00720a3aa5dc087014d52e62ee85e32785527e0aa857299a3035c0678cd0a3231b8415e86e523212d9ea4f8b66a93b527467182ef19b5527617882f31a7546462f185df042e19c42ee8d191a5634946978d292322344c0a380370466011ca4e8a3303ee32c426182eb01aa12848cf8c0515a220fc1018358a93b347468c871f0bba1c34688831105de5272981c36126060d9aa5bc22d044e34caa5ac46d08d236aa8a8c1c322a152c6a5887c4a9671f243e287d527b31f849ec54b18fc20462a57c4bf087152b606e82c8a95700cc94e5485860e51d26aec6c32909352e6a58d6f044635726a5c231044e352aa54cd2b1a5a172469454a782b611d42b94ce799ce14a466b54a580fa01fc1b454a3809a040c8ec54a18bba177c62a8c51989a18a4628549f8c522daaa4ec5e916c5526e2ee85df048e191403e8368a8eb17742f19474996f35f46bd84a1196d52662f48d24a92f0534a4ac7130e3a177c2f084530ab1524e2418644a923) (q (ReplayFast.packedGroup 6 0x592e0b283cb1515220e1278882ac73175cb1c564987960dcab23d14d271d59161e581652bf2590e3d18a8aac83136caa7514f8eb60b5493a8747229d0dde1e4825106ed10c639b8430a6830f1c9a0558987965622b1fc50d0e4558f61e58376a9a748948a6915aa5830eec39b932113d607c49c092c129a611f414380b3231d58ee172802e8c471d4431155c38d56136c3625581ab0257e29abc6412be9477630f95c30c49238e35691a5116a238c9ab91dcac731d0c47e535783fa4d5aad6c2dd2b5958de35f87490c3d58d63ad88ad116623f4282865b06f539368028e4d03623beaad6c2572b5958ae209962aa33b0ad48ce5633856a1012b18c84d116258beb008c3aac5b00f401c8286ab1314040b2848b2b124472b14d3f72c5217f29c8d32113d64e442099628ac574c844f5962988fa10cab13c02b02f558960c4831295930f2c1ea8ac8a7031cdc9c051798d2a45e2b11c14d29f558863a79266a24b222489292ccac3f02fc2db8e6eac3b062c146561b80f601d416056118baa5842b0cc0e3016d585e0c2828eac2b3ed47a381a71dd1584e9a9960123d62092b08c6892b71583e12182c0ac1b079c147560b9dee06c472456099c863bb40d88fd2ac0f040ca9d44118822126ab02cfc31dd606c47204e1f9d3e3acc0d88e1eac0737f46e981b11bc14c1e1d79306ac0314042db848d0b0148ce3559232abff01dc03a8366abfb2dbc1aa8ba2abf751748f28392864f175c3a28203064d57e628095f8a54323248ea92a0abf3122c2bf55f7aa7604c408f8312abeb090c1b355f388f610da363c6ad0d8d57c6ae495d3086557be2088432abdb0fdc1c755db8bfa1804238840f0d3610ca84ed09d2bb62a6aaf5cb7106aa2e92af4c051089e00baa9fc3a52a7d579e11c8216abcb18a464e48c1918223aaaf1c14f0265427615a82ab161d3c5e8528f170a5a4272af0c5010afd51a6a8885fb08ee51a2aefc0eb0595577620c8516abb70ac451855d9a8d6185c2fe55d78c8e17f2a34d4690c8e17eaaeac56f029e056c1a355d3ab9201fc23e81f30bf95746a1b866f2221573e1e883d5157d57361ea8b10a25717f48958602ab9751748f28394ab93180ca3481f2ab8f0f642dc920eab8b47d447555c388ee1922ae0c6970dd95076384941ca60b095c98255bf8c4e1b1aaded2c30192025c1c955bba44604dc0a48312ab731ae4155824d0cbd05e6249869502f156de3a08b8a8bdb1a1439385eca3d31c8416f91e90b21552e356954aab6b084c0e851cf8926473aad9c03d00e200ec0378367061d4cce2459333261956c69818310ab5f00b420b958cab5b079c0e855ab85b64b32acdd59b0ed1197e246865f26a556a634b95a784b20a22ad2c69311b21c243bc55a3848e1922ad0c3a505560934942559fa6d619bcac5559d873a094493f959ba4be46daaccc39d0ed2242c8a683cd0e8246dc32b92f6ab2f0964a1b48df8b72059490787810cae195437e88dea4330ac490c559585c20e4a9e1c6a328ca4f0c14652c589164b12887c6a104b2443a410c3ab049a0ab489a92851042245a97bd2f723954e6ea08925f273518463148610a8470b441cf9422824f0114093557185c255c23ddc7630f754ee63b193b882f31d8c0bc480f8442203a17fc15305fd4c5e2d39316a52b1d8c94a529980a24a629cac3bb272913a623284e8a6331ca498c554d8cfe5532aa5c67f2a9554ae113952aa84347dca1053fb848e4feaa25c5ad289531ce3b28c72a3731cb48dc4903846a240aac6c6bf2b1955be0a0956ea35b01348d654e78286539a9c8c5dd272102ae06880aaa9870884a61540984565022192c59b0649564e2d788cca69316b49a4440d8bb210320e2c5db03891f362ed87ccaaf7038cabd552184825482ab2c2412ac944c62409130a7b709049ed54ef847e53baa80c1492a0153ae23e94ea8c57198c31553fd82a64ff2307c6b10c1d50ce3489432a79f11cc9e742d3876e0b4a060c0cd018128ce11e8a32a447053491151558b7a455246cc6bd11b123ce3a688f2861b010c1864cd588e23352ac8c47b291144363a4910ca6431cdc990558f88e64a2a94fc1c7253d466e238919aa31700f48c5558d8e924b7a86fc3a70562437c9f3558b87da50daaafc2df2abd21fe24a887f02da0e4aac4c84d116215faac3c7a122ad56160af92cca68716dc9a154678a0a245c3b544318c7a10c29cac73703e2236ca33825b04ae00bc16f811d062d0ef61de9394ab07544430e55818f460de2abfc64b0ca24f12abec7510c49258e1218962aaf708f413e82caaaf308f40f9557789021b8c41bc2450c910c9e47d8837064d55d61979196aae711ac06b87b4aae34b34160552188fa5482274c0d5094210b427480aeaadf14a407b812aaadb01140a087c8a6db07cc9b681f4aad701fc03c82c083c3070c0f0556981be4ad29c6c47d2719559e121880b06cd55962fb81f6884f051c3e44007806e21a43e48007084d558e330866f051112ee07284baa2a709148a95561813a026c33c51318dc644c2aafc2dd005d557601681f4aab7103ca66417782ee00baaacc68b091612928d6c14b2359555e3a5903aa6231d8c9885555a59a45fcaa9c17102da4762aa8c0dd0185553e24484a4aa9b0ad489491d10d91552e15886c6aa9311cc229554783d20742aa2c9131192) (ReplayFast.packedGroup 6 0x192c96e550989025422bc7d23526195e36167873111f55e2e2d0920f120e2472bc4d2350ed95e1e24996faaf0b1bac37786930f4d07360e68214a2a308848a8578388f600fc02580dd12c55e067f690030a363adabbfc2e90729045e0a280f3022d5df61d290928de30e94378508d8b924232401c7592566141c401577b8bda49549865779916a212abbbc0f10f9559ceb399274aeeb122c4635773a38e51ac30f48df87c6237a103c221040d5cae2ee972aa2f31d848bc47078b421c1ab67c6912d9d379e3968de6a31b1cb48c655b585c656d29d2c689274956963d095a4a21f0edc88754ef839653ba9f8c35327e1478e3b191e2aee301dc324576f8d2a1ba2bb6c88726915dae3439760ae671d3cb99576994b60ef459957678e125002bb2c47f09e55ad63a496b4abb74a7caed57638d325a9abb0c4252a9d5d7e31a85fe91cb1224472554f89b2553a92fd25f24f55d7635584df0d89238624488e089a71afc30f96b503fa10f415384d32eb71dfc415546f816a0a1a29dc75f0e961c8c2ae853b029e51babacc41d0c4e4ae2babc8472eab09441b952338d0248ca975c39d25d61daaba9c39905ed5d4612b8214ae9f103c21a53a3908e47ac9d1574dabfe45a2ba5c4d70dd55d26380926cae8f137c364574589c61a0436456cf8d765b3a9d1d3a30b0159c63459670ae871754343875b0d6e09444634b3189c62cc2b3fc6bb2cfd4c8e0948c64877b1a841de48df915644cc46f4117a646045aba0c5a124d9081e0e1820703c555fe380857e87bb0b541ee957eae7f199c33686e884ff09cc13f86788c431aec310444d8c721d3c35d844d0c39510612c9440826b052409a5703ae0648dab9cc25905811936280864cae434b0c2c38e9a86f70b541bd56e3803a5ce2486c105027123f634b86e88ecf24341b946538d765c82326c8fd0c9a194cb718766ae7b095cab2573babd21892b9cc06702415cde2eb86b32375576638495d8acff1a4431a967eae6b15cc2ac567facfe1882b99c6930e66560ab98d40702715c863489720ae5f1204279536784a25c7a47ec75511f623f448e891126cd5cb639a83b326e55cae2ef863f1ba15ca63d088f2a78b0f8435b825127895c9e2868c60ae4b453446257238e6a0efc3bc57218c6a1ba2b8fc6b9091247d2b36c48d2cd95c76337828cae371a442fd57198e4258ec24b8590a6cf4d9c3b35717885e106a0b9c17309321642b8ac69705195c4e8f59235263a5782a53c557294e1572b88d1a103410e8e1d18ae8a8cf0e84a33570fa3524e12aebc1f32ba6575a9cdc3df27355c36170970b82ea4b32b1dc2e32c755c261f990aeae0f50ac21d84790dd55c1633b8497093252f401757038cda5beab80c74b0e455b561f796d4a78f1a3c9e356ffabfe2fcc27956fd8f5a1e5ab7ac18d0b211e6e3cd96f50f3d5bee28685bf0b215be688b881aadef00f401d8316a78f1ad424493c6ad17489cb4554498e965122b7ac6bd0f595bce0918556add30f5cb7456f18e2e1e7a9d8c2ab2761560e35d9582a3e7175c359820323e5560e31a95830bf54e2e0b285b9271615eaa1ac687084a122c35e86932802166c91888af11924754a1a918caddf50ac21d84790dcd50d63139434addb22c491856eb85b605d4af655998b6a4462abfd57f2b31472634191c8add31adc8e556e78ea2499ab72c235042d5b8ea0b890aadc348d43b548ff874a23faa33d46711e15b7e86290b50a363b3a97bc68d07524bdab6ec47d29114bee2dc92faadb711ec2b956d98aae15542878452adaf05d49bb56d58e9616fc3cd53ed80f24fb2953d2a715f55b4e9138402a46f16fc91b56d18e9a1e62b67c6350dd55b363d19384ad97057c9c2568b87525a2ab64d6010b6e22cc400915cad8f0eec16d82592aaa236c0f3887ead8b11e421d56c3a44a5ab2b60c3b72b2d494e2cf9252a5bf57a496f56bf876e4c4ab5ec1092ac205eab5dc3b92d730964ac556b785b2047c1ae8312ad6b1afc30e53a18b4650ec45c91eb27411b1e15886c6a17b1ddc85e56b388f610ea472c8e52a9d5ac645a88bcad5f1ccc34c8602ab13093c1cd9588ad530ac4b5456ad82ca57e2b55d69d27095aa635686c8ad4f00fc01e8602ad4b0f4420356a38bba4c4416d850f0f7658a40b881eb25255a863a58552ad3f0f44201569da44a22dca1d569b81b6030ab4cc2872d2f066c18751b98a0246e2b4ad4a525a15a4e04e928f02f5156e15886ad0ab55a46b0283d10f1e3eeab47c065005d5a36097851102195a2e1e79334ad131d4c94a568780a24a4c2a8810cad0b0fdc9d75683829a20a2b40c2e12c3b1a5c12c83b52c3a4b32960c9eb0dc24b02b3fd5110bf52b5653082ab15a959f68f4967b8ce21c8a8f4c2dd23d159e6aaf8722ac7313fcb1c465b8cb61c0c1b95667873a599a964c2db259159de23687c8aceb0fdc9835673a4be44a2b38c489118d59be1ce872924b61daab36c6b9118d59ae02780510c4959a61588404accf1da4a69890aaccb4e546035663a5522bee2db9118950b2a141558afa8953122c254566182ea56aab2fc3d526a559760af95aaacb7071c1a65659838e085ab2bc3ed260d595633f940c964f25ec5939395179d594e33f8766aca31a742ff564f81e6044ab26c033006e148234dc69b0bfd2f8617083ed17c2516aae8c3ed2ba1))))) (q (q (q (ReplayFast.packedGroup 6 0x140c34287252ccd123e128966c861302ec281848f061114c62bd8705267d123e92d930c861330545dc80bb0a06168c28082d714da56ac986815f28510b5e9da8ade837b58d42c040bb8e6a0b5c5f18b11061206f46528c5b017631d435a85a907da2e8c3a381290ada229440081bb017e30ea05dc73505ae2f8c05d81bd2f4a329216bc735162209443ad80bb18b6140c2ea8c3b0d72164c60680f9884a1a1c35740bb8e6a321405d8be302ca2c4462d96c9187502ee39a8c8518b602ec07c9253187503e639a8c8516220c2462d855f1876168c3878709017e2bec45788b3110e200497140bb8e6a2c44184865f037a329462d8a0f14161b04281872518ea1ad41f68ba302521d1c2d985010eb217542b085312372227c45284a723d6225447d880111762bec9c288e911c603e416b81bb0b9a058c24784230f5e02ec44684ea8d6b31d45888c5b260e2a742b482ab0ac241b2319c07923850c2639a95cc837b1cd458883eb0e6a06f494d8a9c837b1cd45888c3b017e197c39285030d82282c5078c5b0d6a30c464285b90c66303434a86ff17c61adc388870904b256ac1d7815f2c02584c45788b311620aa48d2880112420a2415381bd22aa0c240fe8123069a2e8a94dc735187630c46428b110eae58442814c318a061cd42c98c0d0d0e316c2128b110d6e1ad43ab85d50d5e30ea37fc7351622316c6188c850b72059494d939f0dfe58c447c529b8e6a316c48e91eb2c5d30c62c98735181a1cd42818b11186230ea471c4ff11c530c624485bd2e86247c9cc48e58a021094290483981e204f441c48e38ac21472357c4d911c918ce24585010d0e10943ab85d52f2648c48dc88af115a23248ea88c7112e463425584a50d5e1484116846d01aa051431946b58e6a1ad454e824d16211ad639a8b110e6a09445f195ab02be316c35a8c850a0219742dc8581116224849cc46b58e6a1ad45f183b10e6a1ad45f1871104964bca35ac73504a22c4232fc65f0a061cd44718c5b18aa1a1460a86b511d6445c99548e391c616bc32f48e38e6a238c618865f0a0630ec26f867d2656247c45a96a9162149662b08c7491c7140c986865f18621aa4485911711c6483a8a1d39915f9439e33e842521ce4b6a619d39915bd30c62818735193e1a1432f940d1216445c61a905311c70f6432f48df8d52483a32fc5030e6a1c2446f8c310cbe1a148a18c15186a164c61487ad261a244c48588b5244a49645dc8adf07aa1ab490c8c330d7e238c97f8a6d0b365b2cad5527b899e29d2298c5a30a61450e281865f0d0a1c9493d8c5522864a9c63f527b8cbe1c94a25522b8a02514a8ebc59318fd197e39a9143190a197c2468c3aa287164c618465f8e6a316c2818c9f0cfa1754588929b0cbe137c61d465f8d5a140461d83d50eb216dcadc865f26862a74128888517c647acad5815f0b0130c639a8c3116221cd461885031876327c62d8c0d084a19f49a4888510fa5902618cc31182a16b48a151d1a3a24aaa8a1cbf5182a122462a84db0d56140c57580bf09a25e3c44251078f7e4522873d1d72c8130c69158c3111be140c39b87350b324c3448a87bf12264754464868509e2439c5f785ad09be441c8a185bf17f5439e21284e3231a5d8487386270c523354b5a8c329863140c3428c071862244c8ea9761186948ae39a87ac98634c3428148df8a06317439a8ca518622f9446f8c87194219f4bcf815f2b562a7c9da8b1291bf164c62e8503181e109439a8ca5194219f496d891323aa237a8f3d70f281932468c692550ed130c639a8ca51942140c1ce83cb24fe245c42f96691625237eb208c3c8d6b2bac60a865b89be5aa2281c7371606324439b8503276a2a32281c8df12161cdc28186b517323244649965717b22c0c1ce914d04a20f2432d8c31223a31ea618c7550b26300c345971f1861237e39b850319261ad45cc8c910e4a44a4bd08a8d073a595c5ec45038e6e313464887250e22140c5ec8b030d6e0f5c8f3891d246a44a4546970b2f1631ea281c73719221c941ce83cd11be31ec2818b02a3cf4cac61845038a061a2c2c98c0293db1d0497d46b58e6e27a44f68c4d19221c94388870f0e1249ec35a83a9151a4c1cad5970b078a057c63d97a32e26300c3fe88b9123a1a8cb6395930b4650ec64981b714ea157c3ca81230aae31b235ac73716061cdc6488c4d24f61ad4bd0890b244a245c42f97ad0d7a27a44f6870d0e160f3c9158405151a0aa412c83af2b561a5c982867902be121c8f395e118f55eb66478b03079e59a235ac737189a324464986b52397242c9cb46b58e820f4c39b911723961ad4618527b8e6e32445ec839d2f42242c8a6927b16055a2eb459128af570ea489482ab07aa48a2bd4c85f08095e9e23b82410c91240648a8900a5d30e7497457a58b7e5e728eed29f03da4772bd1d5f923524b6a26ac8af110e1352bd0cc910e4a1daabcfd40d0b465c3abcec7110e1e0ec40ba83930cee164298ac5af262941b67ef906d2f37586c3db57998b7e15a2bb6d76d1179324639b873519215e5e48988b52a955e563148c90a90f136424492e68c67521c319531587b24c52bc9d2312862379a53ac5a914e945262d69148a4670ac491957918e56512a3dcc7270f714d6607382caa5bb304c9ef51d1a3a25aa28edd21b23b64d6490788b10de6) (ReplayFast.packedGroup 6 0xfa41f58abc8947168c2d78c8684f309e454b853118fe165497143a382ea222213cc27917be14c463f970d0a6231fc2ca8c9f0f5a2e7413c8bdf04b214c463f817525920ed450742798946315464f83a31216445c13c8ca1105a09e49538ca08747280c50085cd272e4b6c1d18c8f0742301c54b939516d5128e298859518fd0a9eb7d866d289109e613c853118fe16543d6427996160f7c128875b0a6231fc3b0852f192e177c3a486bf25fe48dc2cd8c350d7202fc3078c0709e2122426c88872502134c6478885111618dc3e082a703fa18948aa92f108a2009c0648ccf1d120d8c251867b0d161a3c6ea8679193e2a5c13c91568c1f14c48eb452f87be09443028c35017e184c0fe877f18e214bc451876f0c1e15a45808e9729ae44523bfc53118fe30d42d685bf246e1dfc3368c0709e25bec26c92c31d2114be61a85ad18e21d0c2218c55160214ba3bfc53118fe30d42d6929a8c2714c463f8c35017e16b435982a7104e20ac467877f0c264d246388c0725375c84bc3525b829a31aa416c3cd24b514c62d18c550a62165c6039231244a22dc2cb882c958b53a442295a0905b301c8a48c348a6314c42cf8c348a634b8c54b8ac516d6327c1d3882d2536242c48b922510be14c412c83b52b1630b45ce52e3a5c6327a298c53117bd20b665083d910592b1664f8ac5152e4b8e9da8b0a905b328492d882d25352b16971815f2b562b12971cc9f25c64bcc2be88b1122a503462a52f3891a30d2971ca0314021a1434592e2941f2dac1b083a7141d4b8eb328c8ea54f16f461a529ba69e1daa92dd0531869494e23984548ecf0b4439587668c271d0c309522781761d8433884992cf1486e3b0967b0b2147f605d87610a1a16fc3a5967d2df547e626d91d0a3e7084cabe51cf8baa1a148f8927ea387177c2ee8644a2bb1a1c3938768a2b31a4cb91430991622484459850506114556312861f082a54521b2c24706c9454605d929f042a08e41885147848207d289ec3552d151bce35b92470e1621643799416a2370c4486fc239260541b605d8317062608fc9984c91849a0aac8f94c33a44a445c2be857b0caa1bf43c24c3184d232c2309c6b10c2530b61e8914694eb247c0e988c91bcd283e1aa909294170f3c86f408f811e00ba4eec7612c7d265e1cd837293271b043d5491b8ac231da47dc0bb007a00ec18a48f98176505408e93bf2289238e90091fc91c31894bd3861e914b18d48fc95db0c3d03e62ea80f8913f1af41f794489137011c8a8448f8eb6123a44ac3d52b7114c60b28530911b0eeca3745818f1e3cfa247c5b702ca1234247884b115e160447c47b987be16b43dc48878baa1a1c47092808b031c142c047b982ca12348ae87fd23d6211c2c0870522b11cd61c4945c8e1744a4913924689ab02fc57d85b709a915b6343856d23191bfe3ad936684c3072413046b587ea0d2a32fc19f0985140e83985e920350dde2d68c2c85af109496d889b2631099613880d304dd02ee16b80bb0a06099493f890b222e195c05d850304ca49fc485911726562b7a184c3cd06110b5e05d82650a061a141d4865f0d6a0b5c543913d14d90b5e05d82652b56057c16b8c470b42486c1bb42d7817609942818685281a242c88b837705ad1ad605d82650a061a14388970b2dae5e7453b8a2d078a166ca0686b70d5f20b4907465f81760e7413285030d0a2f0ca06890b222e2b1c32bc3d70d6e16bc907426584ca140c05d868518ba195c489890b23aa489461e976115f6303c2c98c868caf099405d8c5d0a061736342940c8adb50bcbb0451f8ac2147a26ed12111624eaa1bbc5b9265630ca184d20f0f02195c9b142d7a65630a2132c30904ca311c05d850305ae0e7493f89150f7e164c5fa91491829099605d850305ae0e7493f891323aa0c24342837704ca2ffcbb08c2884cb02ec28182d706120ddc4ee89e10cbe1af417587250d2a30a41e5839d24fe245c42f8403080a08bc15489150f7e242c8a68913119216b42e892e909ae137427085650dd61f148cf8627101220fc2f6835904ca46da1bbc2d7079602ec1ce850324fe245c42f84050552242c8a6891323aa197c35e82eb0e4a1c34385856d0d5e057c1bb963d2636092c51691790d2e19e42e68ad08d5f0f2c1ce927f122e217c2018405045e0aa448a87bf1226475446486bd0d0a5e1cb7d86670b9a264c4cb8bef0b5a174497484d709ba13842b286eb0f8a467c3138809107e17b4132959b06b1173624386670d0a109464884a50c4e5d2a2b6c2d701760e74281927f122a1efc53a891323aa1a142c98bfb2ec2307a16bc56d17720c246148175017656ac16b8a6c8adb15b4184850301761a14986891323aa5d842e68bd30b262eb22e6c50301761a14986891323aa5d8448a87bf12161fec18485cd0d5e16b453a83d5017e4ed40dc815f2b562a1cbc38a808d5f1c3c3848bff0b5a29d41ea80bf0b9e2fec0dd855f0b7e5bca2e6cad10cbe1a5405d8503261a24543df83090d7a29d457e870f0e1a2bd42df891b289115b6184865f0d7a140c05d870d188e2f0c57585ad0d0a4ed43dc8a7709b2473c5fa43098a0602ec34287550baa0c24246856d0b9a1abc5e1859f261a244c485911b244a29dcb2e857c8d5f0c2405d85030d0a1c9495345cd8612140c05d86850e4a4a9c575456d8176)) (q (ReplayFast.packedGroup 6 0x258e2ee85e300ee03940fa8c38926f48d493f470b8f4e1c2c4b18dd08e17262449b870b16d617742ef82470c8a33b424189f12982066c63f8c5e93e3091c50189f096170e645f34989926e1c2c4b18b6b13122c2a6d2c3a7073a2cba4c4c5dd0bbe2624123949b0c8a280c9a6806b1b4a4a6c4f8c66b0cc645024c4c66b0cc6262412189f09313054c339871f269a0da46cc839d1b4a26240c283929b4b00e4339871f28e20e4c94080b1023a4762676c5dd0bbe091c8d44b0b9616258c3d38dd096db19ac338871f0cc62cbc4b6955514892c2e49b819f0e1624dc5b582470cd61c7c2ee86630bc61c34a4d8a03062e28cc8a049378e1619cc2ee86630bbe178c49b8b0b06b633b418381f506060a346d2952116d936966d2870b126e2c2c676830312c636641ce8be496db17742ef8b6d0c89369649b8ced12c6177c5f38b1507923694a90914a9b4b0fd46d2514b926e178c2ee870b16160d6c67681f516d60c0c3318673051a0d7450e8dd5060e177c5b6ca032982120c5b64ced8e1624dc585835b12c619c42ee86630bbe33b48a5934d23ae1914501847d09864a9c5508be718220e6c6c8ccbb1b1612846c852a78ce2198c26185dd0bbe4a0469d8cbb1b1636442508a6104d2358c94dd4c11b394a061ce83a914a9475e6618d471b3209b4550839d14a9452e385896322961e9c2ef870d23ae4fec6e851d78bba177c23d830b1ba1452e49b870b16160d6c4b185dd0bbe452c3d38dd1235311f4322514b8f4e24dc585870b06b6258c5b68a031ba12db633886630986370c6628db318fe2db2676c937161619cc33183bb051d31fea468cec96171c2c4b18b6b0e2619cc38f866328ea526c585828b18fe20a40a683f506a12c2e1e18b0b07ca36628a0c7a70dd92db62508bf6926f24dc131870b0ce61c7c5b6839302da05c48a0914b2c1e32c468e826b1a29452e0b68171228245a438551418bc61784036968e96db1c2c339871f16da06041ca833122d201b4032914a96db1c2c1d88963235124de38589630ce61c7c5b683b5076224dc49a9141072a0cc48a591a9a93634ba8a5c7130e3a1c7c38c870d03224a5c6dcc0db22d12db66dc871f0ce62db26dcc71f0ce60e4c38589630cc634bc6dc828f228324dc49a95529b7317742ef803d2aa601ac1854b018532344a385c70b22822b740cf8b010e1645048a586730cc60a2c6dc8c31986234526dcc71f0e1a0c546dc8a44a297067456e4c31986234428a0c70b12c62dac69786e11a6130de11b91f68e17177c2f18c3728e61c2a585c5dd15422c2c5b9470b986e039c58094a312c62dac389866b0ce219cc38f866306921c2c8a083f5058252f4aaa514181ce060489ed57107e91c2e1e286730e3e177403882bd048a0fd4aa9839325920644a3f8a4516ca2dcc55887270e15445611d821699430e541e14c378f4e2dac389866b0e3e198c37680e9186e0d3462ac14b037d30de33585dd0cc6177c37686e9090208ec3224b0b97ce30dc62a4b0196d62c04a5c948f19412c0601e94a30e2619ac338871f0bba198c2f18b01047a07d48fb8b0b06912c0638f870d222a0c4c4b186730bba198c2f1913d1602451a89ecd811ade0ffc6cc511596d619ac2ee86630bc62a6c1dd914713e137562ee85e3007a08f48a581f49b07177c2f0854108a934ce69985e91aa935c62c385c492c7258c6b88c8f0f4e360c0a58d309b071edc6984d7196d6189c650c6630cd627c24b1c6270cc62dac335896313e31e9c3744963994a1e9c4b18a1716d6189c331866b0dce03ac1218673194236741d3839d13e22dc4198937d17c9328654d8d490bd236cc4f9c479291127c66848b6b0c4e198c33586e70e261c7438f870d072e0e9c5b8835d2dee020423f84731b9215646de8529123631124b1cb6b0c4e198c33587a70dce090c2ee85df0bc632344b18dbd0c1a085c6af49638bba27cc4f880eb04861c4c38f87190bbe1c34239912712c6525c94c4c978bba27cc4f8866b0ce21c7c331839d2aaa2f6a64ad5530725323e2ef85e328e64f22401d4991a211d0e3a1880298ff19cc331828b057a47da638d5e5192931561cf8d3a9873351c1348cc2986f32540ee8aa0986b0b441d082f696d71eac5b54c0799ba146c6b34b6b8bba177c31f8b6b04f12f7e6a48d7104d233125cecd491b060bcc6764b6d83060e4a5b5c5df1ba22d1c3148c9a968f17746494b0f8e3e1c3418a8d491b0633b41798b70961755541fa4b01851a063c56ecd1d1a320ffc68a4a9b8bba178c13d8a97847a07d228ccd2f0a323452535c7771a75283e08194aa941353cc23f84f8940712048e14a018cd219bc37449ab81765bdc9b948cfa3524e5a451c02d0426114a443c2ab056a251a442d63b2281191e878904d0c1a191c882482d8e9614343bf48278d7e1d24b35456f80ce01ac2b74637a00a18347f94531807a53fa297c5310a5e16bc2ca8ca28a5f14bc29886368eff0134028855c8edf26ac4d4802e8c6f16bc0ba859b140e2824ae583c52bf6517496483b516da2a6c89a8913234a2c3c84e824d26a630e2309c75305c61c8a298c52f0a6216b41f68b9d0b362b744d589a90e6a05d42ca95fb259230dc1da8b4714d61cac89e45318a5e14c40ba82a68c1f17247ee45318b5a16a460e452f8b5a2eda269c0fb26c10fae098973487d3) (q (ReplayFast.packedGroup 6 0x37c94c8c8d0f8934fe0df8d2499f74edc6924cf3808e089c3e24c9781ce325c1908c5519f9325e0fe8c970f6e34f41a9871f0e1a05440a58ce5062a4f241798b1e992f089402385dd0bc608f451994b9197a0bac1ac883f192e36ca665c0d5019a36ac666804b22a5325e01880e705921b843728dab296a03548cf4c8d9b56117c6d44b6d88b6325c2318b699b0636a2597c71f0e1a2a6c18994b8960f03c494e4ab18bba177ca608db294ab06546c54a31832e32f24fed2991b5125de1e98ab2886b18a413c42a385460f4421a8ac107aa0a8e21a82a31749258e2ef85e3046e086249bc1590f6d20964bb8d1887e333bc0d18cc6812b00ec2f185e1012a03f401742a3854624dc1f889fd076228c42ee8b0712c6178c0fc8825156127f61f883b5126d0fc615189fd162a17745838727086a24dc4b183f1159635e41aa8ab12ce60eec51849fd926e0efc4b189fd1af224dc21a92d693fb10d4af5496d8bbe178c11d8218926f25b46c389631aee27f452a893720162eba49bc43512c624dc6bb89fd12d62eba49bc71f1aee177c386893694ab10d41f949fd809a013c67d496d92c617744fe8a55003a019c901896d0242460252ac9fd16d2003c52a896b148a0e6c5d78b2e94ab0e941cc8935175e29525b4cb6914322dcc1cc8baf17cd2da61d38b6c952b33cc683860d19fd27f638f82a30ce627f41c98a95073a2b2a54ac9630e3e1c341898311152a003c61c819315b92a561518b1493fb1c344b1871f2c4925dea408d12926f0c44189916709a633ea151c4350bbe178c10e82a307e2354c1019141126e361c1ce839b193a003c54a49378bbe178c21a821d05460fc46a9820312c635e41aa8b69126e0efc64e49378bbe10d42f1821d05460fc46a985dd04063234ace9140854719cc38f8ccb12ee0e4c54d82a30406177c2ee8c8d0e3e19cc1c9896307624b345b48a95104b0d540ee8d3685471c7c339897707260e5c66582a90bbe178c21a821d12c617746a6835507720ec49668a4516d22d945b9824d0d660a8c49b882492ef177c2f18435043a34fc21a85df12ee080c4fe9552999710d46a8914b07ee34846b2945f0532332a8a5c4350ce61c7c1fb83949aa3177c2f18435043a34fa67dccfb064235428a0cbdd04062b2a6dad1411b69351e6a38d2692c7258c21a8bf3291145066e0860d1ab1351e689860d1a5d350e24e843899db33b46e84d3f87ee354a5b5c6850e4e5514986496392c610d469f8b6a992f11a42378dac96d72dac64b87a69a7f0c141b04cdb8bbe17842294c978eee258a5b5cc5d1a8e31fa5a3cda90bd234fa4b1cb4716d610d43358663192e258c8a04b6d92d60ea41ce8b6c94d7350c28d8cda92c710d438f85dd0bc61c341b087a7001e4f043d3843506c2054c183819b2bea29ac4b151418dd257d40a98c7f18b9325e0ad8435192d351e0ad8b4716d610d433586632bea1ba2676cd5f0c1a36f2661c15b192f0d9c03f857298e3003c3d3497792ee27fc1018950968f178c2ee8b47047e07d40078b6b18e21e946e84c718bc617745a3823f03ea003ca3a8303007a177c13c87a918e236741ce8c970c5227fc5d78bdc98e317742ef8c70968f1eac5a34c95a9163362604cdd11b6617a46a44c07900634ba5a3cb6b1ba236cc6a485e9168d2f6e6038d6c975f19cc38f8c9496d7177c21a82470bba3024322470ba74a5c94a1144358e16198c38684350ef22a3e0cc8d3093e3120ca91807b238510d62f0843517b6330c2ee8b6b0dbe5474385800f0bc6451c339871f0eee165c6768193031234741c98a8f175e351c0cd89f09a8f29ec1cd8bc6975f29841cd8bae93e310944f88d6704ce2a7a676c71f0e1a0c5ca4d918116e1330e6b7870b19860aac5894cc3801e2a7a5edc4350e16003c5b58c3917b61b8454f8d470bba330c64981dd16e1330e6a3871f0e1a0efc6cc831704da066c6614bdb8e16165c5ed4cb7890626225edc5e10bba10e46d98c5d168e10946074b0f848e280a4c4c245238510d63858989086a065c0078c390e3e1c340cf819b062e2dc468e83a5153d10d6385800f131230e421a8b6b0cc61c345ed86e50ef20674b078b0e97b71c2c2ee85e117b6165c21c4bdb8ce2198c2618c0f0e16003c4c48435196e0b02547ca8f07362f6a65bcb6b0c4e198c33586e70e16003c4c48c390486323c65b871f0e1a1ddc1888b712342527261cc5dd0bc62a5a4c4c70b16d6189c331866b0dd22d1c4c4877714d7003c54f85dd0bc2165c6078c5d087210946b38cbd04d6362a4c4c6630cd6189c5b586eb168e17742f084bd181e065c62e8439084a34924b1c00f0bba2a3c4b18d35196609ac5354963801e17745478963196a099c3bb8cba92c709a413687771ac510d6385800f16d619ac2ee86630bbe178c03c807703ea19144b189890dd6039427780e9086a30c454744358bba178403c84350bc6003c03b81f51005262603c85df0bba01dc32285e30e16003c0fa8b6b0cd619c433180e301d61b9c4c48a9f29125184607877713e217a465e826d1b1527c66a08cb3094234f24c4cb6b00f2177c2ee80770c8a198c33580eb0dce038c07385e30e16003c0fa8a8f1a2232c413687771a39258e03c85df0bba01dc322870b001e2dac3358663153e262437589631add262603c85df0bba01dc32280e71a5d) (ReplayFast.packedGroup 6 0x34a243cc6e323f51f6e002845f14aa5b7426b80d10bba1784a448439093a12fc658808501521f6c43c84eb0d824fb428c4a55800a18cca444a318bba178421c496d8f1e171224fcd05093e14942938cfe893f36dc2968d02887f052c63542a38e261c7414dc04d00a21562149c04b26d1081623f949e83bf03eca7141958dbe18fa04ac04b0129023e2ef85e124a500160028ce503263492002c005040a35ec087822f0456359c5978d3c800b06541028d7b0286001467e80f103be32f4149811318e2023a149c2051af617742f182eb05e60bc469e8d8b050607e20efc00519fa03c402281951b5608146bd8143021e00cc654866b0bba198c2f180d5011e044c17582f305e234f45979199291e07e46b38d55279236c4a5a86eb04c6003c19086c312322e5c5bc8b9f093e0a6c14991ce811f03c40228dab040a35ec0a180330bbe17843ef87e50fd6467c22d94b508be36a422a852302560c6c190896d1aa900160ca8dab040a35ec0a18033009a0a8c21f87e516da001466680430f8a20245188d3d05e6539c0898d0f01de00340ef808f197a09b4665408f8bc6178401c808e946306546d58b6d054608146bd8143000a333421f87e5021e1c7c3868a3105d60c4c08980f3031a343a518c205021e2cbc6b380431af6050c01985dd0bc64664a4781f91aaa36c41318d5c800b06546d58b6d087e1f94151804d040a35ec0a180330bba178c5188d67000a34f401e8a0f1a1e03cc08982eb05e24664a4781f91b1635546d88263050633cc65e87d31561001621f87e51462359c0ca8dab16da0a8c02682051af6050c01982f329ce044c6878005001a283c3e28039101232f413481de946308146bd810f165e34f4a7392b71a1d10fe0ca8c71032a36ac15182051af6050c019919f008e355421f807f23ed10fe01981951b560a8c1028d7b0286467c0248cdb1b510a8e22d846b08be2da46d64195840a35ec0a1810f00661c7c3868a3114aa343c079819505d60c540898b2f0fca359c21f8ccd0086033c8cf8d2501d206fc0ac814b054510fe102810f0e3e1c340ca8315062617742f180df1a4a06fc1dd807b03e9065669282051af6050c0748195192e35544b18c55191d065669f8d3d14aa343c07982051af6050c21f81130fca1f5c6b38195197a09a455841959ace08146bd819519f534fe52a8d0f01e608146bd8143087e044c3f287d7021e17742f18b2f03f2359c1318ab1197a0a0c67dc3ff1b152ac604380d3014d10fe52a8d0f040a35ec5188143021e00cc2ee85df0bc6178417982f11a7a362c59781f7291e07e41418d6700fe36c41318cbd01a652ec3ea93f3087d29560c18d24946317742ef821f046608bc6d88d670dc612043214205840a34924fec085014d081652a8d67146227f410287d3030205fc6c58cbd04d6034c5584a559462295465e817f1a4929564fe82050fa634fc67d8ccd010a29540534cfb99f634fe4fe80eb1462033495a8ccc9997362c0c08d249563029c0429569199929561318a549463349410287d31a1e28c465e8ab1276e359a558c0d3156252ea52ac24301d60b2c3728db29463343c6928a311ace332c52a80f3040a1f8408982eb05ea51d469e4ccb82ae27f40728039040a20240a2813d1b5a33f423f917b235a355411f8d3d032a362c13394c2946327f401c80f3040a1f841218a310226051409e8dad19fa11fc8d64a318bc617745198d3d05ea29524fecd2513fa359c1028c710fa628c455894bb0306343a558c5dd0bc6098c13493bf1a7927f6102880913fa355463887d31a7e33345588cbd010a349405382631872332c69e4d3f98e233ee69f8cfb1a4935360a695f49a7f012c12182050fa617742f1803d28ea07d451982eb04c632f49ec94bb027a343c5078cfc99f7081440489fd1aaa34f40cb8cbd199706646c5826d298531c66d58b6d81aa32f4558c1971a49081610289fd847247da21fc4531b510a8e22d87130e3e1c642ef870d1b5a1184a4a89fc840b0814ba68d24840b355440987130cd617742f1831b087e0cc4558879f1b662db46d88227054608140e18d3d047e31c40fa4c8d81aa1f12151cda10e2619ac3cf83d705452db66d78da10e2636cc6aa871d0bba177c8b5830b298236ac23b84831ace36a42a98dad052e14942628ad695630cc46d0831b102617742ef8ab1028a34946d692a329c636a40118b6d1b62120c1854b6daa56546c6664ab18662368418d8813006617742f18c8d1562332c6d88b6d19e634fc0e18d3d007a51d411f81f506064c1c6c58d4d199a033c0668cfa9a9b01342ef85e1141e343c1b68bdd0c1a36a42a684589a7f502c0638ccc999732341988da1029a013418d80471026091c69f8d3d0386502c1028ccd052e03146b38013011a53dc65e845b19961f1269fc2470bba178c01e80811406116c6d587c501aa035c67dccbd1466359a558c223044e359c5588db0991b053402685dd0bbe01e464682210446089c69e8d671b6237549674c8d819601e402385dd0bbe1f145b6830b1b6110fe18d8d55008e204c3f680330e261c7c38c85df0e1a33f409e80f10256148c67d8d670446353469f80790196323494c87c5199a36a414c843f2651353609e80f10256148c389871f0e32177c386807d02b64a646d693791b513236389871f0e32177c38680790196)))) (q (q (ReplayFast.packedGroup 6 0x451240dc03b007a0bbc1788eba899300ec01e902305ea3b221f0d6e905565ea449142a5854a075c506837f92ca0efc63442a5854a098c934894905560f5c12686b703ae1d5c01e83a507c21cf4506875d0fea1a4c4f489f70d122b140ee85df0d76206c4c090112026121c1bf867887c3252415281d72dd2247c40f95a1141a1fd44f442a583ae24a45068693054a24c4a5e825913010a9649889292c5a31a44b282a912920f8449481d7141a1fd435b82d1073253a49e2884b0a0a1cec39e91a5124627dc15291c1241e07f493386e12aee26b426490c09253075c50683c11261249e21290ea8d3700f401f869a8c9b01b401c803d00e21a8c12c82c9051517ae46f85bd13590f9e1dd8c6883af075c4e143dd8d220f9a0ebc3dd12e617ac93b894913021adc128839d03ae472a2f5c2e10c9a17ac47d83af072e0d4c9cb891710be252449883d726691936326890b222e4cac4d6464d8e5200e401e92db22524e5c1cb83a712ae249c12c946487bb0f744a443e7807a00fcbaf43dd87ba0f9c48e923525b6164c4ca43dd92520f743a0872907a619344f6894312b61adc1d392f71ef624b415483b52c5919363a0872912aa25ec167864c92531d0439480bb07ba0f4c668893b12f61adc32692f7059a24a41dd96f687bb1ca43a0839d07b90c262d083092e81336e89a9255225d2db60228b6c99af1a442ff4cd1876231a2666c1dd2ef5332e37e923e997f1a443014cbd84d6405a657c7c3256532b633f876c99571a2c9624c978356068c77c4c719c96069c7134c698bd656ca5edcf8d05ea3ee25cfc96506aa25ca5cac3d127d122767a6889d1ddd2e262d49444970f51b42bd4b478f862bea535c39b2339258e33f91e6909f1d2c9ba4443888643e240dc5d523ea206c94248258e5a4aba401c75301760b644ee47f58e665d8a3f9c84f284517ae05d82d92ded0fc6238974e852750243f994e6814b0f641e58aca811f0b9408640598d0e17aa02bc05721c6131c86e4057899a132486d400d801a066c006818b001a1c7438f810d00ae016402dc3f11a1501660cb800c80af00e42f185e10525003602b8005083a19cc3318b9f01a6325c6558b87011e00346b48d1519ea35b42948193033233745ed828d01e2500c0528a72801b32ac64b8b87011e2e7c06680cb000a10742ee85df10f22094006831b12c645a46778cc71a5634bc6a38d270a5231a440192b5153652140d0400d986e20946558879192e2e1c047805700b60164065800514d645a46958d131a8e349c2058529088e1fd443b800d29c129ae41280cb22d233ba412ccab10f2325c5c3808f191e258c4128b89191e258c43c8b87011e29ac0c98b469713177c6a38b9a94d7064c5974825991e258c4128a6b0f6d2e1e389871d18e21562535cc8f12c621e403e8151292a2cbc0478b4714d6001438f85dd0e1a340c6838cd719e233dc65493f094d72e1c5358129188529ae00285dd14d6146c6758ce70bd231b25c3cd7f0642356a5a3c0050bba177c5a38a6b195a493c5ca8dc6968f1c7c38683150bba177c5c38b8916362d1ca3f4cad800a146c6738b8e9957325c5cf80d301aa032c002871f0e1a34a46808d6b1b7e30dc6ac91691afa323c19081bf02a233a459783150a3635041798b1a992f325c5cf80d51a522e5e0ac8b96972b17a45ca4c9781962bc464b4ca9800a10742f48d3328f60c846784c9788fe2e7c06980cb1a2a13e43728d3098e311cca4a4b9f995a32c45cf8183195d2e7e06581a3018e32aa5cbc0cb037d2d9e02d805910c618c25a3c005083a2d1c3068d3294ab177c2f0954890f3120443c41958bba177c0ca4a318dbe13e2507cc132a1527ce231919e925f17742f18d4b146649ba407c247241514669bf83f2860b01240238d5681731b943d6408d8eee1eb2002ca55017200142ee85e1198e54744f9808d172d025617591a0811b34a404a80d519620234924409596ce30dc06e8519012a0c146058cb0860b344c0238d0b1a5e34a42368d11045a00d42ee85e1010e0c143e287d32a5e10e2182cd0b010e344cac88d2b028e050468c8cef146212748d082eb060a203c1368d1c8a3334bc694846d19b24f2c65880d50a3224bc0a181451a325e0c695492f96ce344461b8d13008e34bc11680350bba17843e287d3256e342c6a1950a8a3334a49e58cb101aa3364697846d16ce34441168035009600fc33586730cc614643758c31051624bc5cf8a0f19de04f42ee85e11a8624625cfc92f1962336468594bb0faa1f240a295911a552d9e6978b671a3208cc4f98d2908da17742f185e12b2234ac0a38b97146630e465882630872335406a849d1a4e012448c4b978cd6198c28c8b698dd609e25b3cd2f13e634a42ee85e30bc208fca3a948503ea0bac66c95911a560514a57803304c611b465880d527b233cc8fb8d12968b091c8c749898bbe2d9ca6244bf8cd6177433185df0c7e262437640b9800a02e452a84be8fb70eec0fa44bf8bbe466c69384c716d102e600285dd0172295466a8d26817300143ed8b6903265b744f98dc108c610f4674871f0bbe178c38680b928e636d49db8d7d165e350418a82f3168902e60198dc1008602e46b58cd1046256446df81450f921f542ee85e10872127425f9535197d2db609e977690f317742ef8878884f11842134b6993e6) (ReplayFast.packedGroup 6 0x1af41fb409d813a126a4d8c75f2e0126b638e87150e361c3cb9849ab8d7e085a4d4d4b70ef11996009847f0cc9269672781af1df9229635d88a493371a2c8e8495b8e5a256a37fc1570dfd109e024842693330b6c4d5476787421d9a4cac755239d226e01a889a91f300a447c498f8e5248aa4a6c67d129905de04d817693171cac61a49858cda4552309c5e30c25239639688e48b4f169c97e4981817645b2003c13d000d25fe07994ce909f16fc42745038f42140a172c2e52d1925f605d96b692f702ec996497381764c424b8c0bb282925ae05d9426862302ec188431781760c5a189c0bb06251ce605d8738905b16fc416496581764f6a4b0c3df2cd1256e3d0943492b302ecafb495792fa2c9a4aac3b12dd5253e34892c0912b1d6444a494d8d4e48624a4c0bb2b75251e29193e4927f0b44ba9493d8e56519a49dc6672e0924e63489582926b1a0ca1c47378e6e58a200bc6812c81002e0098483048a47ba003c0f10225000e25080070faa02a4001800b002d24cea6d8fd8926302eca7248fb866a4b4a443cfe5200e06d4727483da46a211c16894110ca20dca410c1af1de92076384870f0ab1206e79984c71e711dd60338065037d1dbe9189431231905de009825d02ed070e0e18292862b02ec18a46ffa27206fa363c0bb23411a6e0a694db27aa04c409b854f280d19ee31d92788cb709ac558464980265422300c5e90a362d3a2fac40b08ba10aa27ac23f0e4653d49ed85f50c920c2c35d91f2899300c406a87c6880308fc183945727f90f9e01880cd0f690f763a985c50aa50dfe1a3939306950d7e2d78a2b11bd0a563948c4683af1cac8ff4073806600c46ec4071989e2b14577406f849e0e6cb24406d81760b7c18b403f8ac22f2a01ec6a1050e0a340e481f6807751cc1a640398026013492040198e524afcaf04017806e128423292d8802b1984337828e8027252400983e712620f5400a8981002e093415586c70752006493f89e88033004c4858917229a217c1b98401059a0d4c47d401780320f2400b4019807a00fc00980bb27ee1a4415586c707521a3400a897f0d5a19ecbc488ec802f00f401f801327ee1a4415586c707521a3400b80192ce61da44b8891705b2217ca4188fa803300f401f801327ee1a449a786c6802f00f401f80130176180431382ab0d8e0ea4356867b289e23b437c9756802b3344009c37f00da004c01e807107ba1324062803b059201bc3138015129a28144d889990d3600e415889ef00e624ca00ac3dd0076132400a893d131e262c9f3867f122622d432d4015807224c44a4806f0c4e1a6c26480150d5a1cacaa6882109be269200ac06f0c4e1a6c036807107ba0b2400980c50992005400b8019007a1dbc4f3888700e7077405f8e5080df0f7413c806f09920dfc0eb8a0c807301b403883dd059200e401e803f00e61a8c145867709f2130a0ebd79727cd01be1ee84c906fe25344a3893f0cfe4f9c48988b52eb900ee01d893f07ba26a4356837f13621a2c26493e70562244c45a84e30d9100ee4a484d907ba0dfc3ba8a050d16132439587550d7201b4039849d09ea075c00980c500de00ec038881b017e388466782f3255639b4489890b2ce21bfc164835f12fe398c1f682951cfd206e1ee806d00e6127427a8013018a00f440d477580da01cc1ee849d09ea004c062803d09b61dd440dc0bf1ca91dd61ee877500da00ec03882c905623b023bac4c907ba01b403882f30eea0b2415890588eeb01bc03883688c9b19dc26141d783ae0f7450389b709920dfc50c867f0e56253c32691f9133519360eb84c9129e0dfc50c83dd140e4f9c485914d29d2261448988b52a96189c40f806f00da01c4039869b0c9a449cad089348c0706bc77444c987ba258449c82b100da01c416481d712d6004c06284c912b202fc733878f0b5a3992264c93907aa004c03680c507ba258415880710592398405f895887bb25940eb8a13007a00fc2648cd700e201bc1b486c709920f744fb8017042e25244f48685107a25cc301939b1301180e3a683ed24c50f764a483a70d7a005c03880730bbe0f743a492670c3a27a410a927f1226242c40f914d2b4253a449889810d2e45fc1f6945b05c2460c2a6834a899301c403783690d8e25241d38039007a189c30189e9103a132493f8931173e242c34b914d29d2260412c88f30dc20a2a301c9490e56005c01e803f00e21a441ee8603042e27dc38487110eea25cc1a483c507da519c4c044c992920e9c26489310d2e49fc485914d29d249ac4c046c786fe2832264c03d04c60aac0ee9269201d0dfe1bf8071127631a403783690d8e00ec01e927d103613223fad0691c1609b480d46c792761b1c0368039007a01c43d082c9050e24c43fa86c70f4224ec634803d00da01c4164888713d254fc4b2493b8b2a0ee449d49438916447a49dc949130226b43dc89de925b0b841a846c783ae284a2f5d76b23622bea02bc0571d123a2c2628e868a071a4c35e86e8854b12348dd8afa83af0a944a4827907ae17ac0eb87f513d201b403882a50592252401e891f103e140c4c091df126256844b283b318d1140e152827912920ac40eb87f513d201b403882c9007a00fc33e891f116a1b1c281891d108e53a44b2877718d1075e0eb8a0c8cf700f401f96a70c0219ecadf49298176)) (q (ReplayFast.packedGroup 6 0x45147df489d913a325c71a81af1db9478618e8ee6a3b702cc0405021846208a41178967204140664b39018a3b3558401751d78bc61c8a4b3c21f12ce40ca80cc22b046640628e8c171005d0f9e1f387dd018138a602380431c51473e40481e2a397013c11b808097b72f6c17882f31f1d470606d8c54934b26947f24e3d9c7a381477351bb81aa033474951b1806652c27e2ce972a6a386a70bc143027a3baa6f7cfc51bdd33ce679903893fb385c4fe8e928fcf1f9c05380851d19270e7278e01010a270a8d6c0cb1ba6012c04051a9a9ee02da679c46d19e52b061ed8ac09bf308f4121830e9ba7374c6fc48219042391a6e9c0d501a2374a6fccdf9019a391a8cecf571c9e068c77e4ef59dea06c47fc482190423f7225dc4790975466e71f8ee903623ed2514c2b5056228a24e1ce011d6e270c77e44bb81ca12ea516c2b5056228b28c7c2b50562288a8c6c2b11441460e78d8f69034639c28bdcfd722eb0ffc7e350f788be43da8b6c26b015d454e0279152a2d709a46df412b81e204aa8b3c26b1d75455613589fca2a731a401781c7062d452e0a2813d1ded12eea7b84ba93e701244f9514587fe3f3a8a0c0e509f515c60a78570a25f14a44e8512782b2543a6e7d12f2282449c6e751418b5e373a897c75f0eba1e9a893c7610ebe0dde2d18376a23f1194a934d5588ca102c6aa511d8f1e1e9a884c6630ce2130a871c33f026143767e18fb507fe3f4a180c0bb06021c8a2fcc5f9087540fe13e9618a06f011c0218e3ca06740dc8198231044640fa819d0372066089c82e5037844a08cc11790369f8b089c1198f9a9bdf3e941128fc497d737ac1128dee8beb2fac2fa50db846659da678c2e119e140c62808d50a05b09e4811c4e309be2fba80bd3eb0b9d389e3a78558992f22740d481a51c4d31c680b8c9718e1405e71a8edd03623d4a702c1b11f45270e96e80a6926b050c3e548c79cce3d840d18f0c8007119400147f58fea38144e148458eb6094435695c52d511ae6127839b24ea211449a468d8d1a09343aa848d0d72405c46388af122646fc37b9128a02f1c0437a9452a02711e427d500d8e922362805c165244a453499b911c9f1b0ad451246c58d0222d48ea84a52eb21b127bdc0bb0bbe1d44a12464982ae03a432443638eb2138c24586c911da47acba483629e731e841de4f33874e4e5a764c145028e3aaa760c5990a2e57740cd841309853aee01994b29d1717dcaae94ea88a3036ca6a84509d13014423b8b44946312045184e87838e1854027847d0bee462c13f849529e139b6a0394549cab0f2c88f81652c8523c61e4839911e1394694f823b1ac908660e782189c430134027834681f31aac07c4e098b460594b66938e95b7013c11d808086f7093c1bd46a78d5a1aac3538ada9c07141c2808a7296cb1cb43988b649bab518c65eccbd04ce09b47044cbd997a380a6e3d0b11d9a146c8614dc184da36fe2f48a8c97572eac5d3c4e309be2e9a038cb5514f601c45e34db583663b8a565c9771595308e2d685a91845238e90088e29837050c0a38ed691c7306c4714db38c9e1bdc2bc48df8b5e237a6d8c3e30b5e05948ed4daf85ba07d2545c50d136124ae4958a8a9b5b0fb4a7e4dab9e82488c854437385a20e641b94d05892e34126d4c5d1099e1db26d0c1831f6d361e0af8d869b1702fc61e48cb9d9a0bcc81346cb8d02138c36548818a02122c2128de72f26362c46585c9110212926c5c425255a379a6c3c6830eb2093435682ad0d9223b48f5957f06c5360e03e932e9afb38047f684a11ff935ee1208247062935e631a971a9907320c5b18731189935b612b95469ad7104c21b4d69848608fc1434d678d261af43d086e69acb1e1418882dd0429357607894ce9ab70334a5d4d598062034c8cf4d5781aa542a469c3d311a6233241ec3a110793556a8684a12211354e0ba8d02959f0ad41558ace8af716e42bd4d518d6e168497c4d438d6e1684b764d418b421adc3c0920f11624eea3c2c2d906211d5e11e83108cb31d0435b88b10b421d5c28085790caa19643c2978d12391ade2d08921241e414c35b43758e0a0dd269fc3b90b311ade35b8ade87e30fc45fc96b30aa5265635c899492c30e744b0463b846a5962048c091016d0846108863b2dcd23c6202926511e134f624084fa9a670ebcad5825905b64e0434e81f12c2d185e30b916692c319fc3b6891710be2582693c7592ee93496818902d0c1a4032689c5012c99343e342927f24aa00d401b87270be12c861d3839d16412ac6069822324122ac25d7d4c305ea20343f280068027004c5d74d07802647f2682c013244d221600988849a07004cae5473580261cd2680c01325bd33fe009973a99fb004cafd4cfb802658ea67bc0132e3133d6009972c99e3004cb444ce980265a1a673c0132d45339600996c699bb004caf44cd7802647a20bcc01302f1334600991ac90ff004c43f4ccf80264e52634c0132abd05be009816e98af004c8a94c4f8026504a61ac01323c91eee00987ba973f004c62b4b2780264ee250cc0132525284e00991e2941b004c94a4a0780264a5a502c013252127de00991e093df004c8f74495802612524f6c01323b12416009890493d3004c8bd49e7802645d2017c013005d0206009808093bf004c34b94129387383c1349028936f) (q (ReplayFast.packedGroup 6 0x3b72997d14b1d6103360668e4ea4b307244b24935845e033c49a51fb81762b2cb985109800a10748844ab387aa0f2c1e88ab2a14b496462d50a19b0650626d7cdaf29ea07ea180d1f306020a1a840c23f03e53e0e38f8c39062d3dfe9958bfa9eeb01f403a84f89def1b948094cc79a1606a46634ee196a615845ab4e819ea23f7c0d28ef69c5f25ec78a90049c3b38747178f2d03463a02717c1a5035238ba76dcd69050e3b5618383689c2b4cbc801465ba0f63dfc85f8e151daa196c8504e83814a3a0a3fbc0f3010e25fc3ef87e50fee1f5c0b5839b29753b5e0e48a969c7347ec72043859fbe3d440d48e48821b50141c2825f021a00ba70cce191f0d304e6098f829c3b38e47ba81af1dc138668428e1d1db6432432d90a89827420470c8ed72186429432dc97f1826196a7bbc6670cda1baa797c0e922d13a0e7418f7703463cba99bd0d31e7a06947c14dcf85b20c4a69ec0470086396225acdcf09691b8e07586e31a794cd6334866f0dd53e4e7a28f932ade3b92997d0070b923ff2996c1a7035a3bba81fd03f04fa0094abc532b8ac22fd2994cf571c9e06a47f251fb9e9206a47dd433b820a0cec09c4fa99f523f248fd8fb88123038c1408090a637335c189531981fa00ba21cc43b087201fca6e52fd9ea6069477c4dff9bd64bf46ff531180f25dc2877c46321dd2b2e05d942495832b0456552fd8c1a37da97dcaeb0ac22bd25a7c7290e4e1cac5a752f988f211cc20d41cd8472073297bc2691f1d4bd61ff8fb29237246c622856118b94bce53c839b17894b8e3d3919ca5bf02947f052dd89de13b404044ad80fa12b2967c6d1259d4b661fa9018a5af095c0174fa9a5ae0fec1fc8fa8a5af3eec1ff8faca59f1b648f6c0e501211c1e8f68706a58b492490c52c18ac243d295fc3a515413cd63688f34a55f199c33686eca55b0bcc1348a34897f19ac33184bf0dcd24b6170892d06953d0e0ad8828925b056c1b09139294a27a44964f358db219e2782cf351e86183478251d99dea3c5408191d8a54f120c23f86eaa53b120c23f86ee9b770014234845d1b754a6e1e5883d10b630b249ec3df12794a661ec84dca52f0af415f8080a52b16b4949c68b09b236a2948c3d90b5e4a4226ec90709ba247432a95c6a523173c3df93aa9b671db46d9876aa50312bc376527d87925d52467c8cf15f549e61aa88d2a4ef0f646a1465987a61962935d12d2339023604686c110164fb42b950ed8a1a5bd2771c1ab1c8938ee32f8598811b0664046429da1da0a5c14e8e5a9413282471d81a5035238ca71dce3b035e3b8a504ce851e62068c7bc408d831a02345049523029e4674a7980c6a4d3102c22e8446a4cf462c1dd9198970f05945c352638b3e5142504ca09011a06648b9408d8d82023267bc17319ed49562d185ad1851490667d834a94131b04504435f87b20d7a001c0d50005086e10d9240a3bb08dc1644c238b5e308a366c2210d991bce1eb86f291f30ec447c412b827a04aa5adc74d16b53a2e1208e8a83c308840f04d0789225c5a4d5c14b0f6d191e4168d06846b08d44d546058c0a191a673c3b119cd284e1c38a129a0307c48ee4ce9805233a208bc033022d32461e78c9099ff1d3c6804ce58e9e33fa4b3c6a319c921fe33b887e8c073eb43018e3e814b0f54052422d92ce08b2507c0d5141d494e7a08f8703463a6a7cbd1451f85070e7a98fc31d663e5c0e18fa2a49f56541fb4a2785620ad45134de984ce09ac6f45241a53e087416e83109b5f36bc0fd4de59bca37840d38dfca47f3d5c77e81a7200d48aea638c02a44f2eec1cc8b4aa1570ffc85552199dfa401c0d88e4ea087034c06a907e970f14045c3500f8916006275dc2f11d753afe36082c89d733ae475f4f81ab5e145a75ec4930b813ae68078ebd05de3ae27b9c70d0e3e1c745034b019602331a795c6a305193b7eba8929f051539fe13e96509c6f08948214e2d9c5a3b7c71b81af1ee538b67958e7f1c593cae0d481a31e553cee7498f8103463cea790cf211cea068c7b5517ba2f63eda907c79324133d5c77e81a51fc9480612092f49cff069473f5173a2e63eda8ffcfad034a3d1a326c6690c9947f62c38598839f1894ac681cf22dd47ee1fe8faa9b5f0c4c6d7830e93db1c7c38e89eca00b31a41894f559df640140d38f54826b03ec09a505d873a2c92807cebf05ea0bc4807502188f657ba779c049008a3bca80cd3cb113926ae0e389aa845b4064810900f045a41728fcc6630ce60a3a8fbd19906990a0613a82810cf147ce3318673051947be89c896b2bfd47a63339344a3cb1984b8e51e386aa2e028ebc099019145167da83fd1fc141560e481f8a02353e4a7b817a9d7f404482a82f31d7d2d6e1f68b5a850b0a14a994ead85622b32752d6b10d912f6e5ed8ea51d560bbc7564c99af2a326277ac0251de9425634c95c89bb700cc01b80311bb5411e30d93dd23ad0cae19591f70e45086611c832b0431385e70b8e9f027e3aaa598c4df166140668109018a07b554464783ee9e2b009cb134d6f870e1c8a69acc0718622a3265ac005050e32d46b18d6f1b8234d2780c5390c490c7e18f90951e560c84823431f863e3c5418e8f00863f0c7c191903c9f370c7c1918f9a9deb00a40bd4e479dea391a4f6c10d13d93d2e0d28f4a9c5301147144c979f62) (ReplayFast.packedGroup 6 0x1eb469d8f2f0dd503660008add0656000454780d914aa003c9c18005083a17742ef85e32bce312a06cc0010656003c32f8a8f0b2e198c33586eb2706358ca48818b01b2280a547c00f1a750cae0008add151e000433986630656062c14693831a210cae54780010cbe0684389866b0e3a1c64331870d223a1e9c3d686eb097a03942cc944909e64f2c03f8bf3065634ac58092fa951f197c0008013032a4474600818b2796280e6638d208cbf19ac3318c7f0cc619ac2ee85df0c7e1bb4501807700f606fc6984001951e197c6bb8a55165a067c0cc9409063206343bb8005006e17746cc8599093a34d4650926720660c1403187c510ae1f4c6958cb1000233626e1c0c7198d36662c98d35194243a43ed4ca18ce61c7c331828b194134d63398005083a1774331940b051634d26bbc7770cd6198c37587ac8cbf2a3c3bb819f0332197a650c315186319cc38f911d1941197e9f98195000a107433886630cbe0e5c2cd86730cc60a2c61893c498ff1ba463f4a05a90a054c121882923f2047608e89db1409358e3318673051a357e002841d0bba34d263fc005083a31fca50972a980319cc331828d0e3e17742f18c01062607e46a2c3e50c5530063398663051a19ac69d86eb27064bcc6004d3b8e3e17742f1914719d70c5ca4d4ce384861c4c38e871f0e321c347a789db140d331637391e299834e0c1894003800a107463f8002897f583c1618079097d30068848005083a17742ef8d9112ba36649158c00800700146e18cc51abe000a5b6c51b16d932ee14494168c571c7c189862b2212001420e8d6319c634ec65d8d91255a35da654c0050bba372c6608dc11a892a56884859892bb001469d85e91b31254ea518051009e013438f85dd0bbe2cbc18a918112a625744af8ca9152a36046cc8d5d19d550a6597871f062a19cc00988db284d34666908d1907f23472a13c3e51a3950960c589ec9ba3004c1f24d9da3f2352600285dd1b3a37446628dc11a91505e1f28d9ca82b32d41f2916a9967099c1358cb2a827178c2f0859902de06823edc005083a1c4c38e87190bba178c38687db208d302633986630516001420e85dd1811504661b8304a81b090c37295de9a2347e400285dd1a21502e002841d0e261c7438c85dd0e1a08fc1819046a2d700142ee8cbb1a7645ac6cc4c4b992a301c6a38c4aa81334540698cb0a7f747f40c59108a7e3001420e86710cc64fc29fcc54d026d4fde9168598a707001420e86630bc608fc9b64db7809a016a596cdb700090f961f293831659357e6a482211abd4bce38f83170ce6198c14483e5192a4bca9f3d3e71a554fce2ee85e3291e0eec8a34c95800a107464a53f18eee38ea688cd111a3a32c46e08d2ea7cf051c68c4cef9a56050467753e584fa50f29edc693287d3fc67f88785068e1d44b724c0998122f7c54645718cd6198c2b853d98cd6198c9ec86e8a38701ac03491c2a7b32c3c37653c9a3fe13647bf53ab8d7a4eaa9e2ca9d14da4a4c52f467b892619ea9e0c6bd0d2a4c248eb53638ebe1af4940c695250219e22b8c53d0ae147fe9b18c1e85a72d443c782d2a3d3479414391e9238a07da8ebd1d70cf13ba68ff8ee88ae34a9c2b853bf9e9239040d18eeaa69b4d341a546db8ec65ce436d86789e973f247a58eeca7773eec1908f9ea77312f4a3c53ab8dde4fe43764db788ba119c6db53a5a8423f6287bc46d08d643da9cfc5c12aae17129c7c6bd0b894dce3a9834ca0030a1cb9e828c9d6b40040a28eb4a65f455c01e5271a172167c7f452418ea649028f1d72b173a2622066c0cd1c012c065808d14853b0a748379039053e399a874c07f00ee13ca858d4f31c29087610e8214a04f19a4938467ba55e5cbcb9f421d8cf6087271bc2331c6d375630c9114896712cc208453f8b6a14fc6e34dbfa18e409c8588dd51b7d43963a9837ea16711bc23390b2a1c33f449c78fd2850b523c1424ff7945a09e25cfc55500a22e7a2dad37316a514fe2da90b88a6b14fc29a45b59fd216d4af54fe9a3c62d227d9c5c91f653a7e8a5932f02823a7a764cec921ca440423490e09fcf3fa47fb84671fcd3fa623584651fd13b2623590e89d633b247e081431d6143a6232846d21d14396233846f21c94e6e21784c0948b29142d08a3ca3c3478477552f79be24bdc7d5537b801e4dea4bbc3cd12ed4e5652a9108a727095c50c538f8b923f3a765cecb05e640929bdc2590d4247948f48678a6f3430c2948f24a6eb2cc49bd537386aa2e2a846d091211a423a9b4c355171d09c60ee868904e14d9e1b0908ea17b01a403383691c4132be2ce84e3195d307615a868318393a962718c1c87c30f5c1f04c1d9d4a17425fed0bd22052fa65fe8be909c630725fec4df17f94d8e2b08c149e475ad45ee452d8a4a14b4791521786a20d2ca5289e894bb2b3c52e4a7f855629fa693c5d70d66349a22ac02d08a929663958b5691cf239c9b28a58a3bb0f5c90b50b996ba0d545c850b7aef25aa264fd1dd048a58da64ccc99193d25de1eb89769e3f1ca45e14bbfa17242dc2938f1e8e4f1ca43938bbea6c3105404e4a0b86aa282a9a7c72b19554d36af38350a6935be4ad0534586fe085c8d782d906a14cb62578f34864f0d5416783cf064d4bf61db8b509197232c84843e780860f9a76ed2fd1fc106ce9968f4d0366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3442009c0030326000406c80030336045a000c0030326000c000819b033d000600980030002198c386865f033a1de40ca94a88027000c0c980130006016c0cfc19d140d004e02d8117032a004a08bc71f0e1a1c7400087130006062490d8a948027016c33986630006067414685e30bba451c2ef863f00261c7c9ec89ec80b7066c001c00100b6000c08b81970b2a06640078c39276e4604331870d0ef2177c2ee94c11f06001420e87130f6e24dc0a586410c02323ca009271195214fa08bc00300b6067c08b819900264edc597822d01720c1208bc19f0006016c00087130e3a1c7c38688792212060c90d85988007016c38f85dd022e000c007819703f227c465a831722d632cc145918114810a2e0078a0283f318cc02d4003822e19cc38f85dd0cc6067c146800313e232d418b8dd122d5000e08b86730cc6067c146805b0e3e17742f19147062e000c0ca94591ba218aa001c1170e3e19cc331819f051a178c2ee9147062e177c31f805b00021c4c38e870d27b2060c90d8002833f065c02d41178332016e000805b033e045c0fc828b001e30e46884305a2120caa145c05b033e07e469880b92212504a116cb2f1b3907e633880010e3a5bd402d8d31097e4fc20cfc05b0bba178c519819f05164604000818b03f208b438f870d0e3a1c4c90d8013022e0c5c002841d060a50046968d1d180e29141cd8b28860b000402d819f03160a2c38f870d0e3a1c4c90d94290b310a2e38f870d0e3a0004389818b2436067c02d828b097a0c642cc428b8002016c0cf85dd0bc628cc38f83171052056ca54422d8bba178c51981170e3e0c5c1169181131234ba116c5dd0bc628cc38f8317240d07e638f870d0e3a0004389818b2436016c2ee85e31466067c339800f11b6166208bccb710f252a202dc6730cc6257408b805b051a27c4688405b822e2b7408b895d00021c4c38e86730e3e1c340c5921b00b62a3c4f8405b8cc6045c335895d00b61bac38f8317294a4ee202dcd31022e1c7c18b818b00021c4c33587ab06c21e7c19893cb00b5045e14585e3045a17740fc82eb12ba499c6a587db033e50240c6867100021c74b7a8d310eee16649a593951b760c146858cd91a56325408b428b845a067c4ae8d5e845b28140cf867100021c74b7a866312ba34c43bb8005083a1c4c33987190bba1c3413183bb0516411c8cc822d281216649a5849d27ce4e546dd8305123232c2502c95d033e34d24aec95d14aa178c2ee86730cc60a348a38a0494ab257400087130e3a19cc38f85dd0bc61c340c5921b14aa451c547c00f27ed29564ae8a0595ba1c7c675495d9a62065400086710e3a5bd49f840038ce6198c145866b0e261e5c6e68b9d17be2912000c001000625740c98199032e12fc9db8b2f23f221e46a4495d8002000c69884bf8dca02e40078597117d0c66331870d14a9036605c8d308007000c0cc8197032600040c193b7165e47e43898719135654dc06c411d8b2a1712001c31900060474331870d0ef216544b68d18823b0c640078001048612fc0cd818902a6047441444bf8006198c38683190ef2000400785951f06481c3d085c486330c640018d31223a3462195c005083a1c7c2ee831123f20f944ae8d9118050c6600080030632066c0c48a04863317742f1831914664fec0d043199a62447412187130e3e1c3498183172d0630dc1a84003865600040018315833a2a6c0c683190e3e0c5425f8c310f5a447415f818d0bc3370c69044bf8e3e0c54335866319890c662ee85df298234c2001c18d033e000454d819d0e261c7c1218c37151e0eec671800324de12fc3d383192a3e54a41a84319800a10743388663031a067c0ce80370bbe178418c8e3b0b7e116465894111a16447c6944003986e2a6c2ee85df196e530418c8002951f30dc12187130cd61c7c38c866329360d84b418f7306a2447437394ac94ab003ca06877881b3276c7b940018002066c0ce819301b2281e5038adc81b300040ce80d90e1a16542ee85df0c7e4f6c2e240d98002064c06c465f8906527a06cc0d915ba000406c819b0026197c503d4851a21197e339866303360a3438f85dd0bc6451c32f8b0f13db0c44a13465f8cc617742ef863f0cd61bb42b8d11d1a4234541fd8d1c81b30674000c0012676036400780010e3e17742f18571269607d418b969515b915c606c832b8eee34c206cc0010e261c7438f87190e1a0cac06c80130306065c32f85712a0e281a32fc6730cc6065c146871f0bba177c31f89f1062e5052195c00101b20cac32f857113da27c48f980b1284927c638f85dd0bc633040fc49ed8002197c331866b06561bac95380d9002619cc38f85dd062e0a249dc94148cbf1eb406c8add0656036400980010cbe4e0c8f980b1031654a44f6465f8cc61c7c18b867319750cae06c80010bba177c241830b15b9036600080d906560364000865f13e2067c0c68ca093e30004335866302b61eb495385728cbf067c604832ba6961f6a06cc9f1000319cc38f85dd0cc6178c000865f002603640cb828d0656280c18981f9230218cc65a916b07fe180600285dd1afe337c6c086011a6d18ce2ee85df2a6e18cc3224a038e3e2a3c37f9383062d0cae3398663051a1c7c2ee85e306560c4c0fc94150bc619cc331828d0bba1c7c18981f9032a3512195c66b0cc6) (ReplayFast.packedGroup 6 0x339c70f86e11e86452c675ce4d1232089c71e4ce988b602d41da922f0306374c2cb8e29093a098c70b8ce912da580c48c93ed0dc237ba674ce1708b6374c714849d04c61d8c39c8ce92a4615a46f785331232580a674c7631c2a3f1c2e28ebd2d721abc9708fe899cf48bc43f8025258932ce1da8189280932ae8dd891889830ed443f9405245e096446d81e9005a08f42c980b5195613040c194df2be632cc671c6bd059132ce2e282c90da63852655d22f076a096446d823d01d61b54164487f90fe2226174816d259921fe05a83b504b24f0c43f91c511b648bc11e86a31966222496682e1136e32aa659c0b5076a09649e1887f238a236c917823d0d4605b40b88cab005e1b549cd4cab90fe202c164812101ce51840d0842f23a12336bb393da915732842d78cab119a24745be88471156200c59c94e915a122ae3a985af195624748f58bff1b6230343ae88ab07322ce44e884fd237e2fba455cbff0b5e32ac48e884711552336466891d1966211c93a8a5f06360f343bd8ce316720e6493c4ce386d60eec2ca8c0d0f4e0e74b844cb385aa0f345ff8cb317e932ae1e6905317dd325605d8cf50f760f1464a4c498d261e84b91462b8c5631225a7cc4916aa0e9c65546cf8d162d3c3b442818d9e0a0202bc0571da6146c87a40e381c64f9266fc3d52cd1336672d83211c65331e39191b2998b3dd409b4cc1a5fe1afc7804c39846e30e22fec0ff27fa17f265dc04d250532de3918138996b1af4a2d43878ec60964338838712124a7c9b08624876f0edc350825901760b6c9be95ab077a1c340f3890894d356b40e38a6922a50dd68a6816507960dd48054cb382ca14042dc93a291772fd45fd932b0b2a2ffc6508c0f0b3a4e84a1d96ab175a22ec0af84a716c208b45be4cb187721eac8ab4cada49e0e42654c5950b8532865fd873f26564c5264fc561262932560af9030965f04e40828b2e991f0e6cb194c81adc2216a519d30914650e7e12782d1073e382263fc6bb0c6a5dca630c68903ba212c313881f227e140a625c39d255215e24bbc9472005139e273897698734a7c6b24c378da619c2618d2970d2e09641da95a9051a09048ed4c09abfe4372584c6ab23e92b061d49129056a48a221acb03086a2c224bbc9771581301e12d92d68a4f14a4293909e98034ad4b044a95952a48fa1a4c71106912f7e0c59714977f0e9c82e4b9d817656c2597c4d328860c4a596c6970cf12a5eb0d8a972bea0c4251ec3a7075228f2594c6450dcd2c3e0c492c896030bfc0d04addaba206345f04acf876225ea565c02f173e03ec172401982ca1ca416883a10ed20064485865d2c8d2a162db8c18945328a45424a5d959e463452e4ab185623e3249cc7330ea224e2296cbbf0a5a4de254dcaff0562320254ad2b524312a3eb9c86dc800300049404a8b80024d8a52ac0012749291600093c0946700048eb4a1380025a6a503c00126591b6e00086da8a6b000429a40918002024225ac001096928160008dae94070004a8149f1800247ea140c001050127b600091ec93bb000479a49d180022b2a4d8c001259d263e00091d893130004a824973800247ba4b5c0011cd925760008a8a92a700047434933800224ca34dc0010d3509fe000827e89eb000427a494980024f5249bc0011361200e0008802910b0004442492f80022772440c0012d7914ee000853a90f30004b934829800233a23edc0012ac11dfe00091788eef00044b9410980020422396c00129e90ca6000832885ff000417f46dd80021b722a8c0010aa11c8e00094068e3f00047ec471d80024e7238cc00112d51c4e0008c608e1b000450940c38002030a07fc00101fd1abe00091768a6700042994679800245fa339c001230919c600086788cd7000439146638b6e263a320c38511ba3a02319c40b088d18aea698bc68c030004a2645e38cd219bc37345e1827204dc01180750189177e000875f0f1235ba013c027005a125c48245dda72e4d945fa457182a60c1c414453f97e64b2a25fc31b0252484477c44bd8d521abc65644b387a244da24fd60b1ffd06ce0d98edc836b127c25981ad036a38d2259c49f1ea606a4725449f9fc23b8c7a643c988ee23421b1c31b07ed0cee1e2932886574da45ab421da32e087218cce2124810c5603b8c9e860b1c8467b42d386762522151c3b705a50a2e0758ef6801b1ab4006422d8b524d1a049c093096507e61398ed6833f495c81e41958176339a08bc74d28ed0366340836280b70404760404180622ac2009c033223d003e3968880801b0f248d5400582965062001c0fb2a79000600187750001000e000806700d615cc00091c300d2178c2ee8003001e07d4033806500d6004c3bb859723523442001c00100ce01ac2b98005002602e4000800d002615c4001401380020a8c8e18051009e01342ef8dc91a1233b48978dbc801b00040c6804b1b6d00160008005031234c40018065223a1782002c6630cd600048e1805b0dd6004c0268cef000601446dd800d00ce013c0208005006e1c7c2ee85e327f606844978a33233e0c5c3f2882912a5016e3d68d308027000469880032386019c389871f1aee447418a91632be9000e8e18051009e0134389871d0bbe1dfc2b7849f1a8e2742000c5dd0cc6177c38680030002066c0ce81930026003c3bc8c392982)) (q (ReplayFast.packedGroup 6 0xf8c2cd8763055a028c4b486bd11e6284c31185bf16ba2d243468a4100e61662311cb1f055a2d5c6178129242638ca1f1c2ad1b5a12e458f8279277a2d5c2d48129200e30bc7a042ad92d20ab452083e3165601cc59c8623055a29041f18b2b0c862d744b48b710d061e8413c85a300e62d4c59c9231107222ba341cb6f055a29041f18b2b12d21a0c0398b388d07190c5ae85a3263e2d4a311c64316ba49dc5a942ad855a09e43118b710f422dbc9da8aac8c47190c5ae8b530b42188c48e91eb22322d22156caad055a1ab4341886b0f8223dc3fa86c890d72ab49d88b489073138c34088b52d522ab240dc5a1115e247c665857887c71fc45b783e316e21e8413c864316ba168c0b28b53270a489445b85d10feb137c5a443e38c862d740b283e320622d4a3f8c39d0c862d743d1c1650b46457c8ad88b11201190e2ca859316722d4c5b792db122a1efc8a48b488c673f7c45090ce8c474e6455645f59ec6069c787437b82ca250c3d1837a8adf16a491d456785b60eccaf6429b8ea60a6c4424543908e01ba293cfdd0f1e3ff21afc4e306bd130607081be88170f541e58ac686af3d9478881a31cd50bf69938c2f0e961c8a177ccc70a864cf2165c68b201d0a0e081932683230b7c18941878322061c73e804d031a46720c8c187033239f20c3ce4f032e393c0c98dd7072e061c73880511d1e013c72d804d1c66019c00f8e250506395c0c882cb240655948ab8e9d0c1a243c311895f074e27ea165c02100d610dc712804d1c660bac00387e510ea013c72d82831cae061c73882fd027a393c1cb80511d1e01a418685e5270217dc74e82270c1a118c6ac862f02a21b049ac4191809a38cc0278e5b1bae0a0c72b8e4f00a23a3c032801f00d23a3422e840b03220bac05d800705de1f94131826b10d607d40a885e508520b2c2508d792e3644c47494191809a38cc0278e5b0506395c0c8920285df01447478e8d08ba0134719813d1bae001c3ef87e50fd221c43eb889106ae0bbc74b85290a36159a177c0511d1e0134719813d01e20bbca01849d24890bbe0288e8f08ba061c738804f1cb613042b78e9d0a461834319428384da2eba0c8ce8d009a38cc09e80f11c9e0144747806b0bca064428d82911d2d06462fa8114830f013c0268e3319b2190c0c381910a4e38920c8ce4f00ce064473e83ff0f6e05420c3c01f00d20bac0c38e5703e60bbc141827d1cfa1fbe1ff815085df01a4175801f030e395c0f98643009e013466c8e5b044a38cc09f80511d1e0c346eb803105de389409582f10fe239f413d815101a635644f9845d1d3a559474642ef85d65b8a0c3c04d05e60bbc7128e7d0322061c8ce4643809a38cc0288e8f0a523a5c291856e8a4f20e409544c18a363a5c0ad952288a30bd4003434f860e51aa190c6c7034105466d08fb70642149c46380db02a206fa190cfb70a4e368446386431f6e06647628fb70a4e36844638f0d1b72417c8348d5d0fbe1f943f583210256148c7db85271e1a36847b088c701b6541c0df908300fa55bc228907686433edc2938da1118e3c347b08db920be069c842831b064240e4952929f20fe410c80d84c1069d1f9e0708af08ce70554a8084d301f646848c9853713a1115623b8dd50c321152293c52703063d82293c14b238219cc62a8079283241fc0c98ec51ae654dc7a7905f0286399c0708e0b010a032c01980f303564214a6d85270faa355ca868d5b093a41cc131819920d21fd4a678e8b0bf21f848438a5519e5149e0c98ec50ce654dc7a7905f02861f8c293819920d11ea6a9e854d2a7119ce8e08e6720de060c0d48f608c874f2c705453989022b6a293d64f12fe0bd482f947d20351306235845f08ca420c83b90730a724bc2258c24713cd0d5e8dd89fd23761f9a0f4c2f1044a46c20e5c5271e2d046640d8e3080e721fc0128259076a501444486a3098219cc65982e7245e01cc25884af2492236c0e3802d245e26ac05a83b50b2e2224a9d849d04c604644d590371bb6374c3d3953b04c65ae4098921100fa04ec40585230dc2339a08cd0371d6e38047f68fa71ffa3f1c2328225028632aa039c3b50b2621fc12c88db038e0b9ca0286a3004a48bc92484c1111219cc25780b50306374c2588e29093a098c039813b101604644b686e12c063fac6754119876a48bc43f94050d4600943b19249098202d412c88db03d222243398cb3095e165c0c1807300ea374c25881cb04c62a5475e81192f02270a08cc7390a6501ce1da859310fe00b412c88db03d2071c17394050d4600949179249098222243398cb3095e02d40c18dd300e612c42cb8e29047a12741318ce9252e1ea470b835712da580cb0296091c3e391c05782f10faa1f8c86d8d5d0232393477c8ef10a364e9cb0543579c2e374c0398e29093a48642e28ebd0f26148c673864319823f9c5b680af12321f543f187ef17d60d5c75582251d4d0d5e1ab80f11f96533c7de4beb9dd608947734357800e04ac9ef83570a363f025b6cdd91bea37846fd8beb16d9339e6f78feb2c6e018c48c845310ce37d46ff86331bed1ea61da887f05ce48bc2c992c707da17143d48ce699d30ed42c9887f04b2236c0f481c705ce50143518025245e492426088890ce632cc25780b50306374c71481cb093a098c22d8ce9258e0fb42e293ed2c06) (q (ReplayFast.packedGroup 6 0x4fd40328b450616341c54583890219019600d82db06260c44120811f25b9015e38a923d0b061702027c01b05b61af49b58695009e5014ad58393043a586c54b86772bea2534188823d05824b74a3095210dcd013e00d804f05b602ec34a86bd0ebe0e240bc8671092201443a4916f0212145a028c01b0ebe1af434a83890ce212443ed82db26d6259c00d86952c3657d4189831101fa08f401782c125ba07ac03c8b28809f0b6c35e936b20764c1c34f8a3f0f060b9c38a809b00362a5cb0d84312bea115c1898d072631013695984e31151012e7da8fb31f61008631389eb0869007e26f8da8803b1af4338401b803e019c00d941900960134638801d004216549d64021803e00743bd804b009a1dd4971401f803e161c00f93ad0039007e0af801d003e0f64026801d0036135c028804f0aaa008439f85bb14561e02027c01d0b5e157c00e801b09ae172c45b8c3313c5008600e801b09ae273c2dc8c3324a1007e00d806500d6007a00eca17009e00741c5806700ca06fc00d87a100d201ac4fd9011003f164c279401d809e006c033801f00d2007402b82db07620e2c36c86e50dbe0d9c5ce8acf00424db412c95ab030a5c52010c01b0042533202bc01d00ce01940df8126809f02f4032801b00d613cc27c84b70b264ee441384d700ce15cc08c935f02a2015c1c189c70036012c0c384d700a2013c02689fd1e7e414487c926321d6386c14c822308ba268409283e6870701444df89d7139e268c2b0844280af019c03585730096061c028804d0e964ef42ac859b09fa015c4d787c3237d0466032806b09e613e434a86bd0ebe12bc33884b7104e019c00f804b009a01a4bb7913b03f20e0c9de87b7151e04621c1c9f900ce01ac2b98051009e20542b58051009e205482583831a4a17a49b8438b8036019403584f8817b02f44dd4119823246721c1c051009e013487e88150a523c1200ec74d07da0072100d0d1098e43320ffc24d1a4d02f60258187017e254202bc9a3017e251200dc9af1296006c02580bf030d006e05e876500361e9a00ec2e122c5006e02b801b00ce01940df804b0f1e01342c3889c8037015c3c787870b82019c03281bf009e007400d804b009a01a444e817b03fe5ce41c1838b06a20d9c7d441ff803600740338065037e012c026889d02f64df485e805100d606341c6872107d5049e034806706ce012c026897512325a4208cc01d003649ca05ec0bd00ae1eac3c782790232137c4d7411980ce0194025804d037e208205eca110f42047402bc057104e012c027804d0232269c3ba8c71017a25e40ba89a30b462b744b78941040639647028f02817b01340258c71003a006c1b5817b105a26842d4804b00a2209c4d38925009e01344a08ff91df23e8c7f98e4b040207fc22f844101a202f409341198b5a0144025811919a643d208cc11900a201342af85550ad727f44de411980a2012c66990f50ac2271a02bc6050b4e015c08c85a50e0e16c4291806700a2012c035856b258227322d2c06700d6295431089d48233169c5208a1c80af019c035862100ae18142d3806700a2012c026806b139a26fc4de856b0b56164c87a8119131a14a495840578c0a169c02b8a4113c9015e033802100d6164c219862100ae16ac2d289d480af01ac033856b00a2012c02680570326062463845a7936626ec4cf89690b4e26824b4c06700d618862b98cba8c0b012c0278a550c0a1e844dd85ad0c421b844b4899d209a3a4414c89508c4301444dd85ad009e18844ff8991138243c44cec4d90b2e26724e0c04f0096183472c84c720992646028804b21f63a6426391048c0b26bc3d589c1104e01a403589d300a2013c4fa860509b2165c4c849c193a6019c034806b104e0144027804b009a137c3028573138215544fe90f493a716942cf89d3105a278a52ac9af14830144026806700d615cc2aa804b0b5643d44e389fd8ac2274a4b4c051009625a483a49fb8096013444e919d223a31c24f9c9f318f216542cb8c67188a4c2c5fd49f38eca1e9c885497f8d565d1a4b6c48d0df21c142cf8c4a92d33994263907a92bf0b0c84e8150929b18d4b1b491986aa0ab2487c75909160934b9b41cf8e92073a480ca7f15e523de07280b6807f00fc5e14885910a19f43408b7a910b2e445ba8abd16fa2e642ea8884918f58ac99048c1a4be1daa1b9c373236e0d6218ac3150591224605d8c690cd52216271848b108921fe351867104b64e4a308c6111182253243ac68109c642dca74445980a2009c22c486b8e6258e241cc78f22051fd63fa922710720e642c98b3b0fe22aba41ccbe30feb0e741d38b230b262c848a488b9246a4b6c5df47f1aeda4522364d2ab122a1efc992468d9b4a2c2a341cda516e5190e498866a8c47137c3558c1c87c71a0431142ad87c62dbc1568b6316a616542cb8b5d167217ac5a442ad87c62dbc156915701462cac2ca859707822d4c5ae8b392b1229021f1c0a30fe22caa051caad01462dc41eb83e316de2dc42d786570de62904892815f02ea48721f1cb710b2a165c5ae8b531a862ce2051c2ad01460f8c2ca83b90b2e2d748ab877916a62ce45b187090d0e256c13c85a30c471ab41588ea487c70ab41ea83e31fca0fb41b0862302a248348bd4623855a44b49098e4e87c70ab41f182790562295c0a843e396de) (ReplayFast.packedGroup 6 0x62c01e4041ac4616548d08279011e1b8436f87a1114a0f0435082630eba046c2d282812a6e47040a583f5037e032c0598597007a5c5480085e5127246242e280410946029484b40418946196c69e8c1b182611ac0f48f6f20823834020906683d311ac0f483ff20e23b0c28d84e883d3384c7038ddd0a3607a2140c08f04f21b8436f87a107821714870827525ea0ffc7da85c91f6109d67e08fbf0b923f0a08dc2790dc25a04452408f914a09e41e086a1077a4ea42ca82e5011e01f403f94a50906120431c8477037e1bb470a811b04ea0f049d486c705ca01f40df8fd7077a52947e3828107ea0fe47f242819c2a166c7eb8fc72b4a45c40e0c2f10559046e70a859b1fae3f1c388870904c600ec1a6837f103a00a40e0863b0b8e048448491711dea0bc47ab8ee105263e52047c3c10b2a455c1de811b0dfe5a5414095771c2a023c13ad7290b89023e1de811b0dfe5a541e09157048e0b9425a830b00720a04abb8e151fae1d74350912d27521c9438785950b2e189c18d808f0342057c77a8f150fb600bc0778e150b363bf474f85c5273e17048b885231c4e04ac21e87ed0fa61f8408a845102260e6413a9385115e232419097930bde146c7e24321976a1354561427597522f3c2b68bb2811f0c2c0588275031640fcada808f273e17048be8ce485030b942cb84f32b81046e172828102350b961de83c100ee0afc059932e85030f049d487110e1216548ab83bd0d425ca448491252c3a18148cc81832aee0d340a785c51c29046e350875d023619c41e085950b2e455c9d483bd25125cbc37682bd0ad6191417283c10b2e1654b4993a90e120a02172c7110e120a3c19091f6850302c40cb849b082a18948ce833f2651046e1e093a90e221c3c38485950d42165c8ab96ef077a098c3ae867704b2096c12b9259018a241415e9577050215ac3228321069a0d2c4e283f508362334017859b0b82046c71382e50abe4cec0af8dd313865aac5ed8b41154e1fc4bb4432182961694190490587824ea492c8929050d22962cb8925120a1dec1fb827907821a843ae88a50b2a0964b3a9685224a0b9c388817103164dec14782bf0dc21b4c15e86db0822186a49dc8ab17592296482877b014a16544528c4717ea1adc4588943178522962ca89050ef602944528bff15fa1fc461448a5914a2412492c9050ef60fdc1de910f0b2a0d8405290990b6a42e4452c50127162292482c59504f20f0435089052b4a1af479c93db2b0e23342cb8711124a0fba494c19722f524961518b2d121258740b882bd03ee00b424d49058b2e128c6438c5d181e48c491288b7229230f247cc35b03da1e12108c211089a25f4448856b00a2144428780b3041d22a61e086a10eba22442888a690231229635b88b12b322ee2448c75313a121fe2b08c62905b1b045588774904f165c5fa48158f5605422a1c3cb0f762b0442d86f90a85160679685811e79203e24584e30d891eee1e58c8e8f0716b46d447758586054239ac46b08de43ca386c66f0cd2037e06f80c289db053c27647078562054200dc01b11211a7e00d887e8ccb006c64a43b780360eda039c01b00e5192600d8c068c43006c5654605803630c2013c01b004d16ee00d931a8b63006c32445ab803638ba2d3c01b25b9169600d898e8ad7006c94b430580360c1229ac01b2009145e00d8d5289f3006c4074177803605da276c01b0cc9131e00d89de8017006c00544b580362d12258c01b1a09127e00d8d02892b006c39a4491803633f222fc01b19f5110e00d893a8883006c67a4431803633c2217c01b129d065600d81948717006c4b343838036335a181c01b199d05be00d816e85a7006c62b421d80362662107c01b189d07ae00d8c34830f006c905417980361eea093c01b164d046600d8a18821b006c38640fd8036283205ec01b13ed020600d89ee80d3006c24a406780362412017c01b005d014600d8080809f013c028878f0f0e1ddc2c180658b82006c1d8899880a3006c16d80bb0d7a32d4028806500ce2fcc0348a0d19865b6425a801b009e32d40338bf300a21ddc034850f05b61d7c05d88a5086e144435e8695141a19c424a95ff018645a403282eb017a1894b1081d10a6a12c47448a310dc20c0c09d90e12336127c6e98e292c06391c70f8fe70b92459c1118fa2817b0b6c05d929f041e02f2034c6bd00a21e7c3af8cb500ce019403440bd87624c0a035c01b0e6a1dfa034c6952bfe45a4061806b0eee02ec0348109259101ae1c48c7080cf019402886bd0f3e1d7c033877701761a545198acf01fe01a41c4819318e101a634a877f2bba19c2033c05100360b6c05d8a0d161e2b3a032c0510d7a1e7c3bb8cb509a6041ca9d8ace80af015c7cd93ba80af47847774051809e1e249be804f00a21e2400d825d04be4c1cb6b9377076206240b68e2f031624a4017864d047e10bc0fa4051809e1e2498387490e961c543af84ed08ae006c36f80bb096e12bc503841b2e36097c12e88f9005d013e1d8801b05b6015c02795570d7a1d2c05d87bb0ebe259cb0d93bd0d5e4dac02895f50c4a3944b5a405780360b6c05d80570e962834545405780361af434a86e90dda120402b921520761a7c51f87830e2a4fd4032830b1a0e05dc9cf405780361af434a86e90dda120427782db26d602ec169805722de)))) (q (q (ReplayFast.packedGroup 6 0x62c9bd40ff807a449401e80730b2a00ec36087ab0b8a05440c193ed101618b42b98e1481b3311c2b48c630ac22ff201ec03d0b2a165c01d82ad17fe2f4c43a8afc81271654643409189c6168c2e8836f1285010607f8109034100f6020803d0b2e2fd45688251055a0b441cc8e08807b00f4020c03b00822b1c047c5a307c5010601d80410916023c72a8aa4811f591415640418d5a0ac412885a301b100f62cb8bac807709e4452803b007a1af436985950946171402089ab200d010635e83c10da616542e293a90e221c2436a82bd0d761a8402085691c2a065c9db815d0699010638787090d76023c2ab855d042e11d4451403d8d761af41e091e52ac64f2c31d803d00821d4c2ca818b0b8a44941fa8351068e1c84a53408f8ea61c3c3889373294e16549c7403d878247949e586bd007a01062e38197031644941fa81b4807b0f048f280b10166558c35e86a10eba04b40df85950316128c2e29125007a4c1408c8890807b0fd41e0803d047e3ea201ec12d06d2437201dc279114a010401d803d012204bc1e086a10eba024c047930504222242047c8fd0ee604b4a6485030b2a165c002812f07821a843ae91a1011e02c40e1811912921c7cb7381e904ee092409941e98eba19c4ac783dc838700b4149408f87821a84b8a8257011d04ce143828927c602cc05882570c92014408c92f8812716542cb803b04f22294020803d0122001409683c10d421d7415e86e509da15ac1de93a908e64684b41870f07ba5aec2d281a1207e2f6c1564091825a1a846b386eb0dce0af42b5811d025a1edc097875307821a843ae85970b2a1dcc25180910aa219ac29b850f090a19241f8867113d6024c04e971081230b6419691a11b9e0ab46e78773025a1d7404890e1119614dcb6d86130c3502463b9812d0ea61d7404882751d8e14dcb6d82f50cd64ae49ee901e81230bc4759403d8076010445282790d4200f437586e71356359ca808569078232a42ca877321c2238c759809112fa053413a82f11dc23ffa048d5010782359c654859511c6165c3ae82bd04c605ec635813306d206840839421207e070a01ec03b2a02229413c83c10d421d7401e88cd0b2a238c0028597095a05ec635813303424a3ca3c8091294a43720aac4ad283100f62ca85c080770104452827907821a8401d83bd2752165c37382e502aa12b401e415587824ea42ca82e50d421b9c2cb8155119a5d9427985c108e620720aac8fd057a1a841e093a90e2216542cb83f5224a2cb448489a9005a027201dc04104f21e842cb803b00fe01dc15e84f32f0900f63848711242d00ee13c87a10076062c89291910316065c80c403b84f2229402087a10782165401e810b00761d4c19985c311c6565c96f403b84f201043d088a5007a042c1e087730b2a165c01d86a10eba05540d08881165a1c7420c809c80130eb442888530fc61f5c0538009010a044c71141558bfa054c2008edb01fe0bfc2b5828f0dca2fe432484170909042e9db8f2f2f0900f63d083c10ee616542cb86a10eba05541fa834702ba1d4449c82131102042c1e083f5007a44b42e284a31d0505768c4863b051d05563d083c10ee6165401d86a104c61d74b6082e1224a2cb49bd89090306062415f86e5225a0574028845b02361d4c1a085c311c6438413a8e291ba63a7c6fe8def1d763aca08dc2e10e3a0d340e380bc8077165c3ae86a1023615cc9a58569089a1d4c3d0803b2d2a1654448850f0a22192433888a9013a009496483f5268900ee350811b0ae64a9c9a58569089a1d4c3d083c121ca0fd4170834d0076071c484411b8ad21d4c3d083c10d42056c08d802d004a0b8c18c834d038e24241fa411b82aa056c03e933b29e615a43d083c10d42023c05a84f30ad202c408c80b50ea64d2c350875d0dd6024408d83f521ca0c6422795408237165489293610535023e3a9875d034216543b987db110204643894041914a09e41e086a10eba023c3d086e1008215a499d9523029e05543a9897d02b60a0408d937b03d20682140c25705c6596c144411b816202d42b4875326961d7408c811b00560a0438885950536544466e841529260a1465f429b8b8a1572140c3c10d421d74335834d0e6625944e2970727c6106a08dc319005e22241fa404184f2023c37088a507821a843ae804112fa4c1408d817b112204bc108c50f023202c4263417b85b202eca80898906720c4a08dc6e10d420b64b0e83c1260a25f42ca80bb0f421d74085811b02f60fd4108888103061d4c140421187ea0b6421788f9034245a46dc80790c8a08442e188e31d0505eeb0e818b032e4b6208dc19b1db5042e1fa8ff0808309e4452808f0f421b7c3708041021605ec08d81e98dc21e841e086a10eba16543b9818b11025c54143875107ea09048c4834682f70f04892817b03d254dc0cb9715007a0fd42cb8257127244541a341e98b2a170c0f490e082f744943a9817b08ee156439086b482f716542e287530aaa155c2cb8721069a05ec4e2410b8dc21b7c3d083c10d421d7437f94a5227212d42ca810b0342165c05885c521c244940f487530aaa155c5cf84170527095c24d867083d3238c7ff8ee1073200fa0bdc9390ea65b62085c3c117be1a843ae87db0dfe165412c8f1502f60fd408581e90e660a6c140c8e30b864b7a0f4c2470782) (ReplayFast.packedGroup 6 0x44920e7c1c30bca15d40e6c0a3001201c20e1cc0f0a020484397848b0ede20942e480588383140421288e5028a14720cfd30d16e504865aa8b3d0bd62d3207fc4e31679028e05180ff076602ec9ed812118b9066e1fb91948243311c09088b107b21ada090cc4701460ecc07f80bb27b6067c28386fd0b720f642cb8bf5038600240af92c90ace10c457291231c0503fe07f827881472bac0cd8c5d188e1684051800907ae1adc45881210e66165c5fa926d256613f437e8713038229ca090d399123e207c53b8121189907062cb912317e9067e2cb974117e9028e0cd80a315d616d40048c5d14ee56dc47f419b81fe0ee400482790f425ca42cb8bf50b6a0d840cd8a39154a0aac0a8979b1f8d066ebbe8a250fe2298a07fc009188e03fc0cd819f104e122c27181c10cd21a649648a8d1b0e2b9a0e0c49d0b460f8c6578ae715ca1d2c0ca419f87722ac436082c3033603fc4168c47189a165c5fa84e3033e2b741b085b50b46416a0cfc6990e660b0c3c7878b05ce574c84a95f12602103c30081cf06c216d4aeb905900ee404a0cdc0ff0d8232c4626415d8d52122c407881a82432bacad08b5281ff311c53b82b515d61ab412688270cfa17543ac848b2b8a5d12058c009150d010612f8171072100f62d185ad176500eeb4e92b280431b0415a8774802b0fd40528fe4801b095cb06400980121a8401d86c1001a1eacb91400d80120f0400a8717001a07b4a0e8317033635a2006c3c1001200543a687170d421d2cb9187870f1200341898189032604d40d9400d8d420024b9183c1002a1d342ca83b700761b042cb8717173a07c4442800d0c7e1d2c45d84e30f1257fc5f99331059213ec7fd802103d202c200ac00d00120f04350801504360b6447c803d046a05740cd8316807b0f04006875d0012165c3508015043616544e888f9231219c420c849b004a085a00ac0090eba00544e883c112fa0b64006803b0d821a8401e859709e256b402085952e4603fc0908ff90f1e536c1a841218b2a495207fc97d0d8203fc0c187b726760a3412d81190b8205ec09086c10c7e41ec0f49104824316b48ff8f37034e3df200ac009076e0fbc00a40ff817627ac0f8912b048a0a1a058c3cf20d50056004859700761b042788041007a0f042ca83b7016200548f281f1101657d4442897102620c7a058c0090b2e1a8401d86c109e2010401e83c1017616541db875d110228cc71682fd09a60682020c597204600ea01ec59700761b04816800d00761b04004803d03e255ec0e98197014216542cb8041001a00ec360863f0b2e07a42788ffa80831b0431f804109e241f2020c6c10042314491586ad0d025d1447788ed10de21f46f384a918f500f6004819b078200ec360803d1bf246f201ec0090782066c18b82d9061e330c01d86c1001a14fc2cb8bf3228227ac21d8ec9032e0bac1319023008202c401e8eb518a207a42b29078816340540f4902e8083413c0f49034807b226c15c8fb0801b0f04004859700761b043a486bf001a58dc312951108ee4c84ad188372f4e5a62006c03d221a1afc3a4800907821654350859700761b043ae8041260a00346808215050e08e4b4b400d80121a841e0875d00761b042cb8595007a4434020930503fa166c3a483b713a24e4427e80b1032e0a34143825b03a6046445d84e30ba222f445c88c9234a47ac9368c471bce2f3c0068af8816300ec01e910d00121d743a489d10b2e4e441e086a10d82165405d8041076e03fc143812103420c1c05841218d7e1d2444040ff80120f0401e818b03364f2c6e78335113901063a480bb27da202c11b8051237a039c02080ff13a24e44972854517d903feafa8c38807b1afc3a483c10d4200242cb803b0d821d7401e80ff2c6e189423b95112642568c41b969881ff02cc07f8311061e30e4390819b060103feab381cd051102ce1978784807b1a840049723017600ec36083c129221afc3a48595076e1d740f88d0113a2220401e833f065e373c0c980b1033e31c2058c009078225c4350819303361afc3a4859700761b04107850f082e22ec972861d09c6120464b403d8d7e58dcbd3957c80131a8401e80ff00121afc1e096bb00e622242ca80b1054605c405982e719fe1702059c6bf0e920e1a058c6a1007a03fc00486bf0cf21d24b5d88890b2a00ec36083c10eba1e7c059937b23be02c40c5929f280a33944c240b38d7e1d240398889062a202c05980e702420e1c0d04009807a03fc1e096bb04b2222401d86c10d420024ad3828f032e062c151880b279604c46384009807a03fc1e096bb06c201cc12c88890b2a0dac01d86c104c61d943ae82112d7e0e4c0c1818b03124dec95b823d27da202c31681310ae646b474f81c121c209d485c85a31bfa387c178800883831b042cd949122e23f1c0e08fd684231c4438b87210422084c01e83c10eba062c9bd81830d421de407f85df00761b0403994692d7622249f6880b256e18b409883eb1176138c41042138d420f0407f803b0d8200f403994690ef25aec15192fd0a761e3445d91c509c6121c35386c5117a174c2e885ad23fd084607f803d2d760f04444875d27ba01dc03d823d2a6e04c49bd80b103160a8c0628c7083d31b04158843483874e142be848b17e904ce8cd960507fe582207fc03d224a0f043ae80ff0552)) (q (ReplayFast.packedGroup 6 0x67c0dec3fd1ac1067e11b808082d315046c6804900a6017c231953082cf329c11282330456353c6cb8d39067a0d14321413fa7a2343202fc5d90bae148c2a08d8d08c6111a02ec223044e35840058d9680ab329c33940539a36014c02a8d75028604fc67084d319f101560c98ce1027a33e40a28d9300a6329c02a80bb05dd01561b0805380a6364c0a2819319c1014e18d805500a601742ed85d90bae017c67c813d19c205a46a78209102605f40b3416980be33e409f8d75027a33841978d8502fa069468641679a1a03dc3d8808702c7063c65c413b82fa343202fc31b00aa014c02e85db0bb2175c0b18cc900be03bc08180fb1a1a338404581430f6235d440983350412353a02fc31b00be017409d8ca70bb617642eb945527ae464c29185371b1a27442238877102e08240b3416380be017409d8ca70bb2175c06d952528aa4f5c8c985230a6e36344e8844710ee205c0b181679a9e0cd46ba91a1028633820b1c5db0bae082418d80c5004646ca0b0ca0307dd026604c859082430b6c3324111a63a23a207ac3cd049e0e6c9e340a787be12342db8165091e1c0437a86fb0e0606f2038c0bf05621aac26f897f0b5a23ac411924d236a597a00cc97f00e223aa008c0190a0217945b28011093a15d425180f50242029c5a689b9136a30fc0b2816302c21a145de807314e20eac89a81dd199a336c48989111216108c210881f106648942bc865d04e24a1413280a904621f543e487b302220752053c121003215d42518011014e4462090c597002103d600c80110b2e15d42519385014f22bc40f88b1122a067c053927f187e123472a8be700e62a84ad08b14814f028403983a7257d0286346868281131d6415240718eb21234584405990b21eea00cc5e50aea073400c8bc716aa0e8434282d10e5e0594976401996aa006453d85750146317c1d58c19091a2bbc1268994803301cc008c01717ea00445e3812100e20064170872f150a15d40518c5f2b0a2d3a00cc01717ea00445e3807100b204845c682cf0aea028c62f868709161cbc1d3835522ba244c488891723aa20cc42f82f71b8a074c25584a50032316436184088033028412c869724c1005e03881210a02303c2458009011209641da80a715f61094457801923aa4a8400b86971945029e0388009187e04843978c0f00b201c404480a71a26098c50a81f0814f0ed412c8009084a1a1c24585010c4e1cbc2ea87591132224c44b88c923aa4a8491289111bce2cdc33086972bf2074c050815f050e4b34a0282cd0e2e0b843e791970c3e029c31487451741029e96d8c9c8113303c0908071001200445f380591306098c4c381f08033109439785e5115e22b445888c9112e24546f3852105ea1b3a008c07100b2048439780110bce006448580890012503c60840898032242c449887b00b200442f4812103b6179c01a82d100e2098c39785e5091607a40fe8501166e23940e0851d094a035417a846f01ea1f143e994bb014e0224ac040f58012286a00cc059002217a409081d90bce00d403882630bca489400c848b01ea272c0e181fd074207a49a7926d1226059c0b485090415070e07a89cb024201640388011003245342f481d90bce00d416882630e5e17942ea8759038a070c3e785090a1615dc0fe848b05a20e840f4837912260954105d1d50f66129425587d501aa029a0e1c9cb091648942ba86fd039a07a42bf891302ce05a48ea84a5095611b406a81c32975071607a89cb0242016403880110032122c91285e903b2179c01a82d104c61cbc2f285d50eb215d428381cd0f9e07a4295857f122610340b3816923aa1ecc25284ab0faa0354a5d41c38faa21843d9840d098a182c22440f58242016400880712d8600660048bf70bce070a008c12100e20064328801117ee00240e14011838a489400c825304aa1974328812105a21cbc2f2800f139627240fe83a103d2244c48888c9106617c417c82f7083e050c00880f501e615fa008c011297d07f62ba81cc803304842f28575003214045fa820b121607f2105c0190a022fd4343848b1392272c285850902420b4402c872f0bca17543ac8575229a47d40e683a10ece1da41bc891102d220cc4c582f90466050c08a87df100a1ebc3e68609063a0a84105401982420b4439785d50eb2071400c87ce838b01c409085e50aea231448581c51bce07f60e681e987421b3a0e2c1c5001230420e2c3a122c1006609080710032489439d80590bca17543ac857509161a1c8fa8607038a5ab40e6c1cd18bd071634387590baa122c8fa86a50242489416880590c4e1cbc2f283a10d9e15fc68789131222059c0b488c91066379c2f882f905ee272c629841f0286045430f87df03fa07143d7401997ee00246088685003101c660785e5041e07a403841cf8d0e073a107cc0f024215d40f48a7b0146317c89a8913103e568457741e983d22a7a0f8c4250d0e122c39783a70ed20b2c48989111192475444b8de7095655640e081db010e11b406a923883d31a1c09081cf83ba003a02cc059181d070e00c8c1080b304840e181cf0e5e122c2718058839f070c09085750bca073462f867d0e5e594c48988b52b8630620e1c1210e5e070c5fa8687039e317c66683a70ed2244c46485ed03a60e9c3b4890b18b229ec34b85750c5609641da828f0316) (q (ReplayFast.packedGroup 6 0xd467c8d1b008e03c407b813b19c1011e68d804700a6060c686405383263384029803519f206940d38d851b2a366c01a8cf9008a176c2ec878f032e32e404387b10fda0d8c0954053806600c40b18ce0808f00dc6c4803519f2148c29492f11b1900de0238d93006e076409f4047808e363c23f82911a35011e2ec85d5006e119421484a11972065c68d40379a36219401b805500a6364c28d804719c1014e436881700be21a43ea885710ca00dc01a8cf9008a014c2ed85d92836363c57880cb01ce036c07080631ac2332465c805d045e08a405580851a9e35d469c82630f5e0d3c0788ce080bf00d467c85d708ce1194234845d1b26363c6cb8d8d02b203a429c85b10a62353c6ba86cd1a71015642b87e9006a33e402a93df19c101564328037008f00d467c80450bb617640c7817d1972343404380f70f5d00d602a805f00aa346c1418d0d01e600d46c480530bae30bc291804710e649a46c685411b26146c99c81d8808f015468d82831a1a03cc01a8d89006e176c2ec881103b2364c2a08d8d0092070a01acd1b0102343402a84d319c200d46b08ca7029630bc993802b0052008c0238d9700da03446ba8535101a55943f28094808f015461785230296134c6708033006a35840238d8f01ae17642eb85d5046211b436181690c5e364c46a85c910e2365422393f91b190346011802900563384653806d1aea14d411781c52aca34e204ad4e71a7101b6288836500da1cb43a79520810301541418d1a808f01540238d9308f246cc01593d2808f346c23c80351ac2015402985db0bb2052c668828301d2087c6868c2f264e134c01180ef020a338401980811aea13e44f48d971a9e11bc02380c51992033c045911281033384011821f0bae17540408d97048214e469c8d4f05e6081c14c80c51991020667080230a4611e465385d90bae11bc09788d511ae21c44048447038a363469c8829096e17e202fc4d319c100d601a8d9b096e0a2a01acd1b012a35d402a80d11b2611ec0058081033e365c71b823d1a724cf401a85d70baa017c0b48b6710ed0346073814b012a35d46c7805308d6041c8e580511a9e087c122823d008e365c69c812f006a229c43180630992034465c8c0b1991041e235814b00aa17642eb847d08e2365c6c6812f2a26235204acd4d00ab02546a781d5029a041c6c48055043e089c1118d971ac207040c34055837a338401981071b12075404a8d4f008e01546c9831b00a6176c2eb8209100a205c0ed823f039a35840f08d8f08d64ffc3e38cb901a2059a0f0c47901d600e20e6c1d503b608fc18d85db0bae02546a78209100a06f46708033020e362402380551b26014cab98d8f08f207320edc31b0bb6175c04a8d4f0412204c40481071b1207540a680551b26175469c81e104c6076c235846f1b1e365c16982471ac212ec1348cb883b70c6c2ed85d7012a353c10488131012175469c81e103aa0cb40de83171032229c40b8ce10066041c6c4814d008e014c3e380cb09f2365c31782b72d0635820dec1d5012a353c18d85db0bae175407d91a127fa0bac69c8221230d041e083813f837a3382083c0551b26119c0ea83311b0a02546a7831b00a6176c2eb851b020e21b442b88170fd208241068223053e358466480dd256a04fa0eac0951a9e01546c9831b0bb6175c6ba82250412204c40881bd19c207546c481d988ce041a0eacd75012a353c112831b0bb6175c1048813101206f467081c51a72373c02a8d931032229c0978d9708fa17dcab2802d086d07162ed85d505e6078a0dec1931a3504be2eb85d5046611bc3184095867e361419a8d75067a01546c9831b00a6175c2ea80951b2e08cc237863111ae229c431881110860d641fe82eb1a3635848d0814b01ce08dc670805105e634e4481827d1972041c6c4847108f236346c780490991041e2ec85d50a3610aa04ac33f1b0a0cd46ba81bd03aa04bc09682d31b1e041c2a48d8d012a034406a81c4820f01546c981d5025a0b4c6c7846b0a46041c11d83351aea0d1419e8ca70bb617642eb85d5112219ac8d0893119c234e417981e3100e21c42238d8d0382279a0eac3351aea0d1419e80551b26329c0ea866b13a224c48d08d3919c20bcc77041d58e1e0d14653896b1a3507366688d1a838b32e40b3d3cb1991025602a8d9308c2012408383351aea014c65385db0baa02546c489530f0a34e48d0803519c21f1417991ce812b01546c9846100920c6c02985d90baa00dca688063107e215c215851b06b20254670410784760cd46ba833d194e059c115822f020e34e46b081c70c2a07540e6890303ea05240e280790c7a0b120eac0551b26151c0968d9505a617246c741cd84fe110caee41c580a207060738d1a80ab053c02a81c11a9e0cd46ba8167046614dca8b8d968383015465382250442089c0e08d751a72365c3a985370a820cb424184f4838308941138d752a32365a02acd1b0636176c2eb81c11a9e082440c88670bb20154291853d0a8236546c684450896363c26692a51991015618d85db0bae07046a782091026011c02a8ce10066176421f8d0d01e6070e3d88087032e32e20e0c33f1b0a346c0e0843f1a1a47040d48cc88383346c19f8d85066a35d402a8ce10066014c2ec85d70a4615046c680490382362422e844710e22e5c3da41c188f6) (ReplayFast.packedGroup 6 0x12440bb86d90b1e00720a4c04f0176052203ec2db017601f4027895d02934f6c2cc40bd85b602ec18890df03a1027616d80bb165a02f40f3911b2b5901f60cd809d0d2e0b6c0a4839300fa1d8c37289dd2b524c14b8a81ed017a03940c2805111222fcc189409d85b605241c9919500fa078c05d876303be13bc0ea89dd0b1a17149b0809d0aaa143c50191a683ab05240ef84ef0efa0b6c0ea839283bf077c0cdc19b0efa0b6c0a4839300fa02ec3b1889110f202cc0fe81e503ed07f62d3859881671d8c44882db0726465405981d183a207de0b88118833705240cd41df8ec6052416d8393005b1b4436c87db13ba1b7c503858d09e60274208807f031200b49b683168293046c05d843107ee4d6c12f825d023219dc03e82db02da00bc97c81df01d2052402841df84be09749ad816d005e05d405d8431023219dc0ef8597094617143d3900683bf4be42e284a3181213ca0a4c17d130208fc189411b85b603ac0ed973880fb0b6c05d807d01fa1d3c12f825d023210c412c867703ee01d403d811b26b607c40ab93032c1e2804a90812b02da00bc20d854b0946401a08dc07d017610c41fb407d83ee01d403e82db01761d8c8ca83930292077c1fb81c70ea602cc4bd811b0c76061436e97150ca6462a0efc2db00fa01d40a481df0335052616d8393232a581c0a4897a83ef01d403e82db0dbe1b640f88153038e0c5c0cd807b04b209749b684b7095907c608f897a839300b401281c9093627720f1c2db040a532c18941df838e4dca0edc2430ead072e1898317047e547a0e3c35b06ba0142019c04500662c1a0d8c3c52da104066c58b128003161c9c7800081530b9c8f4402b832e06c412c9715020200ac38b839303961e940c1917a8057072c0d8828704b25c5408091e52882076c05481c72332238431f87a503be00aa0e3d5ab0312076a054c2592e2a4794a2082870ec6189c0f188e10c3a46640e380bb2b561ddc08484170151078e0ed81e3055a07a60c495aa83c706c408082592e2a51040ec8c9883b70964b8a9441050e47940e5897b2332238431f81b10202076c3d281df0015076e143944123ca0964b8a81cb12f6466447081b10202326415681d9874e1e9400541cba8820964795828729de0e4c08081d483630964b8a810123ca5104b5c81cb03b21c5c3a587890e920e4c90881db036235a499841b1a8be05f44bd863f0362326400581e1874e0ab20d8c1df218e39ec0d88f2683bf42ac0a841db84b207648f281cb2d721c5c1c9874b24221e240ed95ff1529076e0ec91e503961e248bd41d9a3ca0964b8a81012df907560ba8598839b17d484841cbade24c4a0e2c30f062e0b64a8f41c39dda37847788efb1b823b9200ec75f003907067ef860f1fc106f619483f6833f080474241918ea605e20c7c59f12da4cfa0c3d50118d606820b4c3d9276613744588bf524da1a2c37b86fd26dd059e1e183e50015058e2c18066828f50acb6286ee828702ec1948dce827f289c480413b87b60dea091c123039504be2cb88ba8257200c4aa41078e361a7a082c75f05f904063b1937a801f1a1c00740fb88c21cd207bc6750e1903be1c5807281c30a1c6df40d5a72e239a068c1531db502ae0218934815305c4017408185060e3c174932680db1c241a4406389a60644993405d9e623de40d390d6809304c409b8511020a24da01bd1fd0341002e070800b1fad00ae7eb817d00173dc40058f29034600aa005c00b1fad00ae6138e7c80270a641f3400b8026001400590c521821724864401383063dc400590c90356541c73e400b9fae034484980e11ee200ac29e81df29c63b3c0a192a321760124a7690c10016004c3f38e0e8017424c112822f046608ac01b904520d2432c814800b2169004e0099127216900ae7eb802b00ba383c06a8005218100ae0158e0f00bb065c7eb402b81a2424c862814701c23dc47eb814b010242ec2a680632a7a540401580ef1d9e4f3c86080a900ba128485a806d006e1f2a054d2f12dbd02060708f71010e00c40689093218a051c7eb814b29b6367c02484610102109c8cf87c70faa1f9443194bb0152098c24e80ab010a3b3cb6f94e72c9e40a4175938d087251ac86585e5208a18343184085aa02021426940ab81a2424c862814708c200c40248081233e1f940708f711fae4f440c98ece810303847b8808701a2424c7eb814b045e08cc040803720d2432c05582d3218103467eb80f701a242ba07bd5371e9d03c619a823911f600a410a40d181a239f407081a91ee103860c18fd681a347047eb40aba16a5b7c6aa4095a7960682010c263004100de849822b006e40a2042c891234102060a480fb1b3e0894119822b208a432c81489311265018e2358063279e430201bd0931b3e08941178233208a41a401b90ca80db012497890ba80c7118423390bb081e42d2005c1c71262367c031800b212655d4857806d02121c8c7b881a51e5101b619b861680c724c411e8d9f02025082005c00b218a051c1a9846701de008c01581c7083a08f476785352dbe51ac0fb827d0bca018c860806d093a1b8a036d3390859018e70781c703ee1794a35826309d1017e0a2803308d6323202eca0f27a101563608d8280a7280c2694047848217dcaae8fda806f3f6c0158952806b346c01b8d89006a364c0ac96da806b))))) (q (q (q (ReplayFast.packedGroup 6 0xec02682790b2a028c0048a7704262f0a01dc2ad049a024c110803b01b20efc9ed804d8a4609e409785610b3a013206cc24d012600ec2cb85610b3a487c607403b849a165c01d822101261674291800917ea4acc459850504760efc12280d927d509162ca82090b2a028c9ed8ac707c62f0211dd2b3116614142ca80a3001228e406c8b248077024c01d8bf481b30e6c441405986ea0162049c59701b2024c11d80090b2a31ec5438bff04f2138c62392bb25ce226432a88b5239108ee2ca81478f42321a06cc0930a4600242ca80d9048a45640a38b591666311c11d8569124d0916004859503f9036612280938b2a321c12980d90b2e024c2ca8c470e6213fc16882eb0eb6002454382550d7a083463e85d710d6453c4248b910362508a12ac009040b081413c409385a200242ca80930f422a1c037c06f04f103662cb852304a609540048595188e15845438c87055a2ffc2b4839b0f420efc13c84e3056a036445f906484b70e6c12782b5236e1ae442581d3116a471c31386ca84ab1a64b9182ac84a7165c3998523001216545ff8a8717a6321c34783b927b608ec13c84e315fa5aa447a87bf0b52172a126c5230b2e328439f8c9f001216540518c4714ee2f0c283839b061109268998996848b0bac2ca80b084871d1c39786f08483170c803423d986e0a3211dc59510fe311a11cc5a9046f168c631420d8e661a6410642359156303a119cc4d14ee2f0c385824f18c2508a033c0670c9108ae3d3874b0f3507aeb8581750b0a07aa086c0bb260e0434ad54227873a211c91a927d0df21daa112c9a525864822110c0bb0559087e36087ac842b138c103421385a201be03792650f7508462eb8742841f175c3588088841b31fcaec967e84171d3c63f420981462f1a103c5a30f8649b2102c6c1058628b40a841fb9dd639040d78fba82d30e640b283cb125502c60588bd300122a1c63d816915fa4d2432b416982d2321c3a683ed2e525aec17083b916c2567cac595d105ce05c40b68a2905861e2c82a802f03f65294ad18205269a187422785c0840b1d743b9869a83f72d6c8d08eb882d30d8485c8169190e00241dc81fb0f1e1e542cb80a303fa1a4cb77800b21360e94546842514b507ee1b083b9001256940fd82c31f5107ee1dc80092b4a54dc9ac90b906c22bf451483d520ad05a60b490b906c200241dc9091074a2a1a0b4c5ad001242e41b08a67074a05a4a9b83b903f640740ee8c2482d30e941dc8fb8816302c40b48ac515f905a61b5816884030f341eb8ac682d305a45ac4147887655ac0a341fd858628a40a841f985861c1a0fbcaa9168648cc59a41f18b2a028a0f4c3cd0fe505a65e783cb02d2508c42591a515f24ec4612416980122a32084c5b902d1019e01480230212019a0f1d6152586466a0efcfcf117e3eaa0eac755091247c43b841d185aa0f4428385b302ca4e8c3fe84b283931a74988413f827e05420e3d0910f1e42220cdc2dd2b5a079c18882391739061e9389144830b0ec40be81488247048c78b8f190a4a3c4a0bbcf4902c739040d58fc282930b6c836413d9ece39bc0d18f18827711acab6411f8a6e224208dc0bb05f619aa085d42d240a1ba200bc017192503b65468c7b02762e62074cbf5073e2ffa072c67b0b21038e3d5800a813b0f6446f405b8622091c5ce4001813a0b6c03e805b204e0e4c813877d0ec6385400091fc806704f4019409d80b64a7416d807d204e0e4c3778189062635eca8f81c7258603b202dc09d0efa016c02785990312037e16d91cd01761d8c1c78393280a124433b81630f2619aa02dc07d013a0b6c0ed877d01761d8c06f8571173a06241c78393280a06f4334867704be10c40b1805a81bf02740f4809d05b64d7403e877d05b60c4407280df0712178c0fc80e32c3617dc32685990256061c8ce40e5813a06249ad40df85b6076c4ed409d85b60c4c0ed807d0176037c35e88f301ca0d9c5f9961b1a661a5c04e86e722de1912072c2db0626076cad5961b06cd037e16d831701be038c0d040df85b60c5c18981db00fa02ec06f9307232a586c16081f900f250cc1b3863b0862575470a85870b85037e6b882db0626581c95b921880fb0b6c3b1802d0efa01f407581db02362a3c1c9858d095e166203ec0df005a01f40f182db01ca28048ca8393031245ec91182eb1d3e002c0a8818b2012400c75b8efd1c0208c4237804501a6459a072c02d01be45ec08f807d09024a94074830722f60b6c175800b02a20fec75b8e4f1fca488c77e80070fca1f5c0678e0101ca062c0e395ec819f033c8aa40e9a54a00b406f811f00fa0b6c18b95010b8e486206fc0e9283245a40f8402d823e01f40168ca90f4d00b608586e500fa00b44bd9501254a04ca016c10b0db21b4403e802d2a021d8c0c480df18e100b608f87a70b2e5bfc08f807d0f4e165408582db0dca58743b185971362068492d8317047e1b6436f9569005a01e40e4936d2602050c0c28602805b08fc36c86df05b61d8c01681c704ba11e49b6410b8dbe1b4408f82db0326042c189411f82ee05240cd878902ea047a0cdd6d702910616b0483fb279a391208fc1770e9a047c16d86bd009e1d8cad583930cd2046c50089ed090245ecaff84b50341047e0bb874d05b641b408f941882ef1d8c05d82db0cd605242c18513247a) (ReplayFast.packedGroup 6 0x1c8caf140098b2e003c0048a5f002e00443a5800f0012165401d801918920ab4543895b2c8a2a3405e8a508033006413c403b801e00ea026c5a309be2d1a00cc00f001216542cb801900b2028c0268bf480b3165c00c8501042a003c0048a5e809b02445254011801e00240088a80802f003c00b803b801229da00bc019002e00ec1e68d430b2e08d201dc00f0012294400b8019001e00240f883d90d6e22c457d8a6c8033003c0048595150d005e0078009153d003e007801718ba003c2ca80a3178630541cd824f0b2a311c01d8597077e31245fa803504f21a3c15a801880771654623848d055a165472a8c46802f003c2ca8c470146165c5fa8bc3049e0e6c1e683091a821c14124400f8b2e003c0088595002e00ec6318059009a1a642ca875d18922ffc5e982790d1e093c1cd82b504b62e44448850f0e6e074c137881f10ba1eea02cc595009a31245e985950eb6093c5ff8c7b04f203e4614404d8b2a2f4c2ca8bff190e03d4614403b8022003c00b82db077e02ec004859518c62ffc01d8c8718921d2c49b8a29058601340bc812717f231ec1f68425030a3eba01dc011001e165400b8c6317fe0efc05d803b0ea610c457e804d0166195c53a8c7a807700440078017077e1654631877b01260f642d78bff05d62e449bf87412b26057c0b88189031616ac98a892112460d4c2b187bf0ffe217c46985d1036e101c27282b304d600cc6ec40178b2a005c5998b410fe22a9a00bc0090b2a0e940588c6317fe1ccc00b803b17a60ee402c93db04f20ad427182c320c642840ef40598b2a02c41d28c870f565ccc63e80591246217c8ee8afc80b3321c251924a8077165401d973318fa07a40a3403b85a201ba00bc5950162455c1dc819d03322f4c168806f0b2a005c42591d517fe1a3c01d841d2a9e30a201dc595002e212441980b10e62002495c96af0c7a074ca3592012f025a542b9893f029e4dcc85c4017a9d22bf2007c0d900b203b401d8011001e005cb948af5011e09e200bc5690b2a246c47185c313e5003e06c805901da0ee401d868f091614042ca810b07da003c175801709462c4c65889390af2243c64d400f8ea60ee417082ad0442013407e8c93001e02ca085c75305c20e3c220812702be1cccafc88b310be0ab41d281cf19262c0cb9483d52c6609e2076d2770075036601d9589007603645f282011a8503a6161813e81b3016401d848b0a02168c2bc88af1166469428280e90e9a236462483c5055a508c5dc93b1158d016601d850100b2036462480e8801f074c00740d980760364280820709b230f2074c21504f103661f48d4280b300ec280800900b21684ba088b112420ab40e786591732492c0ae8279041a2e6a02cc059055902f62ca8d3f2b0d016601d81cf074a1a3c24587590012165402c80bd0f42002c06c83b901da2f6206cc3a50f42002c1b0868f001216541068d3f033203645c08b751736093c10740d986aa3f1a05ec00919262e941068c9b19222c4a02cc2790076138c2808206809b1a640ca403b809a00ec156893b077e02ec6078bad27b60e6c13c85a300b1013601d82ad077200445fd8009009a02f406c875302422b5206cc01117f60134607801117f6013416d83b916fa0f4c818815f2bd902f602680bb017a4b242188566817b02f402683b90a02057c0c4897b01b21d4c0908c0e81b30d4c1dc82db03b600249ab95ff22b21b4c36d9739090e46542bf83c51166354442f96a516fd02f61dc8093009a0b6c05d881500fa02f402580d9259210c499a865f039503661dc804d102a01f404980bd00964d2ca79875d031225eca8f811f256a466a05ec04d0239024e16d80bb0326060c0c88148809b0b6c05d83b900121d2c9ed8937043a05e407e82c314ba0fb40c28171031202f408c897b03ca547c1b38d8302a21e3c025403b809a1cc4280803b04f2168c3118bee80770e940088bfb0772024c01a8c0500761a245f7889515a1024e3ac8093181e5ca45be832715a1024e1d2873d07c22b42026c39f175900ee17580090416300a008c24d012600ec02680d90b2e16742918009002229dc9f591b914bd0046291804d049a00ec00887a10ad21af41758693001203642f2810b0b2a0e940ee80e90772028c2b0902481d3093404987590a0e00ec02680d9025e07741d280110a461e842b486bd05d61a4c00485e50216043c2b09025033203a2087c6bd0f42002411981b1171503a60ee8f948023036417580110125036608780d90b2e07fc2ca8c032b0e0ee40748bac83ff00242cb8a5e821f0bac0498009093a043c5468a9f2b0e0ee453b820d14a21cc454882d10421043e04992b3116614144568897115e12743ac83a504121e8435e810f0426561c1dc81ff05a2508c93a83c52da22e2c4358b9a83ff1a3c5ee81ff158d084e24e92b3115a225c4598505021e148c3d085690d7a1a3c457869305d61d64004810b189a320c9b88c8b0a3e21ac0ff82d105da2b1c1dc9024821f148c3d085690d7a1a4c1758009201a08341e2810b189a320c9b894230a3e2f6408783b92e523b2c9b3420981264acc24e82eb0eb2002410482130ea231fc649421381264acc34788af193607fc589420985d6084c4598505115a16545d28c9b059e49d44358208842700241068c92825f175412140d98b2e303a026c24d0126)) (q (ReplayFast.packedGroup 6 0x2ec18180b5001a041c38c8937113e0b7c44080691466007404f824b19fe2f742eb86b317b22f0c5e98bb90d0a022201ec1e1073a00f45d681c7053600fc5e188c705ae2f6201ec1e1073a0c0c393803d007e04440e3403d873a00f41d3859312ae2f2493d85cc807b164c6234017807a0e741d48a4f03c2005c0e98bd105520c0c5eb8685176e198c5e042a98b462eb498f8bc083a7164c5d5401783a62f4429785931782005c5d641d38b46174445c89071781041e2888069020d00f601e82b907520e7426f8a48807b0ae41ce803d09be2ec201ec39d057e2eb40f082bd0572135c1cb84df2caa242c9128593016a1a8c1818bb5176600f40e991210552121c32a84c323a6335431386291e450afe15c839d09b62ee215ec39d1e3d0ae633f839d158e5aa447692351e3e594a15bd61b1f51036613480d880a75404363854700a50ad60058f1d0f1e3c92033c6970ebe019c00e42b383263a82151c5010b4620ea120c15f0c8d08e689a82ac843b1b0415041c7838e2f2c1ce821c8457071c5e5821d073a08ac3d18c628457307c0e38bcb043a0e742d6821ba526164c5fd41c7843a08ac57a823907aa4ed454083b504825ae410d95ab055a0d8419583a7038e002a10dc21d15ea08ac63193b51502090411c821b01321af40778bfb263e310a10dc21d15ea08ac9da8a81076a0904b5c8b8f005a222400583a7055a1ddc0c280011f02086a120c22b04b60ad40c1824084572bd410e83d504562a041d492470546216a115c2b70456307c05f8175043a56ac1da96b916a20ab41b0832b04fe0e9c159422b82ea0874248822b15ea0ed452c97ab15010ade0ba82b598ee087457a91250de62a02159ce69225a309c8bd42a58cfe007a0e9c0b5245a223432681d3083a2daa151d235043a4e5c6214237a3d648d46d941879786198c5dc418182fe06048f240fba5aa5dfc96940bda1ee02f407d9100826b02649c341239a0e03b2074cf471f5a06a471f407ba04e0b1c2f1405b83320e4a02bd0991ce206bc78d402d805a015c02d874d01d215845c5405b81d21d343a587170b52016c1cb807b22161e4c86a838f26a23cfc0d7900328be3a5a03dc7170e9a1d2c3c3878921a60e3c9a88f3d035e3ffca2f8e9480b703a42d4805b07621d341b085a900b601ec8538271261e16d203dc74d0e961e1c3c48fff185e060499b405b80161e1c86140578e9615a2016c74b0ad208dc074874d0e961c5c01693af259a1e24908856e805b08dc074874d0e9600b43c485a9025215bc8858dab026a510c2b08acf0b6900b611b807b030e05b40b88057005a060c091402d8e9a1d243a587150e2e0d845f983b126fa115c173879d0cd219bc33b802f0132106c01686eb061617dc02d4123846e145c074874d0e921d2c09183b11f51015e11b807b0e9a1d24b0d91652bea1edc02b4187846e1c5c1c781990365048e1b0818704ea511c091407b8a2e1d343a58709020a0124a21807b00ea0b0411c8f9685430264102429f8762000211bc74b0b821c5c3c987870b0e080c1c781992651080e98492c3072903a63a5821d046e1d2c0748a590e9a0cac101829f2d3e216c91a92bd15010a7e1d483a71475080e07481e1040508de3a5874d01d22c741d3823704071c5c1da8203262508de3a580e914b21d3452397ab157103a63a687490e9603a2101c789001503a65c7821d04062fec027809901d24c1c3c880ee84372a046378af504f234cc3088c6c84070f441d8820300161e1c3c490ad0a2e08da101c39704360ea414f8a81171e31bc57a95ab260e080c0c287891f4d0a7e1cb8b2f075216a416d829f148e56ac699970b02be2e649998b90853f04a41e8829f0f261e247a0429fa6ee0614777429b83c21c641ce8bcb16ea16a43a3812913b22f0a088d43b117247ac91a81108483238c120429385c20e3a148c25b0015097612e8774851f113c713415b8906056c028422b87621242004c0090455076600481d8806f002401b40a180120282146c0090fe90a2e0048a9a85130024852428580120f9205cc00901710a0600491fc84ff002488e427d80124c8a13bc0090f3509c600495fc84df0024ae7426580122b2212ec0091531096e00487a684ab00245bb425380122e4a126c00915fd09260048aae848b002457b424380122eea11dc009184108d60048b4a8467002454e42218012303210fc009187508760048c74842b00245f1421380122f32108c0091909083e0048bd4841b0024632420b8012317a104c00915d9081e0048abe840300245c141ff80122e8a0f8c009162107a60048ca483cb002457041df80122c520eec00917cd076e0048aa0839f002461541cb801232220dbc009078506c60048b72832b00245af41918012290a0b3c0090b3105760048bf0829300245694147801228ba09fc009151104be0048a82824f002453741218012294a08fc009152504760048b04821f002462d410b801229e207cc009178903d60048c1681db002439c40d981a648e205ec46d08de43ba058c58721c1025600480950f4e028e7f29007035a3d5a04ac1b50366028c2698094814753f488886bd013300243d6409391ba03242868098811f0024751406f855a0e8493d939680b3002410f403b8ebe31c40da89ad0f1227c200cc00902cd005e2e884cf25b500460b892cc801f) (q (ReplayFast.packedGroup 6 0xabc14e805f027603c415940dfa1a23f9499d90d50b92435a06ec1971fc9030e3f79098815b3e747c48fa51f4237046f5407b80f6037481340a989c6137c0ae409b81d642c204acf87034a3d0203ec0d322d90186218943680731edc377403381320542006c1891bda3eac1838f8b04da0a1c1758f47010e00340b3849d015a1f6442a8011027e05941d6400d9f560c1c1438ded1f1609b40048011078a042c04780df0256076c98b812e801301f47d4803306c2002400682e705b6454401c8fab1dda3e7414b8323157900e6008826e806700240068fa9006601d41ae815300fa0b9ca1b9597210219a4337803900220fec6f68ea91f1609b417a819080731d8c77681af0186390a019c00d1f5201841498095034200cc97b83fb007237b204ac009001a3ea40d080d11e9600441fd812106da3d1a030c06100fb102c006406180120034a1b809b00c23bb40d793091c850186004800d1f520fec0a8809900c20da41ea80112dae0f640ef804f02cd018603b80c50c0500260068fa9029a002400883fb02a237b468b806106d208fc6b48f8b04da0f540a3406181323ea40a680bb04ca01f48ca9335283e10c40bd403984da3e2a019c23f1da900267d48fab001600cc04a800924b500ce00580991be2347c0a6869b01e21c2405d8f9d29f652941b48fd50f52550411f8d691f9a3e3c30682690086047a006cfc91f5a37cc13580111f5204a4757800d00660a140c882e705ea42047c840339f52003489c94a502523abc7d68df301a601840088d69015200e47778215073209241578032801b02ec17581291d5e3eb47f280991be6034c0308d231f5206840e386971ad200348f2930703a60d9c0f380331dde252419c81e083cf02ec691823104463f8c7cf9115066e3dec0f0c58b1101074e1758fad1be6034c030835d029a3b7c7778f9f044600ca0e3cdf304d606ee008823282533eb46f9826b00223ea406882328223096c7f2410780224c3a07fc01125250356008800a81671e3c87f409d8e1e5bd2021ca7700224e5c48a87bf0086027c00c859314c24524538404387b2245c42f89150f7e242c3fd91171222225c39480112522027432b85af0166100c20285650ac61e0406b822f0dfa0aecb26882f00862de2059c5af0ba1027e059809e816b168c11b88b90ba211ac05a88010e524e5c98f88cf122213ac44b888f1a261f24021d56d008606ea059ca6d002202cc4678a76816b22cc48b8db2814b0044052935481672a1c00cc019016602d4401859314a20f2c06a883d117224f451091491445035650f8a350fe228da05ac0b50b5216b453240b58166004405a8a4d261e292a05ac0b50e524fac97440b58166292c51282271172405a00cc0b30022291c00c80b507a2035411585a9097e2e247e98fe1200e24344d681b70f1202ec90d40d5816a006452380b30022164c07f8647031a057c06a8fd3121616b48a69341149103fe52383d1016a02cc00881b707de3f2205ac0b307de291c1e88019016a30bc11585a9244102d60c182a68033291c05980110b7e03fc0db80190f1e02d41e88c2f1e3a04a4526929b147503fe08380bb01fe0414523801107a2044409481991e3904462df822a820f03fc2df878f0f7a08ac52393eb128d03fe05d85bf148e1d7c07f8793196e1e3c2df859b00223bf4094821b14c903fe52380ff0f0e310207fc0bb0b7e1d7c65b85bf148e0f447778129045502d61e88fc88167004401e80b3146e16b49498593146902ce0ba80b307da20d4153819927d615a432040b38e5600445238c811859029648b885f185900f60ba83b101bd005e12c8763112202cc0f381188023004401e81668023005c1cb81e105b6029412c86a3111203bc46d8011245a19b40f681e7005e02d40168ce30eee104ca3040b584b2236c0f680ef0cda48b498386a31a6656ac3b1825b2cea25f43db800127da0b24a308d6b0312050a052c01703c2029402782a0814b00f41d4809f950e2a7c251929914ed00ae52b802a807b005c1cb81750922164c1d3803d013e029405a83a3259a0b8407f8b3d17ea2c5c2df878f17f615844bb40ff814a0e9c07f8aa50fe22cfa07fc0a5013e0e9c5b892db122622d43948017016a0e8c052839702ea12442c28593074e1e5459691c5064a4dd40fb899b21ce2a8a05ac0a50b260e9c1d48a3514724b6c48a9107146d029604f8017072e05d41d495ab01be2a7a04fc017072e05d42c983a9013e56ac52f81750922166c9bb83c50b061ddc39d8781123a48d4ad592db14ed027e2c983a70752027c51a8a390e521b2451b409f8ef6005c034c175224900f600b839702ea12443b1803d01760b6c2998568807b00f42af8017072e05d4248859b0b260e9c1d48a3514721ca49778a36807b157c00b839702ea12442c28593074e0e8c96695ab05c200f4034809f064a26dc596409f8abe166cbcc8b5501fe4a1c96d406982ea56acbcc8b3c807b005c0ba92cd05c2164c1d3803d0e824c5201ed5ab16362c5c39486c91631005e01e801700d20ddc2d7806980d20e74052809f09ba2f0a052c39d002e2f9204fc39d007a2f4a034c017014900f600b839d17ca00f4394839d0b262eb41ce86c9177100f61ce8bc2802f31cc034801703c200f40b380899006227a034c1e1002e00f41ce8397158e1d2c34b86bd0ebe) (ReplayFast.packedGroup 6 0x2be076866a80df4cec095801702a615a428685bf28924d2ca79875f0c8e5becbb292892042071c63891a100de02bc00082c0815f06dc13d81612ca203b2037c1730922068405b8e7f01da058200bc5690b7e19dc99d90ed0cd204ac2b485bf0a1a19dc2c88189289212543a5934b29e6005c0c88b6900a24b440a7855d2ab614342df874b0ebe4a9411280bb10060c3c2fd806f1409005e2b485bf0a1a19dc2c881890256512424a934b29e60b0413992b704ae07148d7828d1f7205bc0359243002e089204ac12b246e15a2039c37d08be0fba02ec25b00ba02540d6807280fb1d3409d40739b6a3de2024c0bb0e320122034c25b247d015e94681ae802f04b402840079ce2426402b81a91ed20a0c7e3400180d256ac1da8259000200acac58129030a066c0868208800301a4ad5818b04b20ed403491951112005ca9d82eb04c60dac00080590016042c42987d710a21f8c03995ab1ad2001c95b80af01ce3afa003c00b01a2054403e8ddf000e378a057c0cd015e380200bc0692b5659841da8171031216aa000c0692b5605c4b3083b5000216ac0be825b041100061da806904b204a4ad581712cc2465405d88890ec60fdc0de80172bba062c1028183000101ce0349661093a059a034c06904b20764094801d03d601cc0b34069845201a406c82ad0422043c28081090cb207fa084c2e1259a057c2dc857b09ee0422117cad115d64b6c0f8422983d203661da80d883b30ed401582ad03b201cc0b3802b076a05d41d18491078a166c0f482210d52138c586410980e60b84b8582290212450a114d39903e1089e0ba83f4844b0a34b044223851a002a10dc02d005604ea0e5c5a3039507f686b81a91d35034e02c802080df04ac0fe817a80d701ac7f48271002216d40eb9663217101ae7f4891904e2004411185b500de00ac10d85ad01a60cac94985bf289201ac5be406f9232088c2da827116ea01bc195874b0b7e0fbc13b40b58b4602d2111c2ad2bd616d413883d91fd216f4829891d246a3cca10dc12b00571b0401542198d82295a03dc07b04f100e601c827880671b040194089811209e2033c06704f1082614f8278840b08f413c401d803a09e2000c00104f10396072827881c71b0407141d98d8207620fecb2d04f107e6360863283ef1b044af404f809e09e2035c06b04f107b64a6827883cf1b0414541e5a75609e206dc0db04f10786503827883a7409c13c41c98d822fa20e3cf7704f106be9578278834b277413c419f997e09e20c8d2a704f1060694e827882f7227c13c4179ad9e09e20adc65304f1054e3bf8278829b1b049f74149a42a09e209dd23d04f104e631a8278826b1b8413c41318dbe09e2097c6d704f104ae35e827882531a5c13c41218d2a09e208ec69104f103f6372827881df1b9c13c40e98dde09e204cc5ad15c500ae07493ed10160b0c0778099005609e407e83c507da295c31683b5111204c4896811d01aa00443c79608823b09340a485a309c6149c7fc40fd81d204a416140ef81d2026401580fd058503a604c802b01de05d407e8ff701d209e42788acd1ebe41ec0d381ab1e16024c73140e98056026407780fd1fee05443c780e881fb05d41da83a303d612443c787952df6471406a8209023a05240f29487048903be04c816681d304d4090818d033203a200fc67f003d026604c8135040a0ed403980ef111248bc090912d05b625643ca8a57243103a677480fd01d104a61da81218056048498396b9025209e40958249154e2a8c33f8011003f168c00f412b84f204ac55d8b95049904ae13c812b03ca0134104412baf22029455b41298746048609a82c302523fdc09090611f560204a2f8f09035e397a090c02b0022051c1d28121049104a6015883516a20b0c9ad8ff7025200440a383a5049104a61c8866f0cd21d8c7ae90611f5606940d48081142638aa090c02d232a19bc04c8798823f415c78381af1cb9046651e819481fb080c063871100ea0122015c0990055030626f85ad09a100ae150802b01fa03042e0817504f203043b18aab0232047c61388a114ae01cc79d8ead02a1047e13c8225233a49ac3ca80c7254a28cc0e491728233222409c40c18ad200b43cb8dad0232030491f8cc51c29046690892c32432295c0c0402b84f207e416d80fd2cae0ebcad592112cc21704ade802b2431042e00883ac81fb03f40ba970281fb4e1c13c802d021602ec3bb82db0762144407e838d2b7a05e44ac815f02e2061408c92190336166c0fe882d12c60972085d38706c209e40858c271142295c0a895431fd2463c85180731d59042e9c3836104f207e41da8fc700160044138410780221e8a049d2c30125005e1d7801681e300f409540eb8a1e0a3a06fc24702b503763a9862081b71d7c52240d980220a4206bc22f0f8e08bc418884106e6093c12882ba816b1ca4008876b122a1efc2e785650ba2245c42f8405080608bc06b80b481a716a408340cf80224e5a061c0cf2586030c90c40cfa47e030e1988fc681830ed4015400d862200346f492f680bf08a406c400382a2037470880d30062030c7f2933b21aa055c8b48f2f01b643441868e85019e1f543e887d30fba037c060819f01d6017c09d8ed100063cc2075cda7045208c4111902b21b24124498861927ea086435740c1861a054406980310182)))) (q (q (ReplayFast.packedGroup 6 0x7c2012c039003201240838b91020e00441e5871909fa00946238295272e24444858915122e225c8a687bf10be59342018405020e00441e58c2913c216b497485d10aca158c27080d68073012400c8039055a041c49e8afc8073084401c82490f7208d201cc5a302ca0f2cb25884d0ffe06e410f80bf03e1006602480190012005c1b5828d0016023425c85bf007600248ff803925f500ee00b900315b2440c2c990228033002400b8049079612e4bcc85bf00320a248018ad9220600ec271859302b9006600480d50a860eec00c4049809200ce004802b002e2b1c1588033029a08642c98ba71ff9012601280490096016c0328bd3078a0144032c3c5002200041f6809f00d65b4c11c405b80960124008802500b600041f6804f013e4ed455b92951569016e02583c5009200945e98051816a2f0a025c0490022012c0288bd31772233c5e14051805a019413b404b80920044012812b0ebe012c000812917722b1c2058a33017e39140cc8e728097075c008809f2f562bf456f88cf15d5012610a821f03e207fc05f83d500020fb417082031c8a5e6c73082ab046500fe7ac86ff1e8900f633f84df0f0500ee26f85ad03f202cc881403980e2193c3258651056202fcb2f975b018100d61078243158e137c15880712686194444587c126a500a60f3824d11e20652012c023005600a40128bd28053008c01a85a3005100d661480230b5a0a940088022805319fc0b2896123ce2baa012c67f030d008e108810f009a087a00bc25b00b20022006cf5b1e0e068c72e40098012161c0064013ae165e6c0e9805a801b00242df859b002e008c3c7800d0026036c320801d851247fc07f8f7e801b309c004953700461e3c3c385bf003a166c00b875f001a38744b58c2f13560014a2a80ed00da00a40bc82168047164c00485bf0b36008c00885dd122a1efc2e893c90b9d008e00485bf0512007400b8575214e3e1401280230441009600b9002804705540cc8193032e440c0058ed91c3613943fb401d803a04ac01196d1065e1d3400480350026009406340358256055c79793b722d254dc01c807912e607941e4862480470024011801322d200962c18972804700243c785bf002e36e406d80250c81007600485bf28861d7c1b095ff22d2004c06293cb0046160c00e8787241d007608d8b00802700242df80130f1e005c2c9801b804a400a009c0090b7e166c00b8385001b0a248ff80110b264a4c7bf4009802e04ac00480270026007401a8be1060a0034638833f00361434b508647126e05cc14680ed01ba07b46b69549036e438200dc009002600342c98017003600968ff8f7f0fe24bea00dce491ea206ac7ff400d802e002401a803b27960c1403e812b00260c6c2c980270ebe006c063912d01260324519807900ee032c0f18025010605cc08e8129025e234421981f52d6a045c10b9139001a3d4414493eb276a4bea006cef3017a3d541188de5007a3a7c0ce81c3015a003409281a70c6e29f201ec03100be1ed47ca87eb1f2500ee049884e806b00240098017006a191c03583611e9209d49528162806b04ac0048013003a164c00b803518e2488c09b84ad1c2a09d401d806a806b002400980170ebe00d410d803d003601ac1b08274806b04ac1f7801da89244440d985e10369006e94693e1012e0692009c0090026066424840138332002401380130e1e1c542c48067011e1c5428a81930a1a515400480270b121c3c0338721002e006c2dd81571b7250640df80791e42164c468852d17f613645328ad7276a08ea00dc009002e164c0cb86ff039a01ac1a6979b28d608ac29685a92a2211540cf80e08027004c0048027002e1d7c2c884990926064c00e801b051a0554a8d86ff211a00d47b690c3035639da01ac3c5006a3dbc73c90bf1d9a068c23580f3056a31544d5807920ce10cc6e380aa806b17247b581ab1ce9007638b874d0f1241b411140138012005c09594490f3e4434888849f0e2e11642c98193033241b41b0828d00d600d484490911ec6423c845828923fe00fc7bf852509960f1c1b8868b03aa2e12004c12b002644440a4879f005a060c00b818b031a2acc00480fd0381004e0c18017002605d42c5875f03120fbc0c68143044a0a34ab480b08027004c635807524224ad419f807d0256516c1a18017087e1d7c2c5858d13e2280c04e828d016202e47d58fd11f3a390c14c92fa8027005c095875f246e5124286884f2d42040c0429607009601d48d3804921c6516c501828d01da164c08e95110b1a060c0c5818d003a3ac405880b9026203dc7d590331fa63f447ce8e431be216b48598012809704aca248017109e48dc28696a10ebe3154025858d02ea05ec0448161051a04b4076809d016205cc2c9811d034a11cca8880510bfe07bc130404b8256512400b884f0a1a581c91b8c55026a04c402582750b1a5bd41ff80b0802f02542b494f3002e037c2419523029e05642df806f2df64a24638406f8b7e14343a5855d025e04aca24875f0fb601bcb7a8497251604e403980ae80df04d42df92b50265005e037858d0ebe15a43a5812b289216fc00b815300de02dc99d850d269653cc00e81750312047409480ed140a07148d7828d1f7201ac5018c00816f15a487694f3070215a42868499092e12c48109765036e071c13d80732ca2) (ReplayFast.packedGroup 6 0x5c004801504b64f2c0028013225a003400880010b26001c00192a5200605440748efd1eae38047fe8045028200c4043846b1afa017c0238f98802b002412d80132612005489693cb0022164c0038005001e171c3b0800300a6153c01b837d125e03b495280e90be635f200ac00900260034002825b072a482417080fb00d63f1a009c009000a096c00a400d801a003a002c01103320024148828d00020012007c0090022003c0c18013033200641488491051900660c981990706200c83640138012003c008933b0b26096c6118018801f0024008825b001e221c113800904b6003c90c80110b26004c256814f1c29004e004801104b6006c04d8593001e4864443800300261644333866d003a3854279807f1e9e3f1c89e80090a3201aa00ec0092a465d94024401b8012096c00792190006006c0a781810ae5006e0048011004e164c12d800f2432221c3b080031c2a12b400980e500f201dc1fa8f4f04123f1c03583431406006c2a980ed02b6114a009c7610e1e1c542868988801f0024008876104b6000c89680570026164c03485910e1e1c542868c23001e006600e910a80274ad4ab490b08023004c00484a30b8a00640c180108033002425185c5184e0024a9b825b003206640c1819324a63d3c4d58e188033002412d84c102fe052c92940138012096c01740118012096c02e80a300263e1a006cd71001300340f8800d003203d40018009188e004400087b901f10066008800300120004006801904220854151825103e10046006800300120844008800d021d00460068233002220ac0f893b1043d004600688b115f6087a006c00300120034008804f02cd004600882ac801b000c004800d18523054b378bb88023029400c400d801a000c004801f052a006400888c115f9007e0c7800d800600245e98bc30b3e44644588915019d002e45b88c3222e217c9cc80250809000e00185af00060f6400580110979002e01180030b260d7c0034003801a000c005801f003200ac1e8821500863c7c560400b803e008400580430465002e006800380b20eec0058059003e00641e8831b00560fbc7f28219000500865358018803f007c006801101c60eec02183b100422ba448b885f0f762f92010c543178d007e4c9801f03be0054158821902a1007e00081f6801b007c00c83d1001a4fa4156400d803e00b4010800d055a00641aa81690b2600a2016c01f004200b407c8243009a00cc107402d80320044016803d164500b65058ac6803f0084050801f0362077400683cb05a2082c2c98c8703962e1a00fc02d000e164c01080a1190e1e8c00f8bbc805b19fc01080a10eda245c42f84e31b52337c04c4021800200840698042804300ac4c980010042076a009d1c103f900360f4803b2a5a004c00680390ad20a2402c910280270034009820f04a6083413e83db006a015409b802d041a16a42b48580806b094c1ed820d0b52001c2718569006a43fc41c90ce806b0834016c561188d004e00680130426024400340138032004c0e88ac68027001c34084e30ab64aca006c03b2a5a02a40038681001a00b41f7801307a200d46d1884501220932016c4890916073a009c253040209540538206801b0164b6a4007844200340038c0e801b2fd4006800900322ffc1e880b4801b2fbc008803c800f001c11080430de62b42003c001127500161428005001a096c0168013000e221c1409328802700b4002825b050a010400683f7007e0b840ba8cad0922012c0288155043a004a028d19d234200da025c8f72c3208740e9404182e2097c656403f805a059a003c6ff03060a4c003402d800a096c0068593007e010437f979b005a001e035800680831714443403f84b60fdc01f802d84b6054425185c507fe00b437f90a8807f5e6c017c4a324b900b62e280c3110d009600881b1074a076a006c005050a0034a2f951b012e32b2006c00504b60a1400692b7256a054489c9174801b096c65680f7043a01ea002c025000a517c006803b00d500360dd8025050a00ac002800900761bfcbcd828300220e9408c82490b460aac08f815104fe416a002c025050a00ac09580092712501441a836100d654dcbcd81f300320f44008802d007e0034002810502961c44260839303a609fc01783a5197a16b411a402f828e04fcb0f8126801b0044006813f0b4600ba01fca130242059a006c03f04ce003201fc03f1ca6068c77f402fa30609fc09e402d80820204a8d8356804b0a140158025106a0d84035802d09a606849e581771c7209fc7e3402d80124efc06d8166804b0a140b8816d00960b9c017802d005604ac3cf800900a2016c03580250b81016e028828502e205b402582e7005e00b4015812b0f3e00242e092c3004a0d840fd82b7234d009628782e7005a00ac095879f00120b8403080250a9a048c0b34051850a05c40b6804b005604ac016879f29c624b41b0806b019207ea025c28527120fb41b0806b1f8e0fb41c4802b001209fc025827503c2059a025d4d929e6031cb024017a676005a024c25b01dd005ea9494f30b0e031c00b919c8073164c01c403b8636006201cc00909c6137c0ae80190022002427184df02ba19fc3b68bf50e522444253802b174e0b541ed822d014a4bac0e48241166100963a980eb2699006600c802504220094024821f0f72)) (q (ReplayFast.packedGroup 2 0x164c0038005001e171c28685230b361d842ba825b0006467429e854d010a005426b800926520cec8ce800107ee0cfc7d3800b0ba222e491a822e8017002472785d10532002a00ac00906763d5c727808b25c2400c7f78ff51d6e03cc0a2816b0ff221843f1844902260454398821f23460402001c011001e) (q (ReplayFast.packedGroup 1 0x4400785c7000203c440183f3000654dc9988c270332161c0318a088007002400785c700220004078880309ce0fcc08840018012004c1b58011001a) (ReplayFast.packedGroup 0 0x904b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33457 : (runProg 6 (evenMask 217) (s33457,get4 s33457 0) p33457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h48 h60 h64 h78 h87 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33457 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R Z7481 u16 16),(R u1 Z4 1)⟩,⟨Z930,(R (R Z4710 u60 60) u124 124),Z930,Z930⟩,⟨(R (R u32 Z1628 32) u64 64),Z5694,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2610,(R (R Z6792 u16 16) u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z174 68),Z3677,Z7679,(R u68 Z174 68)⟩,⟨Z1118,(R (R Z5162 u60 60) u124 124),Z1118,Z1118⟩,⟨(R u68 Z1863 68),Z5833,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),Z7004,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,Z7835,(R u65 Z422 65)⟩,⟨Z1322,(R Z5299 u87 87),Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z6210,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2926 57),Z7221,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4410 u60 60) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1476,(R (R (R Z5461 u60 60) u103 103) u124 124),Z1476,Z1476⟩,⟨Z2321,Z6526,Z2321,Z2321⟩,⟨(R Z3234 u64 64),(R Z7387 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,Z7520,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z5061 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1720,(R Z5723 u103 103),Z1720,Z1720⟩,⟨Z2662,Z6895,Z2662,Z2662⟩⟩,⟨⟨Z228,Z3719,Z7720,Z228⟩,⟨Z1147,Z5192,Z1147,Z1147⟩,⟨Z1937,(R (R Z5870 u60 60) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2788 117),(R Z7052 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3885,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1349,Z5328,Z1349,Z1349⟩,⟨(R Z2161 u46 46),(R Z6314 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2944 121),Z7251,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4520 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1507,Z5505,Z1507,Z1507⟩,⟨(R u48 Z2404 48),Z6570,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3292,(R Z7415 u16 16),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z88,Z3586,Z7594,Z88⟩,⟨(R u68 Z1012 68),(R (R Z5085 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1779,(R Z5757 u106 106),Z1779,Z1779⟩,⟨(R Z2714 u124 124),(R Z6935 u16 16),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z304,Z3763,(R Z7758 u64 64),Z304⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5221 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u110 Z1970 110),Z6018,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2859,Z7112,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4212 u87 87) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1385,(R Z5365 u103 103),Z1385,Z1385⟩,⟨Z2224,Z6378,Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R Z7291 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z811,(R Z4572 u106 106),Z811,Z811⟩,⟨(R u78 Z1546 78),(R Z5547 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6666,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3339,(R Z7439 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3620,Z7643,(R u4 Z157 4)⟩,⟨(R Z1070 u87 87),Z5137,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1827 4),Z5792,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6973,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3803,Z7803,(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R (R Z5266 u87 87) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2039 48),Z6129,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2903,Z7183,Z2903,Z2903⟩⟩,⟨⟨(R u15 Z612 15),Z4298,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5404,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u48 Z2243 48),Z6453,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z887,(R (R Z4639 u60 60) u124 124),Z887,Z887⟩,⟨Z1568,Z5582,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6749 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z7458 u16 16),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R Z7488 u16 16) u64 64),(R u1 Z12 1)⟩,⟨Z941,Z4720,Z941,Z941⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5703,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2620,Z6826,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z181 1),Z3686,Z7688,(R u1 Z181 1)⟩,⟨Z1124,Z5170,Z1124,Z1124⟩,⟨(R u53 Z1874 53),Z5837,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z7010,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R Z7842 u64 64),(R u65 Z430 65)⟩,⟨Z1329,(R (R (R Z5304 u60 60) u87 87) u124 124),Z1329,Z1329⟩,⟨(R u57 Z2100 57),(R Z6230 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2930 121),Z7228,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4420,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1487,(R Z5468 u106 106),Z1487,Z1487⟩,⟨(R u110 Z2326 110),Z6537,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3244,(R Z7398 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7530 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z5065 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1735,Z1735⟩,⟨Z2667,Z6904,Z2667,Z2667⟩⟩,⟨⟨(R Z250 u14 14),Z3733,(R Z7731 u64 64),(R Z250 u14 14)⟩,⟨Z1182,(R Z5202 u87 87),Z1182,Z1182⟩,⟨(R Z1948 u46 46),Z5923,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7070 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4134,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1368,Z5334,Z1368,Z1368⟩,⟨Z2198,(R Z6326 u16 16),Z2198,Z2198⟩,⟨(R u57 Z2952 57),(R Z7256 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4538 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1515 32),Z5524,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u48 (R u15 Z2408 15) 48),Z6602,(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7423 u16 16),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,(R Z7604 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z5104 u103 103),Z1018,Z1018⟩,⟨Z1790,(R Z5767 u106 106),Z1790,Z1790⟩,⟨(R Z2718 u124 124),(R Z6941 u16 16),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3780,(R Z7767 u64 64),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5233 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1986,Z6061,Z1986,Z1986⟩,⟨(R Z2883 u64 64),(R Z7127 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4242 u60 60) u87 87) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1389,(R (R (R Z5370 u60 60) u103 103) u124 124),Z1389,Z1389⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R Z7296 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4585 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1555 32),Z5551,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 Z2459 48),(R Z6686 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3353,(R Z7444 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,(R Z7651 u64 64),(R u68 Z162 68)⟩,⟨Z1088,(R Z5143 u103 103),Z1088,Z1088⟩,⟨(R u4 Z1834 4),Z5802,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6982,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3823,Z7810,(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z5273 u87 87) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2050 48),Z6146,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2907,(R Z7190 u16 16),Z2907,Z2907⟩⟩,⟨⟨Z619,(R (R Z4304 u60 60) u124 124),Z619,Z619⟩,⟨(R (R Z1446 u96 96) u124 124),Z5411,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6466,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R Z3180 u64 64),(R Z7352 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z897,(R (R Z4682 u60 60) u124 124),Z897,Z897⟩,⟨(R u15 Z1572 15),(R Z5654 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2576,(R Z6779 u16 16),Z2576,Z2576⟩,⟨Z3420,(R Z7463 u16 16),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7502,(R u1 Z18 1)⟩,⟨Z952,(R (R Z4724 u60 60) u124 124),Z952,Z952⟩,⟨(R u65 Z1692 65),Z5707,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6855 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3696,Z7694,(R u65 Z207 65)⟩,⟨Z1128,(R (R Z5184 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u117 Z1903 117),(R (R Z5860 u60 60) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2780 117),Z7024,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z456,Z3876,Z456,Z456⟩,⟨Z1336,(R (R (R Z5310 u60 60) u87 87) u124 124),Z1336,Z1336⟩,⟨(R u121 Z2125 121),(R Z6294 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z7239,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4500,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1497,(R (R Z5485 u60 60) u124 124),Z1497,Z1497⟩,⟨Z2347,Z6546,Z2347,Z2347⟩,⟨Z3255,(R Z7402 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3550,(R Z7566 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z5072 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1750,(R (R (R Z5740 u60 60) u103 103) u124 124),Z1750,Z1750⟩,⟨(R Z2690 u60 60),Z6914,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z262 78),Z3739,Z7745,(R u78 Z262 78)⟩,⟨(R u32 Z1191 32),(R Z5207 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u110 Z1955 110),(R Z5970 u16 16),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2818 53),(R Z7077 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4178 u60 60) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1373,(R Z5352 u103 103),Z1373,Z1373⟩,⟨Z2212,(R (R Z6346 u16 16) u64 64),Z2212,Z2212⟩,⟨(R u57 Z2956 57),(R Z7264 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4546 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u78 Z1532 78),(R (R Z5532 u103 103) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2412,Z6622,Z2412,Z2412⟩,⟨Z3319,(R Z7428 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3601,(R Z7626 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5112 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1813 u103 103),(R (R (R Z5780 u60 60) u106 106) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2725 53),Z6947,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3789,(R Z7786 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5255 u60 60) u87 87) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2001,Z6078,Z2001,Z2001⟩,⟨Z2893,(R Z7144 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z583 68),(R Z4252 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1393,(R Z5378 u106 106),Z1393,Z1393⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨(R u121 Z3040 121),(R Z7302 u16 16),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z859,Z4604,Z859,Z859⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5562,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R Z6710 u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3372,(R Z7448 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3642,Z7664,(R u68 Z166 68)⟩,⟨Z1101,(R Z5147 u103 103),Z1101,Z1101⟩,⟨(R u68 Z1848 68),(R (R Z5811 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z6991 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3829,Z7820,(R u1 Z389 1)⟩,⟨Z1300,(R Z5277 u87 87),Z1300,Z1300⟩,⟨(R (R Z2077 u103 103) u112 112),Z6178,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2911,(R Z7194 u16 16),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z633 78),Z4354,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1461,(R (R Z5416 u60 60) u124 124),Z1461,Z1461⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6490 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7361 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z908,Z4690,Z908,Z908⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5661 u103 103),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2585,(R Z6783 u16 16),Z2585,Z2585⟩,⟨Z3427,(R Z7469 u16 16),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7510,(R u65 Z23 65)⟩,⟨Z967,Z4730,Z967,Z967⟩,⟨(R u65 Z1703 65),(R (R Z5716 u103 103) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z6875,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z214 65),Z3712,(R Z7704 u64 64),(R u65 Z214 65)⟩,⟨Z1135,Z5188,Z1135,Z1135⟩,⟨(R u117 Z1917 117),(R (R Z5866 u60 60) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),Z7034,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3880,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1340,(R Z5316 u103 103),Z1340,Z1340⟩,⟨Z2145,(R Z6306 u16 16),Z2145,Z2145⟩,⟨(R u121 Z2939 121),Z7245,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4506,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1501 32),(R (R Z5496 u60 60) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6562,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3259,(R (R Z7410 u16 16) u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3575,(R Z7577 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5078 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u106 106),(R Z5749 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2698,Z6927,Z2698,Z2698⟩⟩,⟨⟨Z281,Z3759,Z7751,Z281⟩,⟨(R u32 Z1202 32),(R Z5213 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1962,Z5989,Z1962,Z1962⟩,⟨(R u53 Z2822 53),Z7083,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4190 u87 87),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1377,(R (R Z5360 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2220,Z6361,Z2220,Z2220⟩,⟨(R (R Z2998 u106 106) u124 124),Z7280,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4551 u103 103),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u78 Z1536 78),(R (R (R Z5539 u60 60) u103 103) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u15 Z2417 15),Z6642,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3331,(R Z7434 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3614,Z7637,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z5128 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1817 u103 103),(R Z5785 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),Z6968,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3797,(R Z7796 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R (R Z5260 u87 87) u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2032 48),(R Z6110 u16 16),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2899,(R Z7166 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z590 68),(R Z4270 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u60 60),Z5391,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2239,Z6426,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7309,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z873,Z4634,Z873,Z873⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5574 u60 60) u124 124),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6733 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3378,(R Z7453 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,Z7673,(R u68 Z170 68)⟩,⟨Z1110,(R Z5155 u106 106),Z1110,Z1110⟩,⟨(R u68 Z1857 68),Z5816,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z6998,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3833,(R Z7826 u64 64),(R u1 Z404 1)⟩,⟨Z1313,(R Z5286 u87 87),Z1313,Z1313⟩,⟨(R (R Z2081 u103 103) u112 112),Z6193,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2918 57),(R Z7199 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z645,(R Z4380 u103 103),Z645,Z645⟩,⟨Z1472,Z5430,Z1472,Z1472⟩,⟨(R Z2316 u46 46),Z6498,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3206,(R Z7369 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z915,(R (R Z4700 u60 60) u124 124),Z915,Z915⟩,⟨(R u32 Z1607 32),Z5676,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2606,(R Z6787 u16 16),Z2606,Z2606⟩,⟨Z3445,(R Z7476 u16 16),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3477,(R (R Z7482 u16 16) u64 64),(R u1 Z8 1)⟩,⟨Z935,(R (R Z4712 u60 60) u124 124),Z935,Z935⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5695 u60 60) u124 124),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2611,Z6803,Z2611,Z2611⟩⟩,⟨⟨Z175,Z3680,(R Z7681 u64 64),Z175⟩,⟨Z1119,Z5163,Z1119,Z1119⟩,⟨(R u68 Z1864 68),Z5834,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z7006,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R Z7836 u64 64),(R u65 Z424 65)⟩,⟨Z1325,(R (R (R Z5300 u60 60) u87 87) u124 124),Z1325,Z1325⟩,⟨(R u57 Z2091 57),Z6214,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2927 57),Z7224,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4417,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1481,(R Z5462 u103 103),Z1481,Z1481⟩,⟨(R u110 Z2322 110),(R Z6530 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R Z3235 u64 64),Z7389,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7521 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R (R Z5062 u87 87) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1726,(R Z5724 u103 103),Z1726,Z1726⟩,⟨Z2663,Z6898,Z2663,Z2663⟩⟩,⟨⟨Z238,Z3721,(R Z7722 u64 64),Z238⟩,⟨Z1151,(R (R Z5197 u87 87) u103 103),Z1151,Z1151⟩,⟨Z1943,Z5871,Z1943,Z1943⟩,⟨(R u117 Z2789 117),Z7059,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z493,Z3886,Z493,Z493⟩,⟨Z1358,(R Z5329 u103 103),Z1358,Z1358⟩,⟨Z2189,(R Z6316 u16 16),Z2189,Z2189⟩,⟨(R u121 Z2945 121),Z7252,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4524 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1509,(R (R Z5506 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u48 (R u15 Z2405 15) 48),Z6577,(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7420 u16 16),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3587,Z7595,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z5086,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R (R (R Z5758 u60 60) u106 106) u124 124),Z1782,Z1782⟩,⟨Z2715,(R Z6936 u16 16),Z2715,Z2715⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3764,Z7760,(R (R Z328 u79 79) u87 87)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5229 u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1973,Z6022,Z1973,Z1973⟩,⟨Z2878,Z7115,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z560 4),(R Z4222 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1386,(R Z5367 u103 103),Z1386,Z1386⟩,⟨Z2225,Z6382,Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R Z7292 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),(R (R (R Z5548 u60 60) u106 106) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6670 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3341,(R Z7441 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3621,Z7646,(R u4 Z158 4)⟩,⟨Z1076,(R (R Z5138 u103 103) u106 106),Z1076,Z1076⟩,⟨(R u4 Z1828 4),(R (R Z5793 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6976,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3806,Z7805,(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R (R Z5267 u87 87) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2044 48),Z6130,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2904,(R Z7187 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4301 u60 60) u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5405 u60 60) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u48 Z2253 48),Z6454,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7343,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,(R (R Z4640 u60 60) u124 124),Z888,Z888⟩,⟨(R u15 Z1569 15),(R (R Z5584 u60 60) u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6763 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R Z7459 u16 16),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,Z7490,(R u1 Z14 1)⟩,⟨Z942,(R (R Z4721 u60 60) u124 124),Z942,Z942⟩,⟨(R u1 Z1663 1),Z5704,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,(R Z6828 u64 64),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z186 1),Z3688,Z7690,(R u1 Z186 1)⟩,⟨Z1125,Z5179,Z1125,Z1125⟩,⟨(R u53 Z1879 53),(R (R Z5854 u60 60) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),Z7013,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3873,(R Z7847 u64 64),(R u65 Z431 65)⟩,⟨Z1330,(R (R (R Z5307 u60 60) u87 87) u124 124),Z1330,Z1330⟩,⟨(R u57 Z2102 57),(R Z6234 u16 16),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2931 121),Z7232,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4470 u103 103),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1490,(R (R (R Z5470 u60 60) u106 106) u124 124),Z1490,Z1490⟩,⟨(R u110 Z2328 110),Z6538,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3245,(R Z7399 u16 16),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R Z7538 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z5069 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1736,(R Z5730 u103 103),Z1736,Z1736⟩,⟨Z2670,Z6907,Z2670,Z2670⟩⟩,⟨⟨Z251,Z3735,(R Z7732 u64 64),Z251⟩,⟨(R u32 Z1184 32),(R Z5204 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1949 u46 46),Z5954,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2809 53),(R Z7071 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z517,(R Z4147 u103 103),Z517,Z517⟩,⟨Z1369,(R (R Z5337 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2206,(R Z6330 u16 16),Z2206,Z2206⟩,⟨(R u57 Z2953 57),Z7259,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4540 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1518,Z5528,Z1518,Z1518⟩,⟨(R u48 Z2409 48),Z6606,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7424 u16 16),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,(R Z7611 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z5105 u106 106),Z1023,Z1023⟩,⟨Z1791,(R Z5774 u106 106),Z1791,Z1791⟩,⟨(R u53 Z2721 53),(R Z6943 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3782,(R Z7768 u64 64),Z334⟩,⟨(R Z1234 u96 96),(R Z5234 u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1994,Z6066,Z1994,Z1994⟩,⟨(R Z2885 u64 64),Z7132,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4244 u60 60) u87 87) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1390,(R Z5371 u103 103),Z1390,Z1390⟩,⟨Z2232,Z6402,Z2232,Z2232⟩,⟨(R u121 Z3037 121),(R Z7297 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4587 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5556 u60 60) u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6702,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3355,(R Z7445 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3637,Z7654,(R u68 Z163 68)⟩,⟨Z1090,(R Z5144 u103 103),Z1090,Z1090⟩,⟨(R u4 Z1836 4),Z5803,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6983,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3826,(R Z7811 u64 64),(R u68 Z379 68)⟩,⟨Z1288,(R (R (R (R Z5274 u60 60) u87 87) u106 106) u124 124),Z1288,Z1288⟩,⟨Z2053,Z6162,Z2053,Z2053⟩,⟨Z2908,(R Z7191 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R Z624 u14 14),Z4310,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1447,(R (R Z5412 u60 60) u124 124),Z1447,Z1447⟩,⟨(R (R Z2290 u106 106) u112 112),Z6470,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7356,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z899,(R (R Z4683 u60 60) u124 124),Z899,Z899⟩,⟨(R u15 Z1573 15),(R Z5658 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2581,(R Z6780 u16 16),Z2581,Z2581⟩,⟨Z3422,(R Z7466 u16 16),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7503,(R u65 Z20 65)⟩,⟨Z958,(R (R Z4726 u60 60) u124 124),Z958,Z958⟩,⟨(R u65 Z1694 65),(R (R Z5713 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6860,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z208 65),Z3707,(R Z7696 u64 64),(R u65 Z208 65)⟩,⟨Z1130,Z5185,Z1130,Z1130⟩,⟨(R u117 Z1905 117),(R (R Z5861 u60 60) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2781 117),(R Z7026 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3877,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1337,(R (R (R Z5311 u60 60) u87 87) u124 124),Z1337,Z1337⟩,⟨(R u121 Z2126 121),(R Z6298 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z7241,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4501 u60 60) u124 124),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1498,Z5486,Z1498,Z1498⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6549,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3256,(R Z7404 u16 16),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,Z7567,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z5074,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5744 u60 60) u103 103) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2691 u60 60),(R Z6916 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z268 78),Z3741,Z7746,(R u78 Z268 78)⟩,⟨(R u32 Z1193 32),(R Z5208 u87 87),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R u53 Z2819 53),(R Z7079 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4182,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1374,Z5355,Z1374,Z1374⟩,⟨Z2216,Z6350,Z2216,Z2216⟩,⟨(R u121 Z2977 121),Z7275,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4548 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1533,(R Z5534 u103 103),Z1533,Z1533⟩,⟨(R u15 Z2414 15),(R Z6626 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3321,(R Z7429 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3602,(R Z7631 u64 64),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),Z5113,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1814 u103 103),(R Z5782 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2726 53),Z6948,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3792,Z7788,(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R Z5256 u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2002,(R Z6098 u64 64),Z2002,Z2002⟩,⟨Z2894,Z7155,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z586 68),Z4256,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R (R (R Z5379 u60 60) u106 106) u124 124),Z1394,Z1394⟩,⟨Z2236,Z6414,Z2236,Z2236⟩,⟨(R u121 Z3041 121),(R Z7304 u16 16),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z864,(R (R Z4612 u60 60) u124 124),Z864,Z864⟩,⟨(R u32 Z1560 32),(R (R Z5563 u60 60) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R Z6716 u16 16),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3373,(R Z7450 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3644,(R Z7666 u64 64),(R u68 Z167 68)⟩,⟨Z1103,(R Z5148 u106 106),Z1103,Z1103⟩,⟨(R u68 Z1851 68),Z5812,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z6992,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7821,(R u1 Z392 1)⟩,⟨Z1302,(R Z5281 u87 87),Z1302,Z1302⟩,⟨(R (R Z2078 u103 103) u112 112),Z6182,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2914 57),(R Z7195 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4358 u60 60) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1469,Z5417,Z1469,Z1469⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6492 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u110 Z3196 110),Z7364,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z911,Z4692,Z911,Z911⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5668 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2600,(R Z6784 u16 16),Z2600,Z2600⟩,⟨Z3428,(R Z7471 u16 16),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R Z7511 u64 64),(R u65 Z24 65)⟩,⟨(R Z968 u87 87),Z4731,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1706,(R Z5717 u103 103),Z1706,Z1706⟩,⟨Z2659,(R Z6877 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z218 65),Z3713,(R Z7711 u64 64),(R u65 Z218 65)⟩,⟨Z1136,Z5189,Z1136,Z1136⟩,⟨(R Z1919 u103 103),(R (R Z5867 u60 60) u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2785 117),(R Z7035 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3881,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1341,(R Z5317 u106 106),Z1341,Z1341⟩,⟨Z2151,(R Z6309 u16 16),Z2151,Z2151⟩,⟨(R u121 Z2940 121),(R Z7247 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4510,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u32 Z1502 32),(R (R Z5500 u60 60) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2401,(R Z6565 u64 64),Z2401,Z2401⟩,⟨Z3260,(R Z7412 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3577,Z7580,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z5079,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1764 u106 106),(R (R (R Z5750 u60 60) u103 103) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2699,(R Z6931 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u15 Z289 15),Z3760,(R Z7753 u64 64),(R u15 Z289 15)⟩,⟨Z1205,(R Z5214 u87 87),Z1205,Z1205⟩,⟨Z1963,Z5990,Z1963,Z1963⟩,⟨(R u117 Z2833 117),(R Z7094 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z546,(R Z4198 u87 87),Z546,Z546⟩,⟨Z1379,Z5361,Z1379,Z1379⟩,⟨Z2221,Z6362,Z2221,Z2221⟩,⟨Z2999,(R Z7282 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z4552 u103 103),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u78 Z1543 78),(R Z5540 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u15 Z2420 15),Z6646,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3333,(R Z7435 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3615,Z7640,(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z5130,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z6970 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3799,Z7797,(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R Z5263 u87 87) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,Z6114,Z2033,Z2033⟩,⟨Z2900,(R Z7171 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z592 68),Z4282,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1422,Z5393,Z1422,Z1422⟩,⟨Z2240,Z6430,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7332,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z879,Z4636,Z879,Z879⟩,⟨(R u15 Z1565 15),Z5576,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6740,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,(R Z7454 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3671,Z7675,(R u68 Z171 68)⟩,⟨Z1113,(R Z5156 u106 106),Z1113,Z1113⟩,⟨(R u68 Z1859 68),(R (R Z5825 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z6999,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3835,Z7830,(R u65 Z415 65)⟩,⟨Z1315,(R Z5288 u87 87),Z1315,Z1315⟩,⟨(R Z2082 u112 112),Z6194,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2920 57),(R Z7200 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4390,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1473,Z5448,Z1473,Z1473⟩,⟨(R Z2318 u46 46),Z6502,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3211,(R Z7376 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z916,Z4704,Z916,Z916⟩,⟨(R u32 Z1608 32),(R (R Z5677 u60 60) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2607,(R Z6788 u16 16),Z2607,Z2607⟩,⟨Z3460,(R Z7477 u16 16),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3483,(R Z7486 u16 16),(R u1 Z9 1)⟩,⟨Z938,Z4714,Z938,Z938⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5699 u60 60) u124 124),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2613,(R Z6805 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z176 1),Z3682,(R Z7686 u64 64),(R u1 Z176 1)⟩,⟨Z1121,Z5168,Z1121,Z1121⟩,⟨Z1865,(R (R Z5835 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u53 Z2758 53),(R Z7008 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3861,Z7840,(R u65 Z427 65)⟩,⟨Z1326,(R Z5301 u87 87),Z1326,Z1326⟩,⟨(R u57 Z2093 57),Z6222,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2928 57),(R Z7226 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4418,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1484,(R Z5464 u106 106),Z1484,Z1484⟩,⟨(R u110 Z2323 110),Z6533,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3237,(R Z7391 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,Z7526,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R Z5063 u87 87) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R Z5726 u103 103),Z1729,Z1729⟩,⟨Z2665,(R Z6900 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z244,Z3724,Z7724,Z244⟩,⟨Z1153,(R (R Z5198 u87 87) u106 106),Z1153,Z1153⟩,⟨(R Z1945 u46 46),(R (R Z5872 u60 60) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2806,(R Z7068 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z500 15),(R Z3930 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1362,(R Z5330 u106 106),Z1362,Z1362⟩,⟨Z2194,(R Z6318 u16 16),Z2194,Z2194⟩,⟨Z2946,Z7254,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z717 15),(R Z4530 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1511 32),(R (R Z5507 u60 60) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u48 Z2406 48),Z6594,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7421 u16 16),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R Z7596 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z5087,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R Z5760 u106 106),Z1787,Z1787⟩,⟨(R Z2716 u124 124),(R Z6937 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3775,(R Z7762 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1231 u87 87),(R Z5231 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1982,(R Z6026 u64 64),Z1982,Z1982⟩,⟨(R Z2880 u64 64),(R Z7117 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4224 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1387,(R Z5368 u103 103),Z1387,Z1387⟩,⟨Z2226,Z6390,Z2226,Z2226⟩,⟨(R u57 Z3014 57),(R Z7293 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z833,(R (R (R Z4579 u60 60) u106 106) u124 124),Z833,Z833⟩,⟨Z1553,(R Z5549 u106 106),Z1553,Z1553⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6678,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3351,(R Z7442 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3632,Z7647,(R u68 Z160 68)⟩,⟨Z1082,(R Z5139 u103 103),Z1082,Z1082⟩,⟨(R u4 Z1831 4),Z5794,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6979,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3808,Z7806,(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),(R (R Z5268 u87 87) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2045 48),Z6138,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2905,(R Z7188 u16 16),Z2905,Z2905⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4302 u60 60) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1444 u124 124),Z5407,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u48 Z2255 48),Z6458,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,Z7344,Z3158,Z3158⟩⟩,⟨⟨Z892,Z4648,Z892,Z892⟩,⟨(R u15 Z1570 15),(R (R Z5585 u60 60) u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2560,(R Z6764 u16 16),Z2560,Z2560⟩,⟨Z3417,(R (R Z7460 u16 16) u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R Z7500 u64 64),(R u1 Z15 1)⟩,⟨Z943,(R (R Z4722 u60 60) u124 124),Z943,Z943⟩,⟨Z1680,(R (R Z5705 u60 60) u124 124),Z1680,Z1680⟩,⟨Z2623,Z6845,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3689,Z7691,(R u65 Z202 65)⟩,⟨Z1126,(R (R Z5180 u60 60) u124 124),Z1126,Z1126⟩,⟨(R u53 Z1885 53),Z5856,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z7015 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3874,(R Z7848 u64 64),Z436⟩,⟨Z1334,(R Z5308 u87 87),Z1334,Z1334⟩,⟨(R u121 Z2121 121),Z6253,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R Z7237 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4476 u106 106),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1495,(R Z5472 u106 106),Z1495,Z1495⟩,⟨(R u110 Z2330 110),Z6541,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3246,(R Z7400 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,(R Z7551 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5070 u60 60) u87 87) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,(R Z5731 u103 103),Z1738,Z1738⟩,⟨Z2673,Z6911,Z2673,Z2673⟩⟩,⟨⟨(R Z253 u14 14),Z3737,Z7738,(R Z253 u14 14)⟩,⟨Z1186,(R (R (R Z5205 u60 60) u87 87) u124 124),Z1186,Z1186⟩,⟨Z1951,Z5962,Z1951,Z1951⟩,⟨(R u53 Z2810 53),(R Z7072 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,⟨Z1370,Z5338,Z1370,Z1370⟩,⟨Z2207,(R Z6338 u16 16),Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z7260,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z721 15),(R (R (R Z4542 u60 60) u103 103) u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1525 u14 14),(R (R Z5529 u60 60) u124 124),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u48 (R u15 Z2410 15) 48),Z6610,(R u48 (R u15 Z2410 15) 48),(R u48 (R u15 Z2410 15) 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7425 u16 16),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,Z7620,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z5106,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1799,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R Z6944 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3784,(R Z7781 u64 64),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z5247 u87 87) u103 103),Z1235,Z1235⟩,⟨Z1995,Z6070,Z1995,Z1995⟩,⟨Z2891,Z7134,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z580 68),(R Z4246 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1391,(R Z5372 u103 103),Z1391,Z1391⟩,⟨Z2233,Z6406,Z2233,Z2233⟩,⟨(R u121 Z3038 121),(R Z7298 u16 16),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4588 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1557 32),Z5557,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 (R (R Z2476 u16 16) u46 46) 48),(R Z6706 u64 64),(R u48 (R (R Z2476 u16 16) u46 46) 48),(R u48 (R (R Z2476 u16 16) u46 46) 48)⟩,⟨Z3357,(R Z7446 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3639,Z7655,(R u68 Z164 68)⟩,⟨Z1093,(R (R (R Z5145 u60 60) u103 103) u124 124),Z1093,Z1093⟩,⟨(R u4 Z1837 4),(R (R Z5804 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z6986,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,Z3827,(R Z7817 u64 64),Z384⟩,⟨Z1296,(R (R Z5275 u87 87) u106 106),Z1296,Z1296⟩,⟨Z2068,(R Z6166 u64 64),Z2068,Z2068⟩,⟨Z2909,(R Z7192 u16 16),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z631 78),Z4312,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1450,Z5414,Z1450,Z1450⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6474,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7357,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z901,(R (R Z4684 u60 60) u124 124),Z901,Z901⟩,⟨Z1592,(R Z5659 u103 103),Z1592,Z1592⟩,⟨Z2582,(R Z6781 u16 16),Z2582,Z2582⟩,⟨Z3424,(R (R Z7467 u16 16) u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7506,(R u65 Z21 65)⟩,⟨(R Z964 u87 87),(R (R Z4727 u60 60) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5714 u60 60) u103 103) u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6871,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z212 65),Z3708,Z7699,(R u65 Z212 65)⟩,⟨Z1131,Z5186,Z1131,Z1131⟩,⟨(R u117 Z1907 117),Z5862,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2782 117),Z7028,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3878,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1338,(R Z5312 u87 87),Z1338,Z1338⟩,⟨(R u121 Z2128 121),(R Z6302 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7242,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4502 u60 60) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1499,Z5494,Z1499,Z1499⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6557,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3257,(R Z7406 u16 16),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3570,Z7572,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z5076,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,(R (R (R Z5747 u60 60) u103 103) u124 124),Z1761,Z1761⟩,⟨Z2693,(R Z6917 u16 16),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z274 78),Z3756,(R Z7747 u64 64),(R u78 Z274 78)⟩,⟨(R u32 Z1197 32),(R Z5210 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u110 Z1959 110),Z5982,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2820 53),(R Z7080 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z543,Z4186,Z543,Z543⟩,⟨Z1375,Z5357,Z1375,Z1375⟩,⟨Z2217,Z6354,Z2217,Z2217⟩,⟨(R u121 Z2979 121),(R Z7277 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4549 u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u78 Z1534 78),(R Z5536 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2415,Z6630,Z2415,Z2415⟩,⟨Z3323,(R Z7431 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3603,Z7633,(R u4 Z149 4)⟩,⟨(R u53 Z1043 53),Z5114,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1815,(R (R (R Z5783 u60 60) u106 106) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6953,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3793,(R Z7790 u64 64),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z5257 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2003,(R Z6100 u64 64),Z2003,Z2003⟩,⟨Z2895,Z7160,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z587 68),Z4258,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1395 32),(R Z5381 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2237,Z6418,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7305 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z869,Z4620,Z869,Z869⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5564,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6725,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,(R Z7451 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3645,Z7670,(R u68 Z168 68)⟩,⟨Z1105,(R Z5153 u106 106),Z1105,Z1105⟩,⟨(R u68 Z1853 68),(R (R Z5814 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),Z6995,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3831,Z7824,(R u1 Z396 1)⟩,⟨Z1305,(R (R (R Z5282 u60 60) u87 87) u124 124),Z1305,Z1305⟩,⟨(R Z2079 u103 103),Z6186,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2916 57),(R Z7196 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4360 u60 60) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1470,(R (R Z5428 u60 60) u124 124),Z1470,Z1470⟩,⟨Z2295,Z6493,Z2295,Z2295⟩,⟨(R u110 Z3198 110),Z7365,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z913,Z4696,Z913,Z913⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z5669 u60 60) u106 106) u124 124),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2601,(R Z6785 u16 16),Z2601,Z2601⟩,⟨Z3430,(R (R Z7473 u16 16) u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,Z7512,(R u65 Z25 65)⟩,⟨(R Z969 u87 87),Z4732,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1712,(R Z5721 u103 103),Z1712,Z1712⟩,⟨Z2660,(R Z6882 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z3716,Z7713,(R u65 Z219 65)⟩,⟨Z1137,(R (R Z5190 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨(R u117 Z2786 117),(R Z7036 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3882,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1346,Z5318,Z1346,Z1346⟩,⟨(R Z2157 u46 46),(R Z6310 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2942 121),Z7248,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4512,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u32 Z1504 32),(R (R Z5503 u60 60) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u48 Z2402 48),(R Z6566 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3261,(R Z7413 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3579,Z7582,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z5080,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,(R (R (R Z5751 u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨Z2704,(R Z6933 u16 16),Z2704,Z2704⟩⟩,⟨⟨(R u15 Z295 15),Z3761,Z7754,(R u15 Z295 15)⟩,⟨Z1221,(R (R (R Z5219 u60 60) u87 87) u124 124),Z1221,Z1221⟩,⟨(R u110 Z1965 110),Z5998,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2834 117),Z7107,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4206 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,Z5362,Z1381,Z1381⟩,⟨Z2222,Z6370,Z2222,Z2222⟩,⟨(R u57 Z3010 57),Z7284,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4556 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1544,(R Z5541 u103 103),Z1544,Z1544⟩,⟨(R u15 Z2421 15),(R Z6650 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3335,(R Z7436 u16 16),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3617,Z7641,(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z5134,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6971,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3800,Z7800,(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5264 u87 87) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2035 48),Z6122,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2901,(R Z7173 u16 16),Z2901,Z2901⟩⟩,⟨⟨Z595,Z4292,Z595,Z595⟩,⟨Z1423,(R (R Z5394 u60 60) u124 124),Z1423,Z1423⟩,⟨Z2241,Z6442,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7333,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z882,(R (R Z4637 u60 60) u124 124),Z882,Z882⟩,⟨Z1566,(R (R Z5578 u60 60) u124 124),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6745,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,(R Z7455 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3672,Z7676,(R u68 Z172 68)⟩,⟨Z1114,Z5160,Z1114,Z1114⟩,⟨(R u68 Z1860 68),(R (R Z5829 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R Z7000 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R Z7832 u64 64),(R u65 Z418 65)⟩,⟨Z1316,(R (R (R Z5289 u60 60) u87 87) u124 124),Z1316,Z1316⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R (R Z7201 u16 16) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4392,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1474,(R (R Z5451 u60 60) u124 124),Z1474,Z1474⟩,⟨(R Z2319 u46 46),Z6510,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3232 u64 64),Z7383,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z917,Z4706,Z917,Z917⟩,⟨(R u32 Z1611 32),Z5683,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2608,(R Z6790 u16 16),Z2608,Z2608⟩,⟨Z3462,(R (R Z7478 u16 16) u64 64),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R (R Z7487 u16 16) u64 64),(R u1 Z11 1)⟩,⟨Z940,Z4718,Z940,Z940⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5702 u60 60) u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2618,Z6815,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z180 1),Z3684,(R Z7687 u64 64),(R u1 Z180 1)⟩,⟨Z1123,(R (R Z5169 u60 60) u124 124),Z1123,Z1123⟩,⟨Z1871,(R (R Z5836 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z7009,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R Z7841 u64 64),(R u65 Z428 65)⟩,⟨Z1328,(R Z5302 u87 87),Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z6226,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z7227,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4419,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1485,(R Z5467 u106 106),Z1485,Z1485⟩,⟨(R u110 Z2325 110),Z6534,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3243,(R Z7396 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,Z7528,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z5064 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,(R Z5728 u103 103),Z1734,Z1734⟩,⟨Z2666,(R Z6902 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R Z249 u14 14),Z3732,(R Z7726 u64 64),(R Z249 u14 14)⟩,⟨Z1155,(R Z5200 u87 87),Z1155,Z1155⟩,⟨Z1947,Z5914,Z1947,Z1947⟩,⟨(R u53 Z2807 53),(R Z7069 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z506 15),Z4126,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1363,Z5332,Z1363,Z1363⟩,⟨Z2196,(R Z6322 u16 16),Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z7255,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4536 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1513 32),(R Z5521 u103 103),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 Z2407 48),(R Z6600 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7422 u16 16) u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,Z7599,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5099 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,(R (R (R Z5765 u60 60) u106 106) u124 124),Z1789,Z1789⟩,⟨(R Z2717 u124 124),(R Z6940 u16 16),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3778,Z7766,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R (R Z5232 u60 60) u87 87) u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1984,(R Z6042 u16 16),Z1984,Z1984⟩,⟨(R Z2881 u64 64),Z7125,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4238 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1388,(R Z5369 u103 103),Z1388,Z1388⟩,⟨Z2228,Z6394,Z2228,Z2228⟩,⟨(R u57 Z3015 57),(R Z7295 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1554 32),(R Z5550 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6682,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3352,(R (R Z7443 u16 16) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,Z7649,(R u68 Z161 68)⟩,⟨Z1087,(R Z5140 u103 103),Z1087,Z1087⟩,⟨(R u4 Z1833 4),Z5795,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z6981 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3809,(R Z7807 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5271 u87 87) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2047 48),Z6142,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2906,(R Z7189 u16 16),Z2906,Z2906⟩⟩,⟨⟨Z618,(R (R Z4303 u60 60) u124 124),Z618,Z618⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5409 u60 60) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2266 u60 60),Z6462,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7350,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z895,Z4678,Z895,Z895⟩,⟨Z1571,Z5586,Z1571,Z1571⟩,⟨Z2573,Z6770,Z2573,Z2573⟩,⟨Z3418,(R Z7462 u16 16),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,Z7501,(R u1 Z16 1)⟩,⟨Z947,(R (R Z4723 u60 60) u124 124),Z947,Z947⟩,⟨(R u65 Z1689 65),(R (R Z5706 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z6847 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3691,Z7692,(R u65 Z206 65)⟩,⟨Z1127,Z5182,Z1127,Z1127⟩,⟨(R u53 Z1888 53),(R (R Z5857 u60 60) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R Z7021 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,⟨Z1335,(R Z5309 u87 87),Z1335,Z1335⟩,⟨(R u121 Z2123 121),Z6262,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z7238,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4498,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1496,(R (R Z5478 u60 60) u124 124),Z1496,Z1496⟩,⟨Z2339,Z6545,Z2339,Z2339⟩,⟨Z3247,(R Z7401 u16 16),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7555,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z5071 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,(R Z5739 u103 103),Z1744,Z1744⟩,⟨Z2689,Z6912,Z2689,Z2689⟩⟩,⟨⟨(R Z254 u14 14),Z3738,(R Z7740 u64 64),(R Z254 u14 14)⟩,⟨(R u32 Z1187 32),(R Z5206 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u110 Z1952 110),Z5966,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2817 53),(R Z7073 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z535,Z4175,Z535,Z535⟩,⟨Z1372,Z5339,Z1372,Z1372⟩,⟨Z2210,(R Z6342 u16 16),Z2210,Z2210⟩,⟨(R u57 Z2955 57),Z7262,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4544 u60 60) u103 103) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1531,Z5531,Z1531,Z1531⟩,⟨(R u48 (R u15 Z2411 15) 48),Z6618,(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,⟨Z3317,(R Z7426 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,Z7621,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z5111,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1805,(R Z5778 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R (R Z6945 u16 16) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3787,Z7782,(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R Z5254 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1998,Z6077,Z1998,Z1998⟩,⟨Z2892,(R Z7136 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z581 68),(R Z4250 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1392,(R Z5376 u106 106),Z1392,Z1392⟩,⟨Z2234,Z6409,Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R Z7301 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4592,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1558 32),Z5560,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R Z6708 u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3359,(R Z7447 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3641,(R Z7659 u64 64),(R u68 Z165 68)⟩,⟨Z1098,(R Z5146 u103 103),Z1098,Z1098⟩,⟨(R u4 Z1838 4),(R (R Z5808 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6989,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3828,Z7818,Z387⟩,⟨Z1299,(R (R Z5276 u87 87) u106 106),Z1299,Z1299⟩,⟨Z2072,(R Z6174 u16 16),Z2072,Z2072⟩,⟨Z2910,(R Z7193 u16 16),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z632 78),(R Z4328 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1459,(R (R Z5415 u60 60) u124 124),Z1459,Z1459⟩,⟨(R (R Z2292 u106 106) u124 124),Z6486,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3183 u46 46),Z7359,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z903,Z4686,Z903,Z903⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z5660 u60 60) u103 103) u124 124),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2584,(R Z6782 u16 16),Z2584,Z2584⟩,⟨Z3425,(R Z7468 u16 16),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7509,(R u65 Z22 65)⟩,⟨(R Z966 u87 87),(R (R Z4728 u60 60) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u65 Z1700 65),(R (R Z5715 u103 103) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R Z6873 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z213 65),Z3710,Z7702,(R u65 Z213 65)⟩,⟨Z1134,(R (R Z5187 u60 60) u124 124),Z1134,Z1134⟩,⟨(R u117 Z1914 117),(R (R Z5863 u60 60) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2783 117),(R Z7030 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z464,Z3879,Z464,Z464⟩,⟨Z1339,Z5315,Z1339,Z1339⟩,⟨(R Z2131 u106 106),(R Z6304 u16 16),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),Z7243,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4503 u60 60) u124 124),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6561,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3258,(R Z7408 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3574,Z7576,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5077 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),(R Z5748 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2695,Z6926,Z2695,Z2695⟩⟩,⟨⟨Z277,Z3758,Z7749,Z277⟩,⟨Z1198,(R (R Z5211 u87 87) u103 103),Z1198,Z1198⟩,⟨(R u110 Z1961 110),Z5986,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2821 53),(R (R Z7081 u16 16) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4188,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1376,Z5359,Z1376,Z1376⟩,⟨Z2219,Z6358,Z2219,Z2219⟩,⟨(R u121 Z2981 121),Z7278,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4550 u103 103),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1535,(R Z5538 u103 103),Z1535,Z1535⟩,⟨(R u15 Z2416 15),Z6634,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3325,(R (R Z7433 u16 16) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3613,Z7634,(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z5127 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1816 u103 103),(R Z5784 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),(R Z6958 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3794,(R Z7795 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1250 57),(R (R Z5259 u87 87) u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2030,Z6102,Z2030,Z2030⟩,⟨Z2896,Z7164,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z589 68),Z4266,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1396,(R (R Z5387 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2238,Z6422,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7306 u16 16) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z871,Z4632,Z871,Z871⟩,⟨(R u32 Z1562 32),Z5573,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R (R Z7452 u16 16) u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,(R Z7672 u64 64),(R u68 Z169 68)⟩,⟨Z1108,(R (R (R Z5154 u60 60) u106 106) u124 124),Z1108,Z1108⟩,⟨(R u68 Z1854 68),(R (R Z5815 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6996,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3832,Z7825,(R u1 Z398 1)⟩,⟨Z1310,(R Z5283 u87 87),Z1310,Z1310⟩,⟨(R (R Z2080 u103 103) u112 112),Z6190,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2917 57),(R Z7197 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z644,Z4368,Z644,Z644⟩,⟨Z1471,Z5429,Z1471,Z1471⟩,⟨Z2308,Z6494,Z2308,Z2308⟩,⟨(R u110 Z3200 110),Z7367,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z914,(R (R Z4698 u60 60) u124 124),Z914,Z914⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5671 u106 106),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2602,(R Z6786 u16 16),Z2602,Z2602⟩,⟨Z3441,(R Z7474 u16 16),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z7519,(R u65 Z26 65)⟩,⟨Z970,(R Z5057 u87 87),Z970,Z970⟩,⟨Z1718,(R (R (R Z5722 u60 60) u103 103) u124 124),Z1718,Z1718⟩,⟨Z2661,(R Z6886 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z225,Z3718,Z7715,Z225⟩,⟨Z1146,(R (R Z5191 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1928,(R (R Z5869 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u117 Z2787 117),(R Z7038 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3884,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1347,(R (R Z5324 u60 60) u124 124),Z1347,Z1347⟩,⟨(R Z2159 u46 46),(R Z6312 u16 16),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2943 121),Z7250,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4516 u103 103) u106 106),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1505,Z5504,Z1505,Z1505⟩,⟨(R u48 Z2403 48),(R Z6568 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3263,(R Z7414 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,Z7586,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z5084,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1773,(R Z5752 u103 103),Z1773,Z1773⟩,⟨(R Z2713 u124 124),(R Z6934 u16 16),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u15 Z301 15),Z3762,Z7756,(R u15 Z301 15)⟩,⟨Z1224,(R Z5220 u87 87),Z1224,Z1224⟩,⟨(R u110 Z1968 110),Z6006,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2843 117),Z7108,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4210 u87 87) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1384,(R (R Z5363 u103 103) u106 106),Z1384,Z1384⟩,⟨Z2223,Z6374,Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z7286 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4560 u106 106),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u78 Z1545 78),(R Z5545 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2439,Z6654,Z2439,Z2439⟩,⟨Z3337,(R Z7438 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3619,(R Z7642 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R Z5135 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1825 4),(R Z5788 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6972,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3801,(R Z7802 u64 64),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5265 u60 60) u87 87) u103 103) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2038 48),Z6126,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2902,Z7182,Z2902,Z2902⟩⟩,⟨⟨Z599,Z4296,Z599,Z599⟩,⟨(R Z1441 u96 96),Z5395,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2242,(R Z6446 u64 64),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7337,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,(R (R Z4638 u60 60) u124 124),Z885,Z885⟩,⟨(R u15 Z1567 15),(R (R Z5581 u60 60) u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z7456 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3675,(R Z7677 u64 64),(R u68 Z173 68)⟩,⟨Z1115,Z5161,Z1115,Z1115⟩,⟨(R u68 Z1862 68),(R (R Z5832 u60 60) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z7003,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,Z7834,(R u65 Z421 65)⟩,⟨Z1317,(R Z5290 u87 87),Z1317,Z1317⟩,⟨(R u57 Z2086 57),Z6206,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),Z7204,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4406,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1475,Z5453,Z1475,Z1475⟩,⟨(R Z2320 u46 46),Z6514,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),Z7385,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z924,Z4708,Z924,Z924⟩,⟨(R u32 Z1617 32),(R (R Z5684 u60 60) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2609,(R Z6791 u16 16),Z2609,Z2609⟩,⟨Z3465,(R Z7480 u16 16),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33457 ok33457)
