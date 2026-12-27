import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26628 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214919222) (lf 155653) (lf 155653)) (node (lf 15637815465) (lf 131956831289446) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 1044959918455324698) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1153029268558086192) (lf 2023669) (lf 2023669))) (node (node (lf 13624270987) (lf 98964972961844) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 9371927873127721943092) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120967257) (lf 1556579) (lf 8120967257) (lf 8120967257)) (lf 1711436586065756268)) (node (node (lf 118209782161559) (lf 1144031961552699399) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276699) (lf 8412724206189379584058) (lf 105015911276699) (lf 105015911276699)) (node (lf 8707908163813707907236) (lf 8560117990604973473806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178789)) (node (node (lf 270353) (lf 117659824472116) (lf 270353) (lf 270353)) (node (lf 127008023044291) (lf 8855473103149164445786) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 1153040262198132762) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3440993))) (node (node (node (lf 1597603) (lf 15301910628) (lf 1597603) (lf 1597603)) (node (lf 97318524510351) (lf 918829989548884014) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 1022418281489170468) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 8560172056890246201400) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 1135007170581987382) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 8043618185729653817398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388194831515674) (lf 15235416144) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 210015244730486)) (node (node (lf 5973155865) (lf 123154228772960) (lf 5973155865) (lf 5973155865)) (node (lf 16980091061) (lf 9298122895628379537484) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642343) (lf 1153012774004375572) (lf 66528037642343) (lf 66528037642343)) (lf 3408183)) (node (node (lf 55528894308389) (lf 12214796342) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 1135030259722158176) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 7231952427191074488352) (lf 8523751535) (lf 8523751535)) (lf 3285391))) (node (node (node (lf 1171591) (lf 17046683655) (lf 1171591) (lf 1171591)) (node (lf 3288719377) (lf 9372026949020989390894) (lf 3288719377) (lf 3288719377)) (node (lf 981902380672499858) (lf 1044959919260631078) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523817079) (lf 140751985426520) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940559) (lf 1135009369000722439) (lf 14026940559) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 981884782378696758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556769360) (lf 1153009474932572172) (lf 193520556769360) (lf 193520556769360)) (lf 141304291885280)) (node (node (lf 6107389979) (lf 126452763656294) (lf 6107389979) (lf 6107389979)) (node (lf 175925887369248) (lf 1080976068808933452) (lf 175925887369248) (lf 175925887369248)) (node (lf 1080992019110461640) (lf 6789122477532624715798) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522881)) (node (node (lf 88859811084653856798556166) (lf 125358016593996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1144052852273938552) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913489) (lf 8560262115688654241824) (lf 62129856913489) (lf 62129856913489)) (lf 3449251))) (node (node (node (lf 1253521) (lf 95665565057031) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 8043699249423435006004) (lf 3959873587) (lf 3959873587)) (node (lf 14564384967) (lf 12349038648) (lf 14564384967) (lf 14564384967)) (node (lf 66528440295513) (lf 17181769832) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013723795) (lf 112159246712908) (lf 12013723795) (lf 12013723795)) (node (lf 833265998702641304) (lf 9372080996614564446262) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859683) (lf 855768601125404686) (lf 1859683) (lf 1859683)) (lf 3326217)) (node (node (lf 12684796045) (lf 1144052852877934716) (lf 12684796045) (lf 12684796045)) (node (lf 125907840344261) (lf 1035945570093285462) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007659) (lf 140750240268310) (lf 1007659) (lf 1007659)) (lf 3391829)) (node (node (lf 3825541159) (lf 126458467762266) (lf 3825541159) (lf 3825541159)) (node (lf 936861435992506508) (lf 1022418280415428628) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419117745) (lf 114360350015526) (lf 141303419117745) (lf 141303419117745)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830853) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775267) (lf 16107110512) (lf 3959775267) (lf 3959775267)) (node (lf 12396716473473078755400) (lf 1022413883174158368) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2007219) (lf 1153049059767681072) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 1144013270325116980) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 9371954894725486215220) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622509721) (lf 17181728958) (lf 123709622509721) (lf 123709622509721)) (lf 14020088513050675347516)) (node (node (lf 963870386017198214) (lf 1026940570868416602) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150619963546) (lf 9298167921729048674362) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798918) (lf 12751847438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 123156108083344) (lf 126455917625396) (lf 123156108083344) (lf 123156108083344)) (node (lf 4899528773) (lf 1080983765390327898) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 6936714450018637217824) (lf 7584194637) (lf 7584194637)) (lf 3375461))) (node (node (node (lf 172037) (lf 16107217008) (lf 172037) (lf 172037)) (node (lf 131404458762415) (lf 8265123225404600696878) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353681) (lf 1130522264732368932) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121131061) (lf 127555697705016) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731791) (lf 1144014369970962486) (lf 2214731791) (lf 2214731791)) (node (lf 1499191) (lf 9297996782744185028662) (lf 1499191) (lf 1499191)) (node (lf 1843419) (lf 140751984681048) (lf 1843419) (lf 1843419)) (lf 141304358953151)) (node (node (lf 14563877015) (lf 1144037459715145824) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 981896877006602316) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 7969822183543728963604) (lf 66528037642341) (lf 66528037642341)) (lf 3359035)) (node (node (lf 125906229436579) (lf 117660227125306) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 9371981942711529554020) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 8560118000500578123808) (lf 8523735087) (lf 8523735087)) (lf 3457393))) (node (node (node (lf 204817) (lf 837765197128482862) (lf 204817) (lf 204817)) (node (lf 11216124826914795094032) (lf 7896026217641687826484) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973254165) (lf 1130522265537675312) (lf 5973254165) (lf 5973254165)) (node (lf 8523800679) (lf 118760409858116) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 1144016568389681159) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 8855446061760190873654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401054597152) (lf 8560117989505461846028) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162371)) (node (node (lf 14698111115) (lf 1135033558995271782) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 9372081008709192351820) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110232232) (lf 7969714098252183502870) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211591)) (node (node (lf 127005875314855) (lf 138552156323916) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504387) (lf 15234859020) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 1153049058693939232) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3187075))) (node (node (node (lf 1646745) (lf 837768495663366196) (lf 1646745) (lf 1646745)) (node (lf 3959840787) (lf 9298077846437966217268) (lf 3959840787) (lf 3959840787)) (node (lf 14430134471) (lf 124807321976892) (lf 14430134471) (lf 14430134471)) (lf 13872496543863466033208)) (node (node (lf 7748434236364146507923) (lf 1144026464598868044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717040758936) (lf 8855355991966666555450) (lf 101717040758936) (lf 101717040758936)) (node (lf 1892579) (lf 1153006176531857422) (lf 1892579) (lf 1892579)) (lf 3244303)) (node (node (lf 103364831690892) (lf 112161863598126) (lf 103364831690892) (lf 103364831690892)) (node (lf 1026932878448541828) (lf 1135024762164019286) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941731) (lf 17181098006) (lf 1941731) (lf 1941731)) (lf 3359063)) (node (node (lf 7046766629) (lf 139652607492186) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027648652) (lf 15234924564) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818464107209818288) (lf 7674674293757002055728) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1089543)))) (node (node (node (node (lf 1138823) (lf 14362402902) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 17046683768) (lf 12550758563) (lf 12550758563)) (node (lf 12396716473473078722576) (lf 1022431475360464928) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023603) (lf 103366441533496) (lf 2023603) (lf 2023603))) (node (node (lf 13758472331) (lf 1026920779524898870) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 9371972909123995729972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374549144) (lf 140752723673156) (lf 119311374549144) (lf 119311374549144)) (lf 1153060609606975724)) (node (node (lf 2214797335) (lf 119855693889626) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 9371972912422530613306) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266394310) (lf 17181032462) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244337)) (node (node (lf 3422855203) (lf 139650057355316) (lf 3422855203) (lf 3422855203)) (node (lf 5436416069) (lf 1144034160576233562) (lf 5436416069) (lf 5436416069)) (node (lf 16175177957) (lf 1153012774809681952) (lf 16175177957) (lf 16175177957)) (lf 3506533))) (node (node (node (lf 1220741) (lf 983047) (lf 1220741) (lf 1220741)) (node (lf 105015105872015) (lf 8855446057362144362542) (lf 105015105872015) (lf 105015105872015)) (node (lf 745555) (lf 1022413883576811558) (lf 745555) (lf 745555)) (node (lf 958565) (lf 140750240579644) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968695318) (lf 9298077847537477845046) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2089185) (lf 2097403) (lf 2089185) (lf 2089185)) (lf 17114718399)) (node (node (lf 12416458905) (lf 1080989263955099748) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044462) (lf 9298167931624653324364) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500738601) (lf 17181081620) (lf 66527500738601) (lf 66527500738601)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 126456320278586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769540) (lf 1144039658134372452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194287) (lf 936853186835775520) (lf 16175194287) (lf 16175194287)) (lf 3391859))) (node (node (node (lf 1187975) (lf 1008901982968873006) (lf 1187975) (lf 1187975)) (node (lf 131953275027624) (lf 8855256909476329340980) (lf 131953275027624) (lf 131953275027624)) (node (lf 1531287650483863572) (lf 1022420481854636088) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 7986798647) (lf 114362497499206) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 981896878013235276) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 1026920778652483638) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821457) (lf 855765302590472206) (lf 17248821457) (lf 17248821457)) (lf 3514795)) (node (node (lf 10805797005) (lf 1144040758250029158) (lf 10805797005) (lf 10805797005)) (node (lf 14161633475) (lf 9298140915524447191126) (lf 14161633475) (lf 14161633475)) (node (lf 1007725) (lf 91269531746326) (lf 1007725) (lf 1007725)) (lf 3440973)) (node (node (lf 6715398561535624495238) (lf 125358687682646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124497688531386436) (lf 1022420479036063758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419347177) (lf 96768029491236) (lf 141303419347177) (lf 141303419347177)) (lf 3416479))) (node (node (node (lf 1812045835) (lf 981883683739484212) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 963869284357554228) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1022435875286089788) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 12147925139) (lf 1026938371710943318) (lf 12147925139) (lf 12147925139)) (node (lf 11585104750433446281258) (lf 8265105217603160948794) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731139018789) (lf 7305631307199385174030) (lf 57731139018789) (lf 57731139018789)) (lf 3277077)) (node (node (lf 2214813711) (lf 125356003328046) (lf 2214813711) (lf 2214813711)) (node (lf 56630687883331) (lf 8855446081551400173658) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958115) (lf 7674566195271317061658) (lf 1958115) (lf 1958115)) (lf 3391835)) (node (node (lf 11342766245) (lf 15033368672) (lf 11342766245) (lf 11342766245)) (node (lf 1958097) (lf 1022420479572934678) (lf 1958097) (lf 1958097)) (node (lf 958547) (lf 855787295105056816) (lf 958547) (lf 958547)) (lf 11678048302)))) (node (node (node (node (lf 1204363) (lf 14630838362) (lf 1204363) (lf 1204363)) (node (lf 11142328842871013457934) (lf 8264961095818015064110) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16174948557) (lf 1044959918857977888) (lf 16174948557) (lf 16174948557)) (node (lf 1859795) (lf 12752191544) (lf 1859795) (lf 1859795))) (node (node (lf 3154255887) (lf 100064484589622) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 9372026952319524274228) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547387064394) (lf 15235334214) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1139548161054703804)) (node (node (lf 3825410069) (lf 1144034161180262490) (lf 3825410069) (lf 3825410069)) (node (lf 1423205656064114740) (lf 9372026955618059157562) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9076870067985174806694) (lf 6936696429023057936404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 8855473106447699329120) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 96767761055776) (lf 15906676941) (lf 15906676941)) (lf 3506535))) (node (node (node (lf 122887) (lf 16912449543) (lf 122887) (lf 122887)) (node (lf 8781505959783715651726) (lf 1026916380605972526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 1022424878693253158) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 127555966140476) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436219409) (lf 102263507845178) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 9298122883533751631926) (lf 105015777091735) (lf 105015777091735)) (node (lf 2089175) (lf 6051198665889813790732) (lf 2089175) (lf 2089175)) (lf 141304358904033)) (node (node (lf 1269787) (lf 1144039658604183652) (lf 1269787) (lf 1269787)) (node (lf 4094042145) (lf 9371972922318135263308) (lf 4094042145) (lf 4094042145)) (node (lf 128108608659625) (lf 7674539171474529533974) (lf 128108608659625) (lf 128108608659625)) (lf 3408193)) (node (node (lf 56628003282983) (lf 139650460008506) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107521035) (lf 1144040757646000230) (lf 6107521035) (lf 6107521035)) (node (lf 2089199) (lf 1153029267484344352) (lf 2089199) (lf 2089199)) (lf 3252619))) (node (node (node (lf 1187973) (lf 1035923580867362862) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 8264979113515059462196) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 1022435875017654328) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783927) (lf 127557308317776) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 1080976068271767557) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 9298239977124063477814) (lf 8120639513) (lf 8120639513)) (node (lf 123709622460577) (lf 7674521152677973508110) (lf 123709622460577) (lf 123709622460577)) (lf 3211529)) (node (node (lf 12684845197) (lf 138547525812344) (lf 12684845197) (lf 12684845197)) (node (lf 6778593349) (lf 9371954913417183887446) (lf 6778593349) (lf 6778593349)) (node (lf 909387) (lf 8560117995003019984918) (lf 909387) (lf 909387)) (lf 3244369)) (node (node (lf 8486322024707295297670) (lf 138552827412566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1022399588717477908) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057660081) (lf 103365099356196) (lf 132507057660081) (lf 132507057660081)) (lf 3539325))) (node (node (node (lf 11476770955) (lf 1035926879268028468) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 8486484157588052852788) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 140752723607612) (lf 8120901719) (lf 8120901719)) (lf 2089211)) (node (node (lf 5838675991) (lf 117656670634070) (lf 5838675991) (lf 5838675991)) (node (lf 11585104749883086422042) (lf 8265123232001670463546) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 134705812644037) (lf 855780695753490446) (lf 134705812644037) (lf 134705812644037)) (lf 3326231)) (node (node (lf 157232310468622) (lf 139649654702126) (lf 157232310468622) (lf 157232310468622)) (node (lf 12027736550504451858438) (lf 8855464095949909688410) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859755) (lf 1153018271965249562) (lf 1859755) (lf 1859755)) (lf 3539291)) (node (node (lf 11879653541) (lf 131956697071716) (lf 11879653541) (lf 11879653541)) (node (lf 1663119) (lf 1044959918186889238) (lf 1663119) (lf 1663119)) (node (lf 974899) (lf 12752126000) (lf 974899) (lf 974899)) (lf 12080701492))))) (node (node (node (node (node (lf 548869) (lf 12482723845) (lf 548869) (lf 548869)) (node (lf 15637881001) (lf 15436021862) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192781) (lf 140754333941786) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056437) (lf 1153040263674527792) (lf 2056437) (lf 2056437))) (node (node (lf 11476885643) (lf 1135006071070359604) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834789) (lf 8412724202890844700724) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288921) (lf 1859774) (lf 6510288921) (lf 6510288921)) (lf 14020088513050675347516)) (node (node (lf 118209782145171) (lf 1144031962157006934) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 8486511182484352008250) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074083391570215076) (lf 1153022669206519822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195173)) (node (node (lf 794657) (lf 119858847760436) (lf 794657) (lf 794657)) (node (lf 15503909063) (lf 1035947769116541018) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 17181130778) (lf 1941613) (lf 1941613)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 15301927012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 963865985822670894) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353741) (lf 1022420480512458788) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389599349) (lf 1153029269094957112) (lf 8389599349) (lf 8389599349))) (node (node (lf 783705509597364358) (lf 1135007169977434119) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 8264979114614571089974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 140752723771472) (lf 14698569883) (lf 14698569883)) (lf 210015244730478)) (node (node (lf 10268893333) (lf 1135030260326170720) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 9371909871923351961676) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243913) (lf 6789194534027151147028) (lf 62129454243913) (lf 62129454243913)) (lf 3424567)) (node (node (lf 10773132748219717271556) (lf 138550679928886) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638012103) (lf 1144037459111116896) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 7674674284960909033504) (lf 7584210991) (lf 7584210991)) (lf 3375473))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 1135002771931463726) (lf 7583703087) (lf 7583703087)) (node (lf 5973368901) (lf 140752723427366) (lf 5973368901) (lf 5973368901)) (node (lf 8121147495) (lf 2097342) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1135009369739460666) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 9298140897932261146678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556769312) (lf 91268860657676) (lf 193520556769312) (lf 193520556769312)) (lf 1157564759124345056)) (node (node (lf 12550627475) (lf 126452897874022) (lf 12550627475) (lf 12550627475)) (node (lf 175925618933792) (lf 9372026965513663807564) (lf 175925618933792) (lf 175925618933792)) (node (lf 1080992019110461608) (lf 855771900197208086) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 126457528238156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1022395190134030348) (lf 1663171) (lf 1663171)) (node (lf 62129454063665) (lf 1153040262600785952) (lf 62129454063665) (lf 62129454063665)) (lf 3473785))) (node (node (node (lf 1384593) (lf 1144009971790233646) (lf 1384593) (lf 1384593)) (node (lf 3691405347) (lf 8265060178308352278580) (lf 3691405347) (lf 3691405347)) (node (lf 16577667287) (lf 1044959920468590648) (lf 16577667287) (lf 16577667287)) (lf 66527500640313)) (node (node (lf 14161207443) (lf 1135019265209892940) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857256) (lf 7896125300132025040954) (lf 101717040857256) (lf 101717040857256)) (node (lf 827491) (lf 7305604285601620901902) (lf 827491) (lf 827491)) (lf 3195149)) (node (node (lf 846764701211852940) (lf 98967723868206) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 918844288368394372) (lf 9371981935014948159574) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 114359276273686) (lf 614443) (lf 614443)) (lf 3424597)) (node (node (lf 7046766631) (lf 131956025983066) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1022420479438716948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014928) (lf 17181229094) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 13691297868) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 138554572243056) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632368042000) (lf 1022418281220735008) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056439) (lf 855787295641927736) (lf 2056439) (lf 2056439))) (node (node (lf 1206973497100812292) (lf 1144013269854748679) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339638464533) (lf 8486529193584326639668) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866687688) (lf 17181925566) (lf 123159866687688) (lf 123159866687688)) (lf 1711436585663037500)) (node (node (lf 963870385950048390) (lf 1035947770123173978) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224218816401005428890) (lf 9371954898024021098554) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798886) (lf 114358739402766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326247)) (node (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 9298239996915272777818) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 6789149504627947126816) (lf 8389501029) (lf 8389501029)) (lf 3391845))) (node (node (node (lf 303109) (lf 16107233392) (lf 303109) (lf 303109)) (node (lf 131403519221903) (lf 981880384332185646) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 15235055652) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566565) (lf 17181376568) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 918836587625283642) (lf 3288473615) (lf 3288473615)) (node (lf 31339772796967) (lf 8412634131997808754742) (lf 31339772796967) (lf 31339772796967)) (node (lf 17114603739) (lf 140752723837016) (lf 17114603739) (lf 17114603739)) (lf 17249067247)) (node (node (lf 10805780629) (lf 1035953267547095140) (lf 10805780629) (lf 10805780629)) (node (lf 140200551833775) (lf 9298140910026889052236) (lf 140200551833775) (lf 140200551833775)) (node (lf 62129454227529) (lf 101165002326036) (lf 62129454227529) (lf 62129454227529)) (lf 3391803)) (node (node (lf 125906229469349) (lf 119859250413626) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335817) (lf 9298240002412830916708) (lf 14564335817) (lf 14564335817)) (node (lf 16175194343) (lf 1153022670414479392) (lf 16175194343) (lf 16175194343)) (lf 3482023))) (node (node (node (lf 335889) (lf 918829990421299246) (lf 335889) (lf 335889)) (node (lf 132503030849705) (lf 8043600170231632674868) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531287650886631492) (lf 15235153968) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 8523800663) (lf 1153040265016705092) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 1144016568994218042) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 9298167919530025418806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272273) (lf 7969876222341210996748) (lf 15101272273) (lf 15101272273)) (lf 3227907)) (node (node (lf 14698373275) (lf 1144040757645852677) (lf 14698373275) (lf 14698373275)) (node (lf 13624713411) (lf 8265123247394833252438) (lf 13624713411) (lf 13624713411)) (node (lf 1080992018976014504) (lf 87970996813846) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3260743)) (node (node (lf 100617059360931) (lf 139651667968076) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504331) (lf 1022405085873045518) (lf 14698504331) (lf 14698504331)) (node (lf 13577312604388730732592) (lf 6789194542823244169252) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3219847))) (node (node (node (lf 1646761) (lf 837768495797583924) (lf 1646761) (lf 1646761)) (node (lf 12282405043) (lf 9371864822732938641460) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 1022424880169648188) (lf 118211661586583) (lf 118211661586583)) (lf 113643491687329514818043960)) (node (node (lf 1220629) (lf 981902375571374166) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 918836586618650682) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859779) (lf 6493974567954688507918) (lf 1859779) (lf 1859779)) (lf 3178773)) (node (node (lf 103364428988556) (lf 117659421818926) (lf 103364428988556) (lf 103364428988556)) (node (lf 1026932878649892996) (lf 1144031961552978006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056429) (lf 6789122479731647971354) (lf 2056429) (lf 2056429)) (lf 3424599)) (node (node (lf 3825606697) (lf 125359358771296) (lf 3825606697) (lf 3825606697)) (node (lf 1712331) (lf 1044959918052671508) (lf 1712331) (lf 1712331)) (node (lf 9445818464106941382832) (lf 101166881374256) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 112159246352389)))) (node (node (node (node (lf 1204359) (lf 14630469637) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 139654889193596) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 1022435873407041568) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056419) (lf 1153024871048380472) (lf 2056419) (lf 2056419))) (node (node (lf 13758505101) (lf 1080963975053443126) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025196665124454420) (lf 8855473082258443518004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905540248) (lf 1130517868967493702) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 9445872513900345131196)) (node (node (lf 3825410071) (lf 119855828107354) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 1035930176930496570) (lf 8389107771) (lf 8389107771)) (node (lf 9076870068535266394278) (lf 855766402504769556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873)) (node (node (lf 3422871587) (lf 102266795671606) (lf 3422871587) (lf 3422871587)) (node (lf 5973286981) (lf 9372081016405773746266) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 6789194540624220913696) (lf 16980517101) (lf 16980517101)) (lf 3359079))) (node (node (node (lf 1351813) (lf 1106040) (lf 1351813) (lf 1351813)) (node (lf 131404458745999) (lf 1008901982096457774) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 1022418281623388198) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 1153029269363392572) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 1035930177937129530) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968597014) (lf 9371864823832450269238) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1794263) (lf 140753059471464) (lf 1794263) (lf 1794263)) (lf 9445881521099734106302)) (node (node (lf 14563942553) (lf 125353252028516) (lf 14563942553) (lf 14563942553)) (node (lf 139650796011694) (lf 8486529206778466173004) (lf 139650796011694) (lf 139650796011694)) (node (lf 108807751488355205487591464) (lf 6789095455934860443670) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309885)) (node (node (lf 1026919682161262724) (lf 131953878499386) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 9298240003512342544486) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 972881983854805024) (lf 17114718439) (lf 17114718439)) (lf 3424627))) (node (node (node (lf 1253511) (lf 1008901983103090734) (lf 1253511) (lf 1253511)) (node (lf 131953275027600) (lf 9297978767246163886132) (lf 131953275027600) (lf 131953275027600)) (node (lf 1761367) (lf 104465953480760) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1153040265150922822) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 1008918475777507404) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 1035927977907241014) (lf 8120639543) (lf 8120639543)) (node (lf 15101206689) (lf 6789077437138304417806) (lf 15101206689) (lf 15101206689)) (lf 3547567)) (node (node (lf 12684894363) (lf 1135039056419192944) (lf 12684894363) (lf 12684894363)) (node (lf 8338874188302428700867) (lf 9371927891819419615318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 855780696290361366) (lf 893003) (lf 893003)) (lf 3457357)) (node (node (lf 8486285992611741450374) (lf 126458199326806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124496039062568972) (lf 1022431474152505358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057856721) (lf 1153018272636338212) (lf 132507057856721) (lf 132507057856721)) (lf 3441021))) (node (node (node (lf 5033385995) (lf 1008905281503756340) (lf 5033385995) (lf 5033385995)) (node (lf 12550856883) (lf 9371909858729212428340) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 15235252284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007707)) (node (node (lf 12147957909) (lf 1035945570965700694) (lf 12147957909) (lf 12147957909)) (node (lf 11585104750433446281242) (lf 963872582892437562) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 107598678076773038304280644) (lf 7674566188674247294990) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293461)) (node (node (lf 2214780943) (lf 131953073193006) (lf 2214780943) (lf 2214780943)) (node (lf 12027664485213765386246) (lf 9298167939321234718810) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1958091) (lf 87971265249306) (lf 1958091) (lf 1958091)) (lf 3440987)) (node (node (lf 11879653543) (lf 138553498501216) (lf 11879653543) (lf 11879653543)) (node (lf 1712271) (lf 1130517865746268182) (lf 1712271) (lf 1712271)) (node (lf 958515) (lf 7674692308155511570480) (lf 958515) (lf 958515)) (lf 12080021509)))) (node (node (node (node (lf 1335435) (lf 15033475168) (lf 1335435) (lf 1335435)) (node (lf 11142328842871013425166) (lf 837765196256067630) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16174948553) (lf 140752723378208) (lf 16174948553) (lf 16174948553)) (node (lf 1859763) (lf 140750240546872) (lf 1859763) (lf 1859763))) (node (node (lf 3154239499) (lf 100063611633671) (lf 3154239499) (lf 3154239499)) (node (lf 103915996881045) (lf 1135006070466347060) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547387064346) (lf 1044959921408114758) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 2089087)) (node (node (lf 5972893717) (lf 1026943869269082208) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 1135009369001230394) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 855771900062990356) (lf 1908841) (lf 1908841)) (lf 3473717)) (node (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 9298194964217533874272) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 1153018272367902752) (lf 16980484301) (lf 16980484301)) (lf 3309929))) (node (node (node (lf 188423) (lf 16912539772) (lf 188423) (lf 188423)) (node (lf 8781505959233624260750) (lf 1035923579860729902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1022435873809694758) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 17181409340) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956877) (lf 102263642062906) (lf 9731956877) (lf 9731956877)) (node (lf 135802505339063) (lf 9371909859828724056118) (lf 135802505339063) (lf 135802505339063)) (node (lf 139653010899158) (lf 6493974566855176880140) (lf 139653010899158) (lf 139653010899158)) (lf 141304224686305)) (node (node (lf 6107127827) (lf 1144039658738401380) (lf 6107127827) (lf 6107127827)) (node (lf 3825606689) (lf 8855473095452583051340) (lf 3825606689) (lf 3825606689)) (node (lf 132506789404841) (lf 84672461881366) (lf 132506789404841) (lf 132506789404841)) (lf 3440961)) (node (node (lf 56628003266595) (lf 117661435084876) (lf 56628003266595) (lf 56628003266595)) (node (lf 1679563) (lf 9372081023002843512934) (lf 1679563) (lf 1679563)) (node (lf 17114718383) (lf 1153030366995988512) (lf 17114718383) (lf 17114718383)) (lf 3375481))) (node (node (node (lf 1253509) (lf 1080959577141149742) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 8855274923874838855732) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788950) (lf 972878682836893752) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 17181573200) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1080976069681348684) (lf 10403094675) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 9372026953419035902006) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 141302345441441) (lf 82472901722126) (lf 141302345441441) (lf 141302345441441)) (lf 3227913)) (node (node (lf 10805747853) (lf 139646903238776) (lf 10805747853) (lf 10805747853)) (node (lf 6778626117) (lf 8486529212276024311894) (lf 6778626117) (lf 6778626117)) (node (lf 909355) (lf 855787293360226326) (lf 909355) (lf 909355)) (lf 3260753)) (node (node (lf 1384489) (lf 139652339056726) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1022405086275698708) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419314385) (lf 1153040262869221412) (lf 141303419314385) (lf 141303419314385)) (lf 3359103))) (node (node (node (lf 13624254603) (lf 1035926879402246196) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 8855419039062914973748) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 140754334220348) (lf 66526963769431) (lf 66526963769431)) (lf 2056411)) (node (node (lf 5838659603) (lf 117656804851798) (lf 5838659603) (lf 5838659603)) (node (lf 105016045559979) (lf 8855419042361449857082) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108474179749) (lf 1153018271159943182) (lf 128108474179749) (lf 128108474179749)) (lf 3359007)) (node (node (lf 157232310435854) (lf 100067638165556) (lf 157232310435854) (lf 157232310435854)) (node (lf 14430052551) (lf 1026940569861783642) (lf 14430052551) (lf 14430052551)) (node (lf 2056395) (lf 855785094605373466) (lf 2056395) (lf 2056395)) (lf 3318163)) (node (node (lf 12416524453) (lf 15301804132) (lf 12416524453) (lf 12416524453)) (node (lf 1630351) (lf 140752723296278) (lf 1630351) (lf 1630351)) (node (lf 811059) (lf 1044939578966605872) (lf 811059) (lf 811059)) (lf 12214255621))))) (node (node (node (node (node (lf 286739) (lf 12483338298) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 1022407286104293408) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007267) (lf 127555160834096) (lf 2007267) (lf 2007267))) (node (node (lf 13624369291) (lf 1135006071204577332) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 8855446060660679245876) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901705) (lf 127558584090728) (lf 8120901705) (lf 8120901705)) (lf 1711436586065756220)) (node (node (lf 819738705199775878) (lf 1008926172358901850) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227824150620029098) (lf 8855446063959214129210) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 855787292823355406) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 15100813465) (lf 123157382692916) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 9298194960918998990938) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 1153049058291286042) (lf 7584194661) (lf 7584194661)) (lf 3490145))) (node (node (node (lf 1089541) (lf 15436128358) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 9298122879135705120814) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 1022425978070679588) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131109) (lf 118759604551736) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 1144014369836744758) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 8412553067204515938358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020317460381850) (lf 15235481688) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1720444884832141422)) (node (node (lf 10805780631) (lf 1135030260460388448) (lf 10805780631) (lf 10805780631)) (node (lf 105015911309487) (lf 8265123241897275113548) (lf 105015911309487) (lf 105015911309487)) (node (lf 66527500755017) (lf 6936768486617095995412) (lf 66527500755017) (lf 66527500755017)) (lf 3473719)) (node (node (lf 10773348921001831055364) (lf 139650191573046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 9372081019704308629600) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 7969822190140798730272) (lf 8523735143) (lf 8523735143)) (lf 3408241))) (node (node (node (lf 1368199) (lf 810743599364210734) (lf 1368199) (lf 1368199)) (node (lf 7583703081) (lf 9372080992216517935150) (lf 7583703081) (lf 7583703081)) (node (lf 5973368853) (lf 104465416609840) (lf 5973368853) (lf 5973368853)) (node (lf 8121147479) (lf 140753059168360) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1144016568389681157) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 9371927874227233570870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556703776) (lf 7674638245168773726220) (lf 193520556703776) (lf 193520556703776)) (lf 141304291786976)) (node (node (lf 14698111123) (lf 1135033558861054054) (lf 14698111123) (lf 14698111123)) (node (lf 1441184869865881632) (lf 1135019264605880396) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8855486620552901755048) (lf 7305631311597431685142) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661)) (node (node (lf 88859811120685952419553286) (lf 131955086458956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1794251) (lf 1022420478901846028) (lf 1794251) (lf 1794251)) (node (lf 13577312605488510992464) (lf 127554087092256) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506553))) (node (node (node (lf 1646737) (lf 1144009971924451374) (lf 1646737) (lf 1646737)) (node (lf 3691405331) (lf 8412634130898297126964) (lf 3691405331) (lf 3691405331)) (node (lf 14564384919) (lf 140749837197368) (lf 14564384919) (lf 14564384919)) (lf 13872496543863466164312)) (node (node (lf 12013756563) (lf 1135019265344110668) (lf 12013756563) (lf 12013756563)) (node (lf 101717040857240) (lf 8265060181606887161914) (lf 101717040857240) (lf 101717040857240)) (node (lf 843875) (lf 7674539167076483022862) (lf 843875) (lf 843875)) (lf 3244301)) (node (node (lf 87971266199692) (lf 100067235512366) (lf 87971266199692) (lf 87971266199692)) (node (lf 8412634141899923931268) (lf 1080981566367072342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 1153035863883120662) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473749)) (node (node (lf 3288670245) (lf 14630715482) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697804) (lf 1130506870495608852) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445818464107210014896) (lf 6936804530807277813808) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 13690830855) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 139654083887216) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226405969936) (lf 1022424878290599968) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023651) (lf 7674692312553558081592) (lf 2023651) (lf 2023651))) (node (node (lf 9887797105876965343236) (lf 1144013270459334708) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661720085) (lf 8855464075059188760628) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 1022425980218163268) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304224719037)) (node (node (lf 1253401) (lf 1080983766262743130) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 8486529196882861523002) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563297027211302) (lf 1153035863346249742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440943)) (node (node (lf 2617548835) (lf 12080578612) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 9372026973210245202010) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 855775199403229216) (lf 7315693645) (lf 7315693645)) (lf 3424613))) (node (node (node (lf 565253) (lf 983045) (lf 565253) (lf 565253)) (node (lf 96218744414351) (lf 9298140893534214635566) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 16845668388) (lf 1728595) (lf 1728595)) (node (lf 1024117) (lf 1153049060304551992) (lf 1024117) (lf 1024117))) (node (node (lf 5435957263) (lf 981886982274367546) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 8855355989767643299894) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843415) (lf 15571116136) (lf 1843415) (lf 1843415)) (lf 17249067199)) (node (node (lf 12416393365) (lf 1035953267681312868) (lf 12416393365) (lf 12416393365)) (node (lf 1144019321196298414) (lf 9371927886321861476428) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454227497) (lf 8560117993903508357140) (lf 62129454227497) (lf 62129454227497)) (lf 3440955)) (node (node (lf 810740302977712260) (lf 123157785346106) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638077641) (lf 9372026978707803340900) (lf 15638077641) (lf 15638077641)) (node (lf 17114734831) (lf 855787294031314976) (lf 17114734831) (lf 17114734831)) (lf 3506545))) (node (node (node (lf 598033) (lf 963865986695086126) (lf 598033) (lf 598033)) (node (lf 132503030849681) (lf 8264961099116549947444) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531287650886631444) (lf 1044959919931719728) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 8523800631) (lf 127556503011396) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 963882479369502796) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 9371954895824997842998) (lf 1515577) (lf 1515577)) (node (lf 17248821465) (lf 8560172032700990390284) (lf 17248821465) (lf 17248821465)) (lf 3293443)) (node (node (lf 981886983751221386) (lf 1144040758115811430) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 8855419057754612645974) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 1153009475603660822) (lf 909421) (lf 909421)) (lf 3293511)) (node (node (lf 127005875298467) (lf 119861129461846) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1022408384407977998) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 6936768495413189017636) (lf 141303419363537) (lf 141303419363537)) (lf 3375485))) (node (node (node (lf 7379454317793767374980) (lf 918833288956182580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 8043744285419708792884) (lf 12550840499) (lf 12550840499)) (node (lf 16577650887) (lf 1022431477239513148) (lf 16577650887) (lf 16577650887)) (lf 13872496542763149099064)) (node (node (lf 3556974613) (lf 1008923973201428566) (lf 3556974613) (lf 3556974613)) (node (lf 1531963) (lf 9298077849736501100602) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 6789122473134578204686) (lf 1859747) (lf 1859747)) (lf 3195157)) (node (node (lf 103364831641740) (lf 119858445107246) (lf 103364831641740) (lf 103364831641740)) (node (lf 1630279) (lf 9372081014206750490710) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 855771900465643546) (lf 1941707) (lf 1941707)) (lf 3490135)) (node (node (lf 7046832169) (lf 126458870415456) (lf 7046832169) (lf 7046832169)) (node (lf 14027415695) (lf 140752723279892) (lf 14027415695) (lf 14027415695)) (node (lf 9445818463007429755056) (lf 8560118009296671146032) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 138547525812229)))) (node (node (node (node (lf 1335431) (lf 14630821978) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 6715425586424339398702) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 15235022880) (lf 14027432137) (lf 14027432137)) (node (lf 2056403) (lf 882809992917844024) (lf 2056403) (lf 2056403))) (node (node (lf 918813498284261508) (lf 1080963975187660854) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447573) (lf 1035926878395613236) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159866572952) (lf 1022435875957178438) (lf 123159866572952) (lf 123159866572952)) (lf 1153060609606975676)) (node (node (lf 5972893719) (lf 1135026961791287386) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 1080966173204283450) (lf 68723570860085) (lf 68723570860085)) (node (lf 8781695141208057757862) (lf 6051252713483388846100) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375413)) (node (node (lf 11208532131) (lf 112162400469046) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 8486529217773582450784) (lf 7047028805) (lf 7047028805)) (node (lf 16175177933) (lf 855780696961450016) (lf 16175177933) (lf 16175177933)) (lf 3424615))) (node (node (node (lf 1613957) (lf 16912449541) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 9298167915131978907694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 1022420480646676518) (lf 6107586627) (lf 6107586627)) (node (lf 958517) (lf 7969930291925018607676) (lf 958517) (lf 958517))) (node (node (lf 3288604689) (lf 1080966174076698682) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 8265105215404137693238) (lf 105015777091763) (lf 105015777091763)) (node (lf 17114554583) (lf 5903597691702104670220) (lf 17114554583) (lf 17114554583)) (lf 141304359002353)) (node (node (lf 14564139161) (lf 125353386246244) (lf 14564139161) (lf 14564139161)) (node (lf 4094107697) (lf 8855464088253328293964) (lf 4094107697) (lf 4094107697)) (node (lf 108807751488355205353373736) (lf 855768601662275606) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3350935)) (node (node (lf 1026919682362613892) (lf 12483231802) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107537483) (lf 9372026979807314968678) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 12751994912) (lf 1958119) (lf 1958119)) (lf 3506547))) (node (node (node (lf 1384583) (lf 1026916381478387758) (lf 1384583) (lf 1384583)) (node (lf 1080961229026295952) (lf 9371765743541136310324) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587159) (lf 124807321944120) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 17181491270) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422724115) (lf 1035940073407561804) (lf 3422724115) (lf 3422724115)) (node (lf 8120639541) (lf 9298194941127789690934) (lf 8120639541) (lf 8120639541)) (node (lf 17248821409) (lf 855766402102116366) (lf 17248821409) (lf 17248821409)) (lf 3383707)) (node (node (lf 10403094669) (lf 1135039056553410672) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 8855446079352376918102) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 855785094336938006) (lf 892971) (lf 892971)) (lf 3490125)) (node (node (lf 8486322021408760414342) (lf 131955757547606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 15234875406) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419347153) (lf 8560118002699601379364) (lf 141303419347153) (lf 141303419347153)) (lf 3473789))) (node (node (node (lf 9597722763) (lf 1008905281637974068) (lf 9597722763) (lf 9597722763)) (node (lf 12282388643) (lf 8265123228703135580212) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 16845865020) (lf 1777753) (lf 1777753)) (lf 1007675)) (node (node (lf 810731505810817156) (lf 1035945571099918422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104750433446215706) (lf 9298122885732774887482) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 107598678076773038304280612) (lf 87970459942926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391)) (node (node (lf 1812127759) (lf 11677925422) (lf 1812127759) (lf 1812127759)) (node (lf 12027736542807803314182) (lf 9371954915616207143002) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958059) (lf 1153009475872096282) (lf 1958059) (lf 1958059)) (lf 3473755)) (node (node (lf 12416524455) (lf 139653010145376) (lf 12416524455) (lf 12416524455)) (node (lf 16040730767) (lf 1022435872735952918) (lf 16040730767) (lf 16040730767)) (node (lf 974947) (lf 103365904662576) (lf 974947) (lf 974947)) (lf 12080685108)))) (node (node (node (node (lf 1597579) (lf 15033491552) (lf 1597579) (lf 1597579)) (node (lf 97318524510375) (lf 9371783754641110941742) (lf 97318524510375) (lf 97318524510375)) (node (lf 16175079633) (lf 140754333990944) (lf 16175079633) (lf 16175079633)) (node (lf 1728691) (lf 7969876246530466807864) (lf 1728691) (lf 1728691))) (node (node (lf 9961448974183116652550) (lf 100064618807350) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 1144013269855305780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1558312547386998810) (lf 140752723689542) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 1720444884832141422)) (node (node (lf 3825475609) (lf 1035951068658057312) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021045) (lf 9372080998813587701818) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243941) (lf 1153009475469443092) (lf 62129454243941) (lf 62129454243941)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 125356540198966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 9298240000213807661152) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 6936804522011184791584) (lf 1957999) (lf 1957999)) (lf 3391851))) (node (node (node (lf 319495) (lf 17046683653) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 1080959576134516782) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1130522264866586662) (lf 14698569923) (lf 14698569923)) (node (lf 138554908639412) (lf 14497071192) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805715087) (lf 1135009369000722437) (lf 10805715087) (lf 10805715087)) (node (lf 101717107859607) (lf 8265123229802647207990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 6789122472035066576908) (lf 1843297) (lf 1843297)) (lf 1157564759124345056)) (node (node (lf 3959644171) (lf 1080990363332509798) (lf 3959644171) (lf 3959644171)) (node (lf 175925887434800) (lf 1035940072535146572) (lf 175925887434800) (lf 175925887434800)) (node (lf 132506789388489) (lf 1153006177068728342) (lf 132506789388489) (lf 132506789388489)) (lf 3473729)) (node (node (lf 56628540203047) (lf 119860458373196) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 1135039055815180400) (lf 13758980291) (lf 13758980291)) (node (lf 1958063) (lf 1153035864554209312) (lf 1958063) (lf 1958063)) (lf 3408249))) (node (node (node (lf 1384581) (lf 95665565057029) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 9297996781644673400884) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 12348842040) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 127557845188696) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1080976069815566412) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974313) (lf 1135007169977974838) (lf 101717107974313) (lf 101717107974313)) (node (lf 141302345375905) (lf 1153003977508569102) (lf 141302345375905) (lf 141302345375905)) (lf 3260681)) (node (node (lf 12684894357) (lf 139647037456504) (lf 12684894357) (lf 12684894357)) (node (lf 97926681079912863791333380) (lf 1026938370838528086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 936853186164686870) (lf 811083) (lf 811083)) (lf 3342673)) (node (node (lf 2751782949) (lf 123159932829786) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 1022407285298987028) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419314353) (lf 101166210285606) (lf 141303419314353) (lf 141303419314353)) (lf 3383707))) (node (node (node (lf 10403045515) (lf 1080962875541815348) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 981883682867068980) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 124808529952848) (lf 66526426882121) (lf 66526426882121)) (lf 2056379)) (node (node (lf 5838921751) (lf 1135024762768031830) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559963) (lf 981886981401952314) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074085041039229124) (lf 855785093800067086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408159)) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 9298185953719744233562) (lf 14430036163) (lf 14430036163)) (node (lf 2056363) (lf 12751945754) (lf 2056363) (lf 2056363)) (lf 3375457)) (node (node (lf 15637749925) (lf 138553766936676) (lf 15637749925) (lf 15637749925)) (node (lf 1958031) (lf 140754333909014) (lf 1958031) (lf 1958031)) (node (lf 679987) (lf 140750240481328) (lf 679987) (lf 679987)) (lf 12214902838))))) (node (node (node (node (node (lf 548883) (lf 12483354682) (lf 548883) (lf 548883)) (node (lf 3959808043) (lf 139653412798566) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192721) (lf 1022408385615937568) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 17181311024) (lf 2007251) (lf 2007251))) (node (node (lf 7453250302387237781643) (lf 1144013269854748677) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 9298167918430513791028) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901657) (lf 17181425763) (lf 8120901657) (lf 8120901657)) (lf 1711436586065690684)) (node (node (lf 963853893275631750) (lf 1026940570734198874) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 1008908579166224442) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273252903) (lf 936853185627815950) (lf 57731273252903) (lf 57731273252903)) (lf 3162407)) (node (node (lf 15100813457) (lf 125356405981236) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 9371981937213971415130) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 6789140497428692369440) (lf 8389533805) (lf 8389533805)) (lf 3514795))) (node (node (node (lf 106501) (lf 16107044869) (lf 106501) (lf 106501)) (node (lf 105015240155279) (lf 9371909855430677545006) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353737) (lf 1022435873675477028) (lf 132506252353737) (lf 132506252353737)) (node (lf 991349) (lf 1153040264211398712) (lf 991349) (lf 991349))) (node (node (lf 1140973581) (lf 1144014369366392839) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 837769594302578742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101288663) (lf 1044959922616074328) (lf 15101288663) (lf 15101288663)) (lf 17249067255)) (node (node (lf 12416393367) (lf 1144037459580928096) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866551) (lf 8855419052257054507084) (lf 140200551866551) (lf 140200551866551)) (node (lf 66527500754985) (lf 7231952420594004721684) (lf 66527500754985) (lf 66527500754985)) (lf 3277113)) (node (node (lf 99517145063587) (lf 112162668904506) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564270277) (lf 9298194966416557129828) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 101165807632416) (lf 7449927727) (lf 7449927727)) (lf 3441009))) (node (node (node (lf 1630343) (lf 819750798618968110) (lf 1630343) (lf 1630343)) (node (lf 7583703057) (lf 6863008549512073887796) (lf 7583703057) (lf 7583703057)) (node (lf 5570600981) (lf 1022431476434206768) (lf 5570600981) (lf 5570600981)) (node (lf 8121147447) (lf 7969885260326791331908) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1144016568860000314) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 8412724203990356328502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401054597152) (lf 7231952416195958210572) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 141304157569248)) (node (node (lf 12550627467) (lf 1135033558256893959) (lf 12550627467) (lf 12550627467)) (node (lf 4765294659) (lf 1144026463994839116) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 7674566193072293806102) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162439)) (node (node (lf 100617059377319) (lf 13691191372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663115) (lf 1022431474018287628) (lf 1663115) (lf 1663115)) (node (lf 13577312605488510992432) (lf 17181179936) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539321))) (node (node (node (lf 1384601) (lf 819754097153851444) (lf 1384601) (lf 1384601)) (node (lf 3959840803) (lf 8855355988668131672116) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415303) (lf 140752723574840) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466164280)) (node (node (lf 14161240211) (lf 1144026464464650316) (lf 14161240211) (lf 14161240211)) (node (lf 833265998702641304) (lf 8412634134196832010298) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1876195) (lf 84671925010446) (lf 1876195) (lf 1876195)) (lf 3326221)) (node (node (lf 103364831690900) (lf 102266258800686) (lf 103364831690900) (lf 103364831690900)) (node (lf 1026930679425286276) (lf 9372026971011221946454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 1153040261929697302) (lf 1958125) (lf 1958125)) (lf 3490133)) (node (node (lf 3825541157) (lf 138553095848026) (lf 3825541157) (lf 3825541157)) (node (lf 1062962225558880396) (lf 1022425976996937748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8892402629997261095088) (lf 855785096081768496) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 14362386518) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 16912449656) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078755344) (lf 1022425977802244128) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023635) (lf 7969840217733447778360) (lf 2023635) (lf 2023635))) (node (node (lf 1207006482650996740) (lf 918834388467810358) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 93091568025198314593337380) (lf 1026919679140855860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687640) (lf 15235317828) (lf 123159866687640) (lf 123159866687640)) (lf 141304224653501)) (node (node (lf 1677910037) (lf 1080983766396960858) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 1026922977675739194) (lf 1548349) (lf 1548349)) (node (lf 135805324288167) (lf 1153040261392826382) (lf 135805324288167) (lf 135805324288167)) (lf 3457327)) (node (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (node (lf 7047028807) (lf 1135026961187274842) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 91270202834976) (lf 8389501005) (lf 8389501005)) (lf 3457381))) (node (node (node (lf 1155205) (lf 1089656) (lf 1155205) (lf 1155205)) (node (lf 105015105904783) (lf 8412724199592309817390) (lf 105015105904783) (lf 105015105904783)) (node (lf 712787) (lf 1044959919126413348) (lf 712787) (lf 712787)) (node (lf 8389566517) (lf 12752224316) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 1008908580172857402) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695334) (lf 918834387595395126) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 17114603735) (lf 2097379) (lf 17114603735) (lf 17114603735)) (lf 17114783935)) (node (node (lf 14563877013) (lf 1080989263820882020) (lf 14563877013) (lf 14563877013)) (node (lf 139650796044470) (lf 8855446073854818779212) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500738633) (lf 1153022669609173012) (lf 66527500738633) (lf 66527500738633)) (lf 3506491)) (node (node (lf 1026913085091496068) (lf 125356808634426) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638143177) (lf 1135032458745413732) (lf 15638143177) (lf 15638143177)) (node (lf 1974511) (lf 1153024869437767712) (lf 1974511) (lf 1974511)) (lf 3359091))) (node (node (node (lf 79791760605869320014184452) (lf 981880385338818606) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318457376912) (lf 8412535051706494795828) (lf 97318457376912) (lf 97318457376912)) (node (lf 12544308436063285182484) (lf 140752723509296) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7986798679) (lf 17181474884) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 963882479503720524) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 8486529194683838267446) (lf 3825655861) (lf 3825655861)) (node (lf 15101272225) (lf 17181016076) (lf 15101272225) (lf 15101272225)) (lf 3416479)) (node (node (lf 10805797013) (lf 1144040757645852679) (lf 10805797013) (lf 10805797013)) (node (lf 14161600707) (lf 981902374564741206) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 7305658333195195957270) (lf 893027) (lf 893027)) (lf 3342663)) (node (node (lf 127005875364007) (lf 123159664394326) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1022413881966198798) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 855780697229885476) (lf 132507191877809) (lf 132507191877809)) (lf 3391869))) (node (node (node (lf 1006739467) (lf 918833289090400308) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 8265105214304626065460) (lf 12148170915) (lf 12148170915)) (node (lf 14430036119) (lf 1130517868296405052) (lf 14430036119) (lf 14430036119)) (lf 1024123)) (node (node (lf 10182836929063844724740) (lf 1008923973335646294) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 32439015923739) (lf 9371864826031473524794) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 855771899660337166) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 2214813719) (lf 123156980039726) (lf 2214813719) (lf 2214813719)) (node (lf 56630687899719) (lf 8412724223781565628506) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941675) (lf 7305631313796454940698) (lf 1941675) (lf 1941675)) (lf 3359067)) (node (node (lf 7046897705) (lf 131956428636256) (lf 7046897705) (lf 7046897705)) (node (lf 1712327) (lf 1022405086409916438) (lf 1712327) (lf 1712327)) (node (lf 974965) (lf 1153022671488221232) (lf 974965) (lf 974965)) (lf 11678031918)))) (node (node (node (node (lf 1597575) (lf 14630469639) (lf 1597575) (lf 1597575)) (node (lf 11142328842871013457958) (lf 8264952088618760306734) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 15101206733) (lf 16845635616) (lf 15101206733) (lf 15101206733)) (node (lf 2056371) (lf 972881985465417784) (lf 2056371) (lf 2056371))) (node (node (lf 1171471) (lf 100063611633669) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 1080962874669400116) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794139) (lf 1130522267014070342) (lf 1794139) (lf 1794139)) (lf 1153060609606910140)) (node (node (lf 2214797333) (lf 1135026961925505114) (lf 2214797333) (lf 2214797333)) (node (lf 8389107765) (lf 9298239979323086733370) (lf 8389107765) (lf 8389107765)) (node (lf 9076843046387410583718) (lf 6789122476433113088020) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391797)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 8855464099248444571744) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 7674638256163890004000) (lf 16980484325) (lf 16980484325)) (lf 3457383))) (node (node (node (lf 1105927) (lf 16912523388) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 9371954891426951331886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 124807321796646) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 1153040264479834172) (lf 16980549861) (lf 16980549861))) (node (node (lf 5436088337) (lf 1080966174210916410) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 963870383869182006) (lf 105015777091751) (lf 105015777091751)) (node (lf 2089179) (lf 6493893502061884063756) (lf 2089179) (lf 2089179)) (lf 141304359002337)) (node (node (lf 7969822190145161576596) (lf 1135032459349426276) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094107681) (lf 1026932873280389196) (lf 4094107681) (lf 4094107681)) (node (lf 132506789404901) (lf 7305604289999667413014) (lf 132506789404901) (lf 132506789404901)) (lf 3375425)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 1135033558257041510) (lf 6107521091) (lf 6107521091)) (node (lf 16040911023) (lf 140750240350240) (lf 16040911023) (lf 16040911023)) (lf 3539315))) (node (node (node (lf 1646727) (lf 1035923580733145134) (lf 1646727) (lf 1646727)) (node (lf 131953274978448) (lf 7527109350565335220276) (lf 131953274978448) (lf 131953274978448)) (node (lf 48934106488855) (lf 972878681226281016) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 1153040265822011472) (lf 17114783959) (lf 17114783959))) (node (node (lf 3422773267) (lf 1035940073541779532) (lf 3422773267) (lf 3422773267)) (node (lf 8120639529) (lf 1080963974181027894) (lf 8120639529) (lf 8120639529)) (node (lf 141302345441489) (lf 7305586271203111387150) (lf 141302345441489) (lf 141302345441489)) (lf 3178761)) (node (node (lf 12684845205) (lf 138547391594616) (lf 12684845205) (lf 12684845205)) (node (lf 6778560579) (lf 9298167937122211463254) (lf 6778560579) (lf 6778560579)) (node (lf 909411) (lf 7969822184643240591382) (lf 909411) (lf 909411)) (lf 3211601)) (node (node (lf 8486322024707362447494) (lf 14362280022) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082829) (lf 140752723230734) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419347121) (lf 1153022670682914852) (lf 141303419347121) (lf 141303419347121)) (lf 3506557))) (node (node (node (lf 10403029131) (lf 1026919680013271092) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 8412697181293080428596) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 1044959920737026108) (lf 6510288983) (lf 6510288983)) (lf 2072827)) (node (node (lf 1237015) (lf 1080981567373705302) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 9371909862027747311674) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076771388835266596) (lf 1153009475066789902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277079)) (node (node (lf 157232310468630) (lf 138550143057966) (lf 157232310468630) (lf 157232310468630)) (node (lf 98531217821732469624815622) (lf 8486529214475047567450) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 91269800181786) (lf 1859787) (lf 1859787)) (lf 3490139)) (node (node (lf 15637749927) (lf 126459138850916) (lf 15637749927) (lf 15637749927)) (node (lf 1663175) (lf 15234940950) (lf 1663175) (lf 1663175)) (node (lf 974931) (lf 1153024870511509552) (lf 974931) (lf 974931)) (lf 12080021511)))) (node (node (node (node (lf 1597587) (lf 15301640197) (lf 1597587) (lf 1597587)) (node (lf 105015240155307) (lf 8265060175009817395246) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948497) (lf 1022408385884373028) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056518695862450) (lf 107764488110136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11745239183) (lf 1135007169977434117) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 9372080995515052818484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388194831515674) (lf 1130522267685158992) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1720444884832141422)) (node (node (lf 5972959257) (lf 1080987064931844192) (lf 5972959257) (lf 5972959257)) (node (lf 16980091067) (lf 8486466156383682871372) (lf 16980091067) (lf 16980091067)) (node (lf 66527500755045) (lf 6493992585651732906004) (lf 66527500755045) (lf 66527500755045)) (lf 3359031)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 9372026976508780085344) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 855785095008026656) (lf 7584211047) (lf 7584211047)) (lf 3457387))) (node (node (node (lf 581639) (lf 17046741118) (lf 581639) (lf 581639)) (node (lf 3288719401) (lf 9298239972726016966702) (lf 3288719401) (lf 3288719401)) (node (lf 14698569875) (lf 15235072038) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1044953873557291096) (lf 2023543) (lf 2023543))) (node (node (lf 11879456911) (lf 1135009369605242938) (lf 11879456911) (lf 11879456911)) (node (lf 105015642742935) (lf 8412697182392592056374) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 7674566187574735667212) (lf 53332287299617) (lf 53332287299617)) (lf 141304291885296)) (node (node (lf 6107127819) (lf 1080990363466727526) (lf 6107127819) (lf 6107127819)) (node (lf 175925887434784) (lf 9371981929517390020684) (lf 175925887434784) (lf 175925887434784)) (node (lf 132506789388457) (lf 6125039690877872898070) (lf 132506789388457) (lf 132506789388457)) (lf 3506497)) (node (node (lf 88858040197222780681601030) (lf 123158993305676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 9372081028500401651824) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 118757993938976) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 1646725) (lf 95666438078510) (lf 1646725) (lf 1646725)) (node (lf 3557187619) (lf 9371783757939645825076) (lf 3557187619) (lf 3557187619)) (node (lf 14564384979) (lf 15235219512) (lf 14564384979) (lf 14564384979)) (node (lf 16577650871) (lf 17181638744) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 112159112495180) (lf 10403111059) (lf 10403111059)) (node (lf 101717107974297) (lf 1144014369366933558) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214162190496) (lf 6789095451536813932558) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3293449)) (node (node (lf 12684894349) (lf 1144052852743716988) (lf 12684894349) (lf 12684894349)) (node (lf 125907840311491) (lf 9298185951520720978006) (lf 125907840311491) (lf 125907840311491)) (node (lf 811051) (lf 12751912982) (lf 811051) (lf 811051)) (lf 3375445)) (node (node (lf 3288670247) (lf 125358956118106) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027697860) (lf 1130500273425743892) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789224625) (lf 12752044070) (lf 132506789224625) (lf 132506789224625)) (lf 3408255))) (node (node (node (lf 11476787339) (lf 1080962875676033076) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 9298140896832749518900) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288969) (lf 124809066823768) (lf 6510288969) (lf 6510288969)) (lf 2072701)) (node (node (lf 84023517546404981246148614) (lf 1135024762902249558) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 9298140900131284402234) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003074085041039229092) (lf 7231952417295469838350) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490079)) (node (node (lf 270361) (lf 112162266251316) (lf 270361) (lf 270361)) (node (lf 15503777987) (lf 9371972930014716657754) (lf 15503777987) (lf 15503777987)) (node (lf 1663147) (lf 1153035864151556122) (lf 1663147) (lf 1663147)) (lf 3408225)) (node (node (lf 12416589993) (lf 139653278580836) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074081079438) (lf 15234973722) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 111830139851395718072385586) (lf 107763951239216) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12214255623))))))
set_option maxRecDepth 524288 in
private def p26628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb436c4fab9416090c4bb4fa99486090c5de434f870a13ac1a7861e9f4f187c07480869f4b15e410982110c3e3e8e21c843b0045021e2bc8577010e3bc26d7cdaf1c260cec6fb4fa182da059c03b80949f3f16942854f9d843e08741614f9b841a0c9411c4f998082011411b46a58ce619c45c945a78b4e19243524d7380aa00540d84d4b808601141654cf59ae6352c0ba8cf49f2f16bc20c85e89f2b16bc20f85e89e6f39ac3c44729840e1ca23e7cf370f9d1ca62d4866f0e513e4e315858b0d0719bc3414f91862620127c7c02f006a108c1f44f8d806200cc5f18c2305163142736ce6d067d1a1633786849d07081c7414f8b8b5e10742f44f898b56179276ac3271ef11ca63418ed50e513e1e0c1833e9f0b1f64369833c9e0f19bc78386828f1f0974147471b8f1e1eac38d4f8384b60b3c1574f818aea17a2750cea10bfd3dfe0ee8c409ecb0884113830c811f013c7b2808e9efb16bc20e85e29ef7016402e824e9ef316b43594f778b56144a7bace2d1ee7375c2788e229ee300cc01a8d871b5213c46d04f6f9d3a1cda3b7c76f0fba1df42604f6d8f561e3a7b5c6790cfa089c19846db8f721b6c027441188223d6e7ad804e9ebb013c7ae81a29ed31e343e087d28f97088c0e946f58f921bd23d8c7d10f6217fa376c7cb0dd93d9e027808b1ecb1b8c36c4429885201b2391c7c10e453d8e31987b38f821ecc2ff47178fa21c5a7b0c7570dc71f2c3714c0386620b0a5fecc0302de2ff2484c3550895241e484890700d93d7e02781a51ebb1c0c36c4f5b8db61ee43ac4f599cda0cf27abc13500d93d56089812108b53d4e738862d0aa61a02250c2f51e9e12827a8c2cb0586037c09381069dfb19e42dd8efc9e9f1cc43a187789e9b19e432a85b30d653d2e33a8e689e93131474dce9b0edd082610481a29e8f03240c4479f8f3e1aca3b5c7c10ed51f6e3a187308f2f1eac3cb47298fb61ca434fc6710d3e17e41784f458ce2192c34f4f438f9a1f743ed869c9e831dfc2614f3f9d3a1f3276dc6751db53aae33a81411cde0bcc2b18eaa9e7b19d40a0849c9e770334215806b04ad3ce61288dfc9e6f1f443bf4f358aee18642524f338b7a1602798c5431e5f07fc1754f2d88de0b2a795c41907fd3ca61dd83de9e4f0ea40364f258a36178a1e4c67d1cca0c2c733827904f60f22791c5930d891b7636e804e9ccb19f42bf821104263992790c43308b53c7e2ca85e28f3f184418245658f3e159278ec5b10b013c6e337864b0d411b3e36787ce8dab19cc1da858f0da93c6610685809e2f19fc35f4f158fba1dba789c18309893c461c18e629d2f19f474b4785878e1602368c6d10f093c3e06f810a891f11dc22d448b891601a424742538402093a128c25300c60942786c5a91e1719c4326869e878f0f1c1e180229e1319c43408f079dc23c1633886490b4a1a7a286c4e50a193c0e27485b50706196c28c4f018b1e1a2e316868a9dff1ad43594efd86521aca77dc32b0d653be627484ed03a51dde36887769dd319f477443cb8fa21dc21e4c3cb0792008a77bc3c1077a008a77ac08506a2039c0114ef38a3a142a778c4eb09da008a351c6710d451d4e3d587529ddf166c34b4eed8b8e1f3c3e887a49dd739ac3d14ee9863e1a6236ac7df0d9e1dc43ed86d50f9a1a042f884989dcf168434e4ee589ce18dc2cb84fe9dc7083411c4ee19daa1f6a3cac7c10f293b7e103821685cb0b942b24ed38d4a3b4c10b4edd8aca1dd43d5879e9db70984178469d8ce21a7276cc13505d53b5e3b78ed58fba1f32387c7ab0e1d3b4e38787ab0fc53b4606c80f48dbb1e8436e42a784ee187c07182c4853b0a7430482a69d9f01140f9822303a13b3615d82e89d9709b41824ec984d60b12731c65d1cc53b1e26a84d30bd1118e22f84630c3d3b16018812d00d93b0e0ca81ae9d830fdc75f838507de0d241ef4ebf873a0e7c1ef4ebd8b6a0eec2c04d1982aa056468c4ebb88da11a430f4eb9808e0e8c0364dc99b92170c6de4eb78d5a366a75ac67d065d3ace0a7815305493ac60ad815f05491c0e3e587029d5b07c47564eaf82620622756c045032a07523a3c7c90e8d1a2633787290e5e1b5436887cd0eee126c24e85f10aa61a22755c5fd093d3aa633b85970c6e1a4a753cea30d123a963e686d50e521ebc178855f0bfd3a8e2a785550bfe0bc4750c7b30f821cb274fc42f08ee116274ec7dd0e513a6e3ee877c9d331dbc218835b0daa1d7c22544fd89ce13f274bc307061218242b786989d2b197c30f4e938cf60efc2524e918cee166c1df86990c0e12923a0c7e706821b4e36987409d1f050417c4e8d9cd61df2745c0fd02ed1a1e343855505e13a161af80228e5719c474286d50f9a39fc39586cf0fbe1a8435185ef0a9a1a0a73fc2f30be639fa744c7df1d0f1f443954e858ce21ca43ed82f30bf21a82741c25d05e13a060c182d5067d39fe17a85550d0539f6338876f0ee21b5436787cd0fbe1a042a6869c9cf7146c333479d8282081c24d85fd05f10b963e8879c85c70b9403382e29cf3188c2c786829cef09cc13c81d49ceb11ec3228e738c520b543344e718ce610c424c4e6f8ce6050417a4e6d8e6e39ae3ee87da9cd319343504e67894a18741854e65894a10f421f80229cc713a42db81cf0a31150e030806704ad15062a0806b0a85) (q (ReplayFast.packedGroup 6 0x11e422d507d88f2112a83dc1230209194627286510f6541e61368306a0ef146c289507584c2050417c85631e7941ce3c68668a0e31b7c3e6506f80d6019c24a506d81fa194c247c42f091d41ae3118fbca0d303f4790506781fa194c790506584c20bca344c68905e5418e38e85fe83af07d40eb479f8ace15bc3cf50618c02182435985750609417e2dd820d0f3d4176099849500ca062282dc13105d1416636887c4a0af09b41504ff9885e3fe282ac0610929414e31690519f7a413e76b8e8ea09b154c340504b863a1a62824c14b0791411e0a58e92a08b10bc22550438c9611dc820c6a11d1a130a81fc26d0c3d40f634287cf098540ee185820d06650a063b1878d0f6611341408668a0730e640f78f5b9eb6103281bc6410c4639f281ac7df20671b3c34050318b1618ac340502f8c8240968128e8ea02310c4808502d8c5a192c23b902ba036130a814c34d06c5409e1978e40a04b1ddc3f286a0a0470964810c6350f6540463168e7d8fba39f424c87df2021407e3dd8e6b0d41407623d84c2a0371dfc3be90198d9e39ac80bc681202b153434e50139cd61264808c5590d39403e1b684588ecb0d6c2c68631085e112c3b2875f1eda1d6c2798459201b146c1b68510a0171ddc24d50099dc21a0a803c5b70a2140163b387d6a0071f5c7f7c6d11ec91b863b686e09fa3188c3228fd108f239c41b687731fde1442800c625086611e47a84fff83ee07427fec3cb09313fee3168fbc8e6b1cd40274ff988f211627fbc5970c6e1a427fac31f065d3fce04083fe8ed31da43dd4ff1875e394a7f7c78d0a3619927f6c1831fd7370c6dd84571a990d862cc836109f93fa6338825d0d3a3f9e3d887de9fcb0b3414f4fe38eee1b827a8c35b1ea13f8603e80a29fbf1b3c3de4fdd826a12527edc6250a3e199a7ecc2030a913f5e23b8f418fba3d027eac31b06153f4e31184810fba1ef43344fd1886611e473884590ed61dca7e7c20d06093f267e4849c8e631cc43b84fcd8a3e3b562c68ed49ea33d447474fcb87963a3a7e4ced70d0507860f781e10f7d3f1e7cf8fb08fbb0f2c36787dc9f8b0d6c23b842f0c62112a37ac0ff0dea1b327e1ce9b09853f062798fbf88961d9c3c84fbd8b1e1a027ddc6231f73163c7d88ed70d013ede24084c09f6b1dfc1e5849a9f67166c3484fb188663ebe1da84989f3f3c543be8f658306130a7a9c1f90369151610085449ea3112c3b187729dff037c0824efb8c4e12043324ed586b613ca753c47b0cc9026604c8ea69da70d241c24ec18a3e1992753c6c90d993a8e23c86649d1f0ed47384e83807e3ec273fc03f1f5d023e013808e894319d42504e698ce23b4a733c66f1d4d1a1e3378686810301040404d199a963d423eec66f1ea515462a88ea28fa319bc73f479f8cf21e7a3e5c0471d811f2633e8e668f8319d474747bf89ca3e7a2d3c6710b4d1ee633c8ed48f6f19e477d47b58cfa3d923d7c6751d051eae02287ca841300ac10447a98cf23bfa3d0c6711cd11e4e0a88d188f17031412b42f58cea0bd2279c4e309e503be01480ee8a13139428441a5805606920d1c02b03450d76016835c8117009c045408d804e023207fc03b01fd027601c809c838300f40e041c3807a070a0dfc03d037d071601e81c486eb00fc1ba4377807e0dda1b9c03f06e50de601f83788d4319c4350450b89ca142a3b0c7d10ec11e1e3e8878a8dbf1f7436f47698fba1e4a3adc7dd0ed11c7e3ee871e8df71f7437d474b8f421d6a3a1c7a10e951b2e3dc86ca8ddf1ee4377471d8e861c723b6c7870ed91d9e3c387668eab1e1c3aa46ff8f0e1bfa2b2c7ab0ac91e6e3d587a88f1b1f043df47198f821c623b1c7c10ec51d163e0878c8e6b1cd43a2475d8e6a1d723a7c7350e9d1dee3bd879a8e671dec39947138ef61c4a384c77b0e111c163bd87048d931f2436447078f921c1a2ffc7b70bfd1b863da85fe8dbf1ebc2ff404f8dc2013a36cc6df009d1b5e36c804e8d9b1b5c02740098d9a0022365c6cb00111cc639887430fce1a72779c59f09ca3bca3b8c14105e617f433882f50ac617e42ad869d0fbe1f443b8849e85e319d417842f98cea0be2179c67505e50bde33a82f68d0319bc3404e798cde39e224ec673093912663398498893719cc24d449f8ce6127a27ac4e309e913de27184f69ef319e47bc4f7789d23dda7cbc5951f2d3e3e2ca8f8e9da300c47684f0f80863c3a777c6771ddd3b2e33e8eca9d8707c476141d1808a07420e9c04503a5075602281d483b301140ec4385808e0e12359c6790d65075e02281d6835f00cc0d74e77808a39da186c67d0619129633d84a48d2b19dc34a419d89da06721a9c4eb06a514662748518820f010c083410b8086042a084c0430211028e02080a2812b00bc04a40f5806203d2082c043020913fe27384fe8a2f13a428b451589d21452289c4e90a2514462748510835b00cc0d641b5806606d20d8c033036106ce01981b286cb00d41b24363806a0d8a1b4c03506d10d9e01a836686d700d41b543058cfa0c12183c67d060d0c2633e8308861719f4185450189ce1402281c4e70a051a6633b86988d2f19dc34b46938cee1a4a348c6770d211a9633786a49ae700cc6b94f358cf63cd277cc0451df11b2636480089f6302e47d7c38b08210206051807f010216027d6c04f01de) (ReplayFast.packedGroup 6 0xb4c83987e0a2ef080c09882eaa2eb12047a050618b260c7483051738f7619a273ec3370cd117b632584331cf917ae2f685670bd545c62ca84230bc5128e30e84a31cca0c320d2c1e9034945be8ac85c4a2db049c084516b89460f228b4c5290cc93af62748ebca2cf0d5427950b78cfa42da8b2c6b50d25458e0fc824ea2c344c4332515f8d3a45762ad82f0a2b71c643c687b30522111433451598f1a1e9a3c7c2d50f1d455e139830485df157c17787b0a2ab0f4420085e2a2a714dc8a8c5ab0bc5453e16a825d0f621ef4333506398ea096c831514d9eda1dd28a5c1fd036945261d4836aa28f096c36f51458d763eca8a1c35507a145060a090d29edf3dbc19e513f8cf2196489ec26b0c3d44ee0ca81d0a2471684320852922461a7289cc4171e513f963f187e11eda1e3427a8667033e3f9289bc1390e5544a689487e28f0f1e1c3d24c17982e1f8289ac52909ea44c433351338a5213ca898c7870f7944be099912d81960622895c27101e20a82894c79b0b8d449e07b8ec89dd73bac34e5125829610dc74950938cfa424a891ceeb0b8944863168680a23f038c070861ea23b16dc11a43e987d215b41f0511b84f208441855119816e1d6420551178ade15fc1f25115875e151c2818549222716442a347138c76140a37cc74f0df1148e36c87130491069601e802b031a148c0e087070e021b3429581a4a223060c6e1510d80d6019c24650d180ce4342884c1330311441e2b3857307c943ee240847713ad43e60348188a1eb14745b050f19d3a3d7e39b833e8a4700ac291851d1ebd438e064825500ce062264ac58719293dae2c3862f062e1a0a793c65d0b6e073c2894eed8c721a62164c3d707b61602160c2c90c220b02763c3bb07c930a605d8c2881cb039430f4ebf89f60d9a75ac7070e011a7e7358e9d0d3d3a0e30d860d058d327e2fa85fb192f1a7474482f0992b3bb43404c93878e438a63ac25b059e0a3a027c0351e4d001e36e804f0dee1d3c07f800706e531be1cb84bf016e1042624c4fb06d530f633e90ed0cee263c33e8677185b0c444db4c2980ea025260bc78d0ccd2fce3b687c497cb191423d84588ddf0c4c4ec440f8c8e191455c42bb8dbe1eea15ac2611ccd033e2fc82f08143033c2ca84190b5e02842f38f6b083216bc1dd83ff083216bc2ca80a10bce07fc35680cf07760ad415d82e900c23ad487c42bb85760adc7bb42b583fe1ab41dd90fb0d8219dc2c0821f0dde0ad420746ef80ca093a207c3bb0f960f7c1be836681430eec2ca84190b5e080c05083ff0746443420c83bb0b5e02841ff83a306fe14dc2074295825a0a54175440f883216541dd90f488131024026840e81431ab406783bb0b2a16bc1fd80a10dde1464305865d0b0208bc19946ef856e08c419940a187f6010410191090bba1ab406784190b2a0eec87583cd0b5e16fc05040cf8776165420c84e909ce033c20c85950b5e179c377860509d243ec35686c10c362f94023860d0c2643c41a74be587763afa5efc12d05491bbe0ff83bb0c2f43bc1ff4615992a30ec2838ca6819f080c2a383a907bd028688386770cfa15f430586150c2e1b04197833108e612f476382b7013e02841f283df075201b47628547021a0b7c27d835f033a008c06780e902b21bbc64b8c9f187a30a462481df00563a0a377c67d0cee1bbc6378c9317e643b422b89d88ddf0e5c20487590dde305c5ef80ef18ea0a346164bdf97be0ce45f24f6b817e089c7b58080a21f0ae408445358db21dec29a510d856a151a885c06300c20baa883d1070b01442615c812705d1441e03f822f0776028c05d83e4a1e70c4c4da42ff8c4e18d454e42b589ce0eec35690fb0d8219dc31b8581056a43cc75d82ff065d0ad633b82b51d7643ca882c2070431440e03a80a2a20301a41744ed3873a3b4a87fc6491e0a3f6c87ec78d0fc143ee25687caa1f3160410f824ea1ef06340d150f186fa19dc1dd83df21e23aea87ac36707bd43ce76983dea1e3139c1b350ef844e02fc12750ed86260c5c4be50eb806a00bc1f14e958cfa09cc74a50cf84e6433a874c42f0899439e0928108a1cb16d40e68518a1c716d42c04cef82ea33ba870c56f0615194612d8650a18309cc162448f88ee430424750df841a425a86ec329041a3bf4308830ca1b7188c34250d98b721aca840c42f2101435e1398327060d435623b84c2a137163484d50d384ba0c4417950d180c20952867c325041a0c32866c3b507a5432e32086a0a19303f432990bca0bf0ca482f50c78c961a82862c1cf05953d867b0808ca187037c08350c189861d6c3be50bf8bee156424c50bd859e42ee12d82b0a1731f943eb86a30d4215342f786808d67196419386b2a16f09cc30f50ab8ef21ddc3ed87e5215539a62d48e68a16b16d432d83830a2142ce1d7854aa163096c3d950af8ac60be2856c141213942ae35186a10ab617e417c50a9886240da18ac3150f5d429e2d486a2a14b18b434250618c721a4a3cfd0610f3e1a4a3dbc6590b761eda851c6430f6542862aa8682a13f18ec30f42f782820bda84ec4310935426e1ad84f6a1330c6c136903b2129425e18d8ecaa12b0c6c83c509384da3e94765509185a619a2847c681211b3b84350508b9f4a0c2a844c65b0c3d421e31d84fca10b157424c508380ea008a840c0fd20ff))) (q (q (ReplayFast.packedGroup 6 0x498633984310f61497e16a8a52a4bb0ba4151525b817e095a742c1a91d093ff6281918103593d167a284331ffa1f7a92cc2030746152a392c2af042e1c3c3925257824e041a92ac1cf0cba3c9c16192538a360b343335251848644a2927c261028210cc7509064a49b19347358e9d0d3a156c76d524b8b1618ac27a52498a52488a80ac6410c461ce439b86cf1cd6405434145618b461582923c1cd0339488e3239222a48b00cc02e803100b60ba414e524397be0a7a920d1290c820cd491fc529182f305c8c5523d8b261ea43008692a477448c91cc2030a9544a62d08585231614a489452378d6615d4914523586261a0c3e68e9d0c9a3b6c2ad8428a43f1f342ad921ea467050435186a10ab615642fb84a0a4631a0c77087a0a44f3b8485352258c6614a4845500984e60c2a3a0c5a904861d043514429a0121a72213c4270851422e16886470ccd324e2748c928af719f484540858af602128fbc587244d0e362c3922480030e34000438f83c60e3a839c64120e531be08f8c6e9f4b19f47d2434f808e0d3a3cec6750f39411631690448ac3161c8fb42ef8ac20bba88ac2032229327e2ab8c9ea103194c8404f518c623d42785c5a11e15427e273909e9fb7190c7ed522f874e124290ac0c52429001e0fe80069ddb0c8477651f5863a47d28e9c12323a543de0ee90f6a267161489951538b22454a872c65d21c947260fc81aea21f049c88741e18c9207823dfc6490f7d1eae0f987aa8f5316b43d447b98cb21ee205dc0bb239144ee0f8913a9a070e74681522d874e468a761c0331d850216072808502993dbe18882431edd48ae18b82431f0a3daa914c32722ad489e81a8f0aa44b4024785522385a6199a3c7c6290f1d488635a8ea89edf3dbc8e3521f9d3a0bc21b0c53d06c148768ec8510a43715342aa8c96a433197428c5217875e1252796ce63039e3cb27abc1ff1ead48560fc8256a42708042a552118f621c8415751e3872e02e436646f78756124228bc325049d03fe2cd8698800f0ea48f140038cb6145a000c03f08ae001c00180010dee03fa907c03b022a1b6a843c1ad210e06ba906c06b00ca093c2d88256a41716bc12a52098b7a0ffa624c3a91891481e0ff90d105d1481605f8fe0810702140418580a40700840d752018b5e0eec2ca8580a3ff163c1da83d09ef3195c7bc503f8cfa40fa8fec14702863bc28fdc22b23f302fc04051f78486171a0a4c597029147d6765863923e715bc34c43e187c20f942cc8d02a3e31f547b684f69d1b09cc7e744c79dce3a3426351ef8f423a2c37f87e4809f165410085df009e0f7a8f6c46f020d041609382b9020947ae2c884fe81cb039c07251e980ce018c0c451e7805a0e4436e51e5874201b2269c4d303110de6366874706f11b8612d86e08033006404a46f981fe1be41bb51e389f6151a8f0c13505d10dce1a38372a3bf0ea41b351dd826a476e1d78490a31346243a4509f84d6427a8ecc349073a0d8a046c0b3079e02328ebc20300d9475609980bd0311447e88f8106a3a7036408351d1801a004c03651cf8016004403651cd80c2019424a51cb86960d928c2c2030a8d3d86769807b8b6a144a03cc07900f6160275fc3a91d7d3b3e0f89184857f0afc76743f5872202b41e7806f1ec210321f6c3ed07ea160226bc3ab09ae10aa8e4c5bd2205471e18887aea38b188c34151c38c9a0b3c7ac869c9efb16447be422b844208ac2c04f5d831a00f47ae438f807a0e3c28386d923831c240e14743840607ec27f40038e861b740018372a37b46f463451bf88ae2fe28dec33718a93f9e03e8ef09843010c0228e8297c710c47f34be197c63084628828d17c145660548bd29eff1bac3a38374968313a47bf835b16822cf628e8b3c9eff14a428f835b16752a2e27384e915162a3c2908a8c985f45647bf8c2ea37717742a051b98176440a8dbc0af00e2022a87ac4e709d22d9487a8b5c952f2a5c54a4be3a36e2f8c1438bdca36f0a241458c2297bf0b8c5ef82e8a2b307a40f18c1e989b06347ae4bc7a1fa3c1214cc0af016e2f1a0d8c29903612f3601e8039179931068ac85c6986330c462681df188130c60f681e3186146861d091a097cf2f9c22b8bd8a24701a403582ea962b16148914b1389ba1a4254bc51d152d2c3e5898b0f0a3a2c528dac2d3149946ce27384e90406151c03482ea8363139c27681b0a363317c3318ca4a35f46bc5ca8529173146be28f8521172d30362788c0ca35b183430c83ef08e546ae6598cab0cc6319a8d4cc15234f328425f8ca49f8316341ad8fc0992332442248caaa34b30342248c12a347139c27583668ef71dec36c51a189d213ac2308384a33f3a1c178519d9956328c25f8c1aa3370ab45f74077806201da8cccc2f17d60a2c631519798c60cec6265195982a317c19d8c4aa3271c1c36641b183f606c28c8c63309e20a3a8c7cc1b18ce0cec627407781b601dc778518d8ef21f6c17941498c6e1a620a2c149028a008a8c5c5a10c821a72681c34906cd11c61d0849088d711ac238861e99f733ec19d8d02a3131bb4077518783ea0752768c1231da146160ca81ac97cb10cc5f2518384f208441824fff8a323ffc28851818a0607f427e51338c4a44ca8bfc0c5019a0f8a8bec0c307c945ee05e8fe08b9f17642e78580a2f310cc24f50738f42) (ReplayFast.packedGroup 6 0x12642b18218a18b06540e9507d8b3e1484321850a9ffb0c6c8244fd985620acc131803d23260702798c33b1b693a8e014802d08a1393629086430ccd387e78a8e8e9b1f1f3478a909c9aef0b54915470985aa0cf2004c7090011083e0a0928f1e9e434a105c20f0416008a2e0c35b0c62138c1da85891eda1d4c2b28ed50b820f4200dc01b1aa312c45084cc381d6113217ac20705e90d8631d836098c30a6c0b2478f82de0ac238ec20725491c5e62e9118891310dc30f41379e2a3a7475540ed85be03cc0808489026d006e258801b01da0b9635d8a0c81db12c4509401ba56e0b9407684b100361c5c4c882d504ba0c4495d833d0e3a1ce42aa919e8ef300841af8ffc8eab3cc43a182eb1fb24474093820f0416431413b80228e7b189c751471d867a1cf439c879b1d0e45742e3471793220b547b7897888d705c41a041c58c4e49ea00dc4b10b7e1afc00d859b079a090c1238245256e0b94076862715be264495d82d5062211ac31b8149038a1ef43b087170e3a1e3c4f4819f094e140c4ed83550a7310bc83e41c5907a210415486270cda199c24284870c861b340478a070e0e3c9c0e78539038a377466182eb22ee05640938d8f1aee05bc6a8471d86220f2c7438eaa8e2b189c3bc446b85aa16fc35f859b257a44e21c0c35b2265006e95b82e501da12c42df86bf0cee189c934899113964aec16a825d062212a44f484310eaa1a34347871509ce006c93989db0cbe1c743218a071cc6073c1c0927d04ea11ac163471d98c2199a38ad2bb0b7e27fc95e835b1c3e4b24726401b9322097441f88432246442c3a18ec500da0614961819f035a0a3c00d87150e3a025474e87c702ca199c09c92b8a58713fc28192c31fb14b2692c8540a58f0c443c752c5839e0b0a961d1d91cc54b0632e81cf058d496679392591cc54ade25885bf0d7e4adc95fc59b1dd94af61aa89ff1a0644cc7318f6d140e1f0c7ed52bb8a3614847938a06a57317e417952b7896216fc35f83210eab272c0a489ff09521d544f44ea38c8a3a8a959c0690ecf019c2a547558b0a10c431383b506b60f2489981390f221d543b383d308a20224956c0eb02d503b625889a509620b4c95692b3061e0b944c881a50e5a3b6c0768431085e27a425389da85cb12c417289b8a56b30a40b252b3a55a0b8c16984b105ca26e44c883111c214ab625885bf0d7e18e419092aca56315743d952af8a864a1a956c0ff0292272c89889fea5570504954c2f9251d418e39680ed1db531062c285291882489276ec1b7059a0b0a3bcc4e50c8649822fac4310b46081c33a8589251e3b742fa85fb05f10bbe2d986550a250696188915b067a091c7b7825d0c4e0692076c31122b60cf412387790c8e3dbc12e86750c4e157c17785ff20c61c843de871d01d91de67b7831104ba189c8ad9065067a1cb412381a58e321c8c3c6878f01db0a4407681a485f319d43b987790f661f6c2af82f8a2b7191c188825d05aa19d439d873922323a1c2af8edaa233189c8ad41a58c8e488c0d28f8286c70e9c1b1417f82fe060436d91189dbb0ed476e43e187d20e741f04085810a03942c0820f029944c6313835b249244c4899528b89c619d4130928aa54f024c04880a2a54b10c40a083b509414a8e0db8512a0ff191483f52a1882e3b1a00fc01f02994a7e19c8db4a163191c858529d8cb63dda94dc06700c2093a94cc0c501293b7676e928e85cb0b9435c86bb142535560ff824e85cb12c4172410581be041267eccfd02e6355294bc1b71f051da60de8768a52b33e40b98d52a527018c03082e89bd709446f5525fa4be2a6c1678adca4bf0b4c92f529186523a161068308975718ec74243dd9756147c5d943d987b20f742c04d999bea37ac19b8d98a50718c41ad9283251f10c494751358b0a44d2947c3b5093d4a367058de70672367a945c64705764922944c71f0f751e1e2c2852922661e1c2e342e585ca1afa941d14d09ed49c62b983de85cb49c4172831f04a23a34941528783fe0ba2941c9ff141a28444d2863124921f0c7b6913306aa0d6c4e592818b3644e21e4c6310b0a14a4218835b076a4a0427942e585ca04e418f814b13fe283450889e908620f2431c80ff13960d6c1da91332503453424f43c9942228344ff85290c62264416a92811d1a2b7c702923b1bd50b9618f9283063e0bfc4ff8843107e28344c88a11079227a494082731d1a0c2c4bc82050ade2b7c2d186730a52161427185c70f4e1e943a282e522660ed41aa913913954a064ff84e325022842942c3a90a954a064d292810c8e096c931528384da18e48f9d1f306154a064ff8a0d142249244d2527f8b46171a938d27102921afa742c59909fa3a1427f4e8d864a3a328a1d14309f949f67fe926506c50d2e1a58362a07740ec183527b8c8a11e433452798a36067c27f4adfa4d2283252aca55153a0b3c56f5277825e03d293ac0470702008a939c42f0c8a11e43348c6198c21eea868c1f503a53cbe8688f2ea4e30c7c35f526f88020fa27f9c5750af215fc7f9511d839e4472862c65d218931866308c5d0dbd49b62908ba8a4d73894695cd2b0892387a52ac2d505a629521a8c351088149a612189788a1f3b3c28784fe838f071c76792678a9213fa932cffd00d60ea40d684fe8ed3190c2cf85210a161da433352638f7a)) (q (ReplayFast.packedGroup 6 0x27723d6c6272516069454147258d8e1c94363859b0f5a1a6418f905513251eb624086c70b363bb431386090d1a1eb450c8a471c6a2a923d6c2e320aa12043d682d51c4a2e544ce47ad8902293c50a85290b0a1eb25cac5290ecf38a490b83af0ecd1c962cd8eed0b962be45b78a75157a0c7c62086991452182450c45cb8b363bb431386730862172c517831f0d3218043048a190e4928be3138a5916022a8c912825b09c6191c93147258e4a266c91187c30f761e6c9809303228d1c968da851b0a5214843308ac7145e2a0c5ca825b0486168c2d98513036e48442af87248b9746d4982831f0d3218043048a190b954c1652c8b0115462a942719297a28e1eea50cc3291f9d172e8da85cb0cda1f0c3dd879b26024c0c8a38ac7252e28628a3c647228d4c0e271854f1c1e28ba980ca1715064a5e2c28e0e8b97146c2948521158e2a0c5ca8647212216cc3dd85130e3e4a5a1e4c01b0b960f2297fc67504c2191c15d909087930f244df89bd25f712047f7527f84d603cc16f82a0a1e316cc2884fef9eca1dfc1e590ac8f5b383c7f787ac9c1f090c93f45cb8036172c7074fbf874e0daa707c9ef25f6278a484c31105aa43c48e345cb8036383c97d92ff0806120436386790c4e277c31b85970b96196426087810ec6242416682d513060c84135909f054210b466145cb8d8e4bec97f89df0b2e18dc240899905a6172c484830f0e763e1a707c01b13ba006c1e48e0f1f7e11e425c89ce8beb17d44b74fbf88621b1c3138fbf1d1e1dcc3b1844d01d627ac31b859712120b3416a8985064209ac15045f5828217d2707ce0f13354bf612192fca5ff120431383810a523efc7b685f70f861992979c2d51edd4aae231848aa0c7098432381412551069618881a520c54aa621892a89c1f10c431382610c8e4aaa1e4c3c91c1e269a82ac4810c4e3e7e32382d325e5383e1e489ab25f626b41e4c6c7063e383c86b8139079226fc4de84810f073e7c84e43c982720c7c1e4814909021e0c82a89e28f07120420184c10f061dfc7b683cb07024a3c4ef52fd8b4617221e4c139063e05241e44503806a00cc28143c993de27741e489ea9c1f383c4df92fd05a6265297ec9950902189c32392f38cd238d67f787c49c1f4bcc97d89e30d8e0c7c97992fd25f6172c16989988b97100c36385970c6e120448485cb1c1e4a4c3a182e900d204d471a52fda5f6278c4cc913113bd4bee2409054a5f3189c3348647133d4bce97986c725ef0c7c0a452f585a6266a979c9ef25e3266c89889ea9f7f189c1ad8fbf070138d62158e34954b19b433485290c8e2a923e3c7c70da63e1a82acf651d373a6c7474e0f9c1e383426b83ab20a946d616a91b4a28724243d3c7811ec91e2657c8b0516020e0470f87888b97100c2c487510f021e9c26483390b92172c2ac851b2285242631387630f1a19b4334851b0bee242427e50918c8e42427a8c4311ea1291e16a82d3148d3f768918fdc99fb1ab467e8d9e9883090c2d18c40a5df4b24342507f885e41fa050c0a10fa54b4e0a5820d1fa902863c681c4803712a496986b913d2006c96780a08207040c21d80e8a147139485152ed88f21cf4975d15d08954b9e3b1862d0cde138c76a835b0f66198422542b586260ad2050d2d30d7202844f452d78b620cca050c0a125a61ae44dc40a181424b9a94fc65f1f49028600d92d30d72028496b862d0d0a1f4c3c6929f13224ba616a8a10a53f284478ec1c505f712b44ed40a185f60c6c74682730cfa4b4c35c8f1d060e3f5488d8843042616542119117012615fc1ef8f8f1fe6340c1a484cd0c76008c050912a9e3b3e3c33e85950846050c0a388431de2480495091390422024c01183491fe50bee969801b0b2a1ae478e92d70c5a1a143e68f1505c629547088c5f0cfa386417d929f0b6216041d98e70a53f0b8c52a83331c313c7600d92d30d720c6c94f8e2f003618b496986b9253e1a143e68f15063631cc13684310b2a40ec33e81390606127c19983b31e394a7e7c784232132269450882d3108619f42ca862d0272050c0a38ef1253e16c41068581076612743b987770f1a1f5c91190310a362eac4ff529f8666425c70c9117252635540a8929f1bf14b9e96986b913964b4c35c89e920a6006a827d04f0d094b968ec84fca5c70b4c911833d0a3608f42f352e19dae40c2733c2610c5a399a96fc31325994b762da85108bf7157c2fd82f09ccf10bc73352db8b320f8a96cc02f006205927eac26d1fa94b5e18b8990a2bb146c1aa84fc8ac30e64205421b8a3a281a10cc31b1321085e31685870d021f5438787d30ec61f3478a87d90da6090c2d1879b0ac2172484e821b073210c47518e710ac6086410b80ad03c6102c3ac86db22ba048496ac1190899086e01e803904354b4e00d867f25a312c435f52cf862618b4966d2cd0d09399e3298e66a59b3aac3e652cb8cca110c89952c986264af2755ce9d1e2a0c4c7555105808a011c28c446b8486168c17a846b22094b0e2598996a57b1f6436987cd1d3a1f4c391878f85a6191c13090650f1e0cfa95dc62d0626161c95cc683256f04dc3e642b58c8e0ad2952c317233e1f4c342527d85a60712528c2d505a6294293dc139093549ce16a81c4a4d307144ea519f8c8e096c88c515d8486168c8ae8342a327090c6fc515d82e2) (ReplayFast.packedGroup 6 0x189c370858709721a043e9878d21b210fa370d0d9160919ae18a869b06be021433584b9091626b455082510ece38a4701466b86be27ba250cb7114524bcc53a43158cd61a6c1af80851c721a6c1af808509720eec2dc83150cd619d433c86270f6e1b842cd86970d220c3c4ee8605139e10c40a085810c8a285c102872d094215743d9825d0f591b863138b7308621ea218ac66b0d360d7c042831321b61f3464187b7062919ae95f869b06be021431384b9091619ac21784790dc22e7465492ff15961edc51a824304a2380a370c4790d36021437087b719051b861288e030ece4b3c5b8466b96aa2d2c95d8b5686bf12dc1af440f8a363dda1afc40f097237ec1af85951e5a19ac37088750d2d1b8621886730916189c5438b0916ae0b543dc84790c8a0b8c5658c570dc241a2335cdfb06be16542d686271dda2c245ab87b908f2191456582d320d21d6c3dd8e0f0cd5103e25c835f0b2a16b44ee8f2f081e37aa3d4c1410cea2a1c5ab8a3504ba0c448698645040e1cb495884a0881f37ec1af85950cf21edc20786910c0218143d48f97043e4802207d1b505c619d42458627150e2d5c2078acb062211e462b924e9e5f37ec2ca8eed13e53cb65b98af91e4b0c7c34b4e39a36a385e1718e2a942f0bd48698a169bf712dc337835f0c4e12e42458dfb1c2e38e417191b518ca389c23c8a6f254a2ad271cc35f097237ec70b85950b5a10647cb85e3040226b4550848b1336273c94d82d308f20ba47134e2988f2273a70bc5950b5a189c3598af915e21f7423c86450f7a1994707c4191e4937ee1af85950b5a320c3db8deb883236d67cb85e304023104049824e9af70b542178645038a35ec3de4d7d885e191421e4d7b9d0e19d4188825d0bf717ec3d8435f8d6a0d7c4f94b978a6e179a1afc4b706bd2c364e7881ba4e626121afc35f0c4e206c684868490370d7c684835f172e2c342d686270fb21b4c3e9878d0b2a206c4cd4b0d8c4e342434287d309721e343b58659087e09cc1938b0d139d342618b8984862b3a747558a75062a28a215ac4310569320e18986270d0a1f349648eab15792e5e18986270d0a1f3475589dc961b071416682d5058a29d453780f708f21914790443f95e249cc52c435f896e0d7a21ec78d0ed611e45cb420b887a10fc105858086bf0d7c5864b97972e0712620c59508323b1a1afcc4106be2772620caa1172b2e544ee4b97859a449c22d4b958c4e2e521afcb0d0c4e0d7c5cad2df1359206e20c92e286bf207440d835e961b1ad44f94abf9e9e42721afc5ad0cf22afc31d84e70636165420c83bb24020f7c1f2821104260d7c0498023028603c48958eaf02cd2afe2ca841907760f7c1f28d030126024405183fe951b2a344ee4aa184da0c6c50c4a8d8d6a27cc82989be94a334246af81731b69293e20c83bb07c51d5607b8754948f0e941b54a15a16a2e6a3bcc0eb0272059a3b3c24312dd1d561668ec88d1b49d47ff44ff9f8642721e4d2f1137d021600d86c70792166c7768085038e18dc0a4831f13de1d5427f41c7838e27bc240868d13c63fbc4d9472593f2147c50044ff890213fa346c481063e435c09c878313c513fe53d8fef14b5071e2cd8eed034a071c240859b1dda294497c87bd0c4e267c4f189f90c8e096c2719260838f120452882e3151a1d9c712851b0a3e122c85a8a92834b29443138b71150a2e5c56486730862138c323825b148e451c23c87bb16aa488c7ed86570a362e642d98513036e4842042c6c70b363bb434686370ef20524187831f034a021450a84810cb219e439282d51ede293c1958fef103213fc0e34a4f89023fbc4b64a1592fa1d5616a848122850216363859b1dda1a3431b8149061e0c7c0d28779130a0b5450a8f6f0cb2139c33c89dd12de20742dd832b09fe02120e3ce1709ce122c955846508c209d41608e6324ca071a27fc5030e86448c3aa82eb09fe049c76781ad04ea0b2a50ac6c70d1a21d40a44085810a05046bd41a585c6069450a8a4f25f60b544cc915b1f0d293e16a84810c4e293c55087c72121293e16a84810c4e19cc2188c5d1326291e94b9090942b25f4392d2fb130506968da898513ba10c44d681a513351a3636387250d1a285452392fb13bd291e36387250d1a2854240859b1dda14a497d8a4f0b363bb44c14a158902166c7768a47130e0b542cd8eed0ece146c2908a151e4e2c34552c31f1d19285612889af142a25c2523c4810b363bb42948a47149f0b543b34a478b363bb45238a4f063e25f2527c59b1dda3a344be4a478b363bb4128897d12c6285619391928d1b27744f586c70e4a1e1c17686590b363bb433c85290f5a0c4416a8f6f142a1a344b785bb0656050464180851af91d9e3b391231fba48e472e4a159c2248ec71c47ad8b363bb44c247878b363bb43c389eb05aa19642cd86270a521eb43e1873d1c9a285419588750d323a343048af11e5a2c0a50ac2d50b363bb44b78529048637ac89192391e5e38123d6c5850f36383c4b787ad10eb0c7c4d647ad9d1a26b23c3ca5910ea2a0c439831f1d1a48a486b83270a521a6450b857f0422084c0a186070486168c12880230f0e0d546fd835306fe1502392c6c70b363bb417187250f5a120497d8a15157e292c29482d50ecd28564ef82d30a521d9e3b38e248f5b46d44cd87ad0862)))) (q (q (q (ReplayFast.packedGroup 6 0x10fe43a89ac881f38ec1bdc6c7042f2a340e3c927038e1da438b41c7924e071c38b837b087e1eb40e38217124e266c12d89f5061e166c34c81490c02277438a89eb081e27b23d6c8ed13091c5e0e389f50e2e28dc4d64717838e23b449389f50f5a2962207c4e3081d10fe493843f063e10fc493821711da46d417181c71c261b147058677066631441069200887f249c10b88ed236a0b8c0e38627159219045188aa3146e096c57c843f0e2a2c0c32d871718ca2e742078b048e2f096c32086710d8a103c38b85570fc21a72551ca5914ea0984218855e946323b410b8a4d146e2a8a493c8ed17362bc4493821711da0b8c8da81c70d822a1c7098e1b05fa3a4c21b89ce924f085c47682e3236a071c3608a870c4e249c55a8a30950f114c23c848b1c4d28c60e3821711da189c5448b0b159a2e9418892ee924f071c36088ed042e189c4938aa31616296458483171461249e4768b57146e249c54382b514e92d5e10b81c7159a2e9415a8b7491db23b418d821711da2d5c0e38b5984da052c81d4b57a57e2bc64ee8ac90c8240444f94abd8f660f2c84249298b5e10642f3440f88620b4c32086710c4e498490887bd036e103c911455f8ce2157a493c21712522af2476c217038e4afc36088ed08a611e4245902691db4afc47682170c4e249c55acab509662bc255ac64109662ad45ab8acb84c20c4c537d21b246928c616990150d0a0cf43e6823d1cd63e5c7858b049253190410b90111595249e0e392bf0d8223b432082170c4e0cbc5188c8713ba249c13092610fbe1a82493cc83159523b60e388ed16151b8621786e091db071c10b8acd0c4e4afc5d2881b86264bba15ac627056910fe320901f087d1b8637085fb8cea3a1c2fd472b8b521a72105cf350416129221ec7cd1cd6462a10bc21711da206c476843d042e071c395876909751cae0e3872a91db4afc21ec1c7042e10f447689271037273c32086a10fc21e3440d49278d82122c5ac8ba5151211e416a83171c82389c71b910b1d5e0ae417e8dc31ace05bc6c048ed887a071c10b89270c8223b41dd8479085e0c6c746864104e61a843f084bb0ed61e340a587c908b2116c0e2873d1d26446c2ba836d01ee0b3428d86070c1e1444163829f03e2074a476c8ed11de2d5c7fe90111695249e0e38929124e3ff425d443d838e1b0410b848b087a1cac537847906462e6c71b4a6f94de28dc578472b8c4e2d645858d7b151110f60e386c1042e122c21e83311c52390221ec21715922e6421e81390e5510f60e386410d421f843c6876b04d61b0410b848b1d2610b4307872b087a273c23c845b038a03dc16682c7046205d4687443d8c8210f44e74b99838e12ea10bc4b3042d1cae4f989ad06261caa1bdc6c50f0d085e56482170c820dec5cc831f0292261416a86270d421f843c686670a3627ac7ed90b513d92e763208627247e3fdc58047ad946e1eb25ccc37b15922d564d68a3713092b260e389f4946f19043388a368bff1cb4564455f8abe17fc3d987db15931f848af47159e0a1c543ef4a3785aa09741888a152232157e2af8c9e942b1f84865437ba57e085e0e3837b042e2b245188b550c4e28dc5438ba505aa190460b851b0a42285251bc6270b0e28dc81a918a946f2a246bb8a3696ab1b041928e4295932d545648b73174a19042d08730842f0dec0e38b9914620dec5b8821713e52e660e38ac916e62e9432085a110ea1cc25b8c31b1d19085e0e383cd042e190480889dc842f2dd410b8a3695930c4c86d87cd1cd63aac8c58b7486f7071c1bd8ac896ab0c4c1888a8686f70eec5aa8273038e28a42ca837b0d82197c5b884190b5e3e5c2ca85e30402093c032805122fe468c5cc4b9b9a1227ca5ccc67d0b2a16042f185e91f4a0804127863d09f245fa5b8c2730cfa0c948678a851a9647f25aac1c70b2a1b045aa84190b5e36d25aac1c714620dec3608f97064621d463c8c7b2402087c718437b838e0dec564cb9f16e242a45ce4a858b623c621bdc3bb06f51ea61d491a286f7071c3d48a310d820c6c746867d0b2a0dec20c85af09d6139c2f191df07bd28c657c8b0921522c2a3d4c1c70c4e1ea45cf8b9d0c820c4c34287cd1cd63c1434e8b990b520e0c7318a30945f07cc12747a987760bb40e387a906621b046448c8b06f7165432f84190b5e3e5c2f191f904020ffc234837b0706427c2a34a298b2a00d40178a4e90eb0c4c4f947a9838e1b042d8859508323e5c87585e3049609343d482df009e3ae402092088f5316c42ca826b0cbe10647cb85e307be3e741d491a3196216023b4c31f02963a42370c7bd038919ae18f90488b97052c84a435f9a1e05cc6b341c7896e071a18ac2511c0d071e34d835f010a0c5433586e110ea1ea42188673236a0b8c31381c718ca28a451785cb150e28d456587690c8e096c8a3921117361eec0db85b32446195483b45cb9fee172a517c3291c3528a65848ff7145d21d68da82e30d360214313866f18ca21d42c38a2908621a043e9878d038a12e453790b1156928a633791b5157a29d4323825b1ed60c5c88c87d290eb19bc8da8a8515920c5c8cf87d321b51e1e2cd8f248dc31a6c1af8085062a19ac37087b7038e1e1c5848a35064e090c79c478786be3fdc3c347a996e6166c79641c78d360d7c0428b9d1fee071a370c69b010a) (ReplayFast.packedGroup 6 0x52431387df0c8e098417682a90d2a1aec3c78c8109c6492493089e29903189c34d89df24c20cbc640478f94de1f843c68e390142343c34a86bb02920b4c0e286270fbe3a1c3f386d30e46129c3c789d124822752750c98b2492261a744c69b14990a3e188828e94df3a241898a6e9d2f146c94e434986920d92708ce8707963842744ce891d23191c3138b049d133a243f0872304c2191c1698d819b020ac2744c4b313cd38e62408627212138de0c18e1b1b6e4a4c7574e338b5e0ffa718c58913912e5e2d58b969c5f179c1ef851b22cd38a63de90190f751e162d787849c2342bc24f4e0f8c721a52705c629211537ee0db8c9f13a937ae31291689b6b165421183af074e49c48b84d8181fa27625aac5ab16a935f607e8b509af711ec2604d778ee23a249194d6785a60ac2698c57f046d29be323862314dd343e187924d04c2191c16985ff0e460ac439b833f02de41943ed87e72195342624080a094df09845374cb18ada15cc2f24c9f8cb616dc2894c978b8e17148f186649917036c93b4c898b5614521e0c09107820f9222ec36d08b9320e1c085290e7a2c8a38dc6270e3531ee16890ba98cb486c2144ba58862153a21bc4e9086d2e7621787b2961b191c23c906894c716ac531454f961a153c2ab8f430d012e66840876b081d0e362d0838c972b16cc32a92a296eb16ac4c24b738b0e1a025b7c4e320e240c21bec37d06a5143e300850e96ab164429b8b5496b31254239468d8cb61a3221bc43721112d5e544918a96ab4b9428a42178b2618dc10b4b4ba0661ef2531c59114c52cc62d091f6965f14a48b09132964b189c7e64b0584c219d42188141160a127c2b1855d1d421f02586c66f0f621ecc3ef8b098fa6405a582c26102820be2581c639063a424a55ec6730d3a1f8455e87de960313a42a08cb295f3197496e471b885e4bb2149c71b05252bc62d58ae58cba2612563c479085e189c3b1878d158e113a566c6b50f712b262d48207192d2b1e8ae873c84ff14a42c286410c4e1f8c3f08a891eda1e3427a827f0ccd2ad62d48a1e954709fc27a4a8d8f661dcc24c4a898a52138c32086710c4e1f8c3f08f6d0f1a4b2c3d94a838e5a4ac424f46938c720c843494a75a3f20ffa531c5370bc913f62c884fc94b339ac74e915e8f7f147c3df4a3187961b3c826849c930b191423c842f0ed61e3422c900d0e7906b60d6926524cd25be1978e1a881f1f843d041a581823f82050ca3101420694190831f16a906960d2840f09161b047148e5e8e03125493543c980b2016c0c492d8834b12cc0d240a1834a0f24050870114b21824526470181420f240d2814b1d2e1ab40e3c6950c0e18244f640a192de0f240d281c7173609b4969814b060e028419941c792de0f240d280a10d822d6417191b51c2502864b781c70c4e1c044df89f31336273c7de82d3014125be4b783c904e606944c28a5993da181c52649ed82960c2c252c57f094925be1e48e8d038e189c4df89f312de3ef43e68e6b13da27d451ac6410e5527b631381c7137e27cc7de87d30f1a0f240d283270cb212d44e78d7d161926160a590d6879326b45188a3707921a6c4938984887f00cc01882a4879326b4518843f0d361b04718832f146210fc0e38627137e27cc1e4858f1f7a3c1c3e689ed1cd6398c78d8383139d28c620789f4924f18e45264701896a0692207c4b7034b06944ee8641204a249a1bdd2951b2906964fa81a506f60c7c0d289271462189c207905113e5103e3138b7314ea3ef416a87d30f1a071425c8b4a842f16ac38041a593ea085c51a892706f6103c91b8ea9236a0b8c0e392f1034a16b42c98a171c460d6c4f54a4d8d2a3c8c34c4a35842e28d43608ba515120c5c71d4a3586f628d417191b51736384251ac327173638ba10bc9f506f609b450c8a3525ea085c52680851c564a4c9038eaf1c0e0ce46e34a4da5ea0dec1368a19038e2a3471592931d5e371c19c8d551c0d085e10b8e3a946b0dec91b8217842e0212518c31b06f70dec4d64a1f8d3a27be7e587de90eb462c79b83808f1314dc85a437b86f62774394c43109411c0629b921d09f917d613482670d921c040d144a1828242ac24d43c993e625bc2c7872886f727d44d683c906f6103c3c48e390bea0c3c0e387b7094227bc5318b2f25e6287a3c4c3c906420dea2fac6750c4e0c842fa82e3236a27742188ff7124e1c747478c5d146117d60e38321061e1edc4ee89ef137d0f261bd840f038e189c75483c90bea2be45728b010f121c762c6835b076a16b42c98e8f0eea3db43a988751da917d631c85f50e3928c63b98ac721622a0a50bd14906d60e942f1471da36a0b8c2078ea9038e189c38e8e130622298c8318a4c8beb103c476840f0be927be0a0928f1e9e285a493c1c7137d23b62c9869690eb146c8aa47ad8eee3a3a38ec1c7164a29d45b782d506220d6c7098e3322460daa1e4c37b081e3aa40e386930b260f243c48ae48793103c34985930bea071c75483c913dd17d60e386270f6e26fc4ee85f513dd103e35a808486f7189c207830f06f62dd458592cd17490dee4d6837b190627ca1bdc30f038e189c1bd8b0915f2413c572437b86f61edc18781c7172a1c723b3c76713dd103e2078b0b0d822e941898e3a8e3b2cc45b9871d1469103e21f840e8e2f34c472f84491c9d)) (q (ReplayFast.packedGroup 6 0x42bc51984a9160d28ce84490f11c0612a47fd92d30f9a28cc73590a69c07380c46f88e11ff943c67d48a10a15f3ea429290890b16188418990af21e24ae45c850f1a1120c4c29290eb9f261f3485dce6b1d3a033e35186a10ab6033a857c4a913e1428628c85469f533ea425b89e4a13f4b848564fa9897212c48448fa913e1426e21184de960b194c582506388320eec5dec59507bd2e862a385ea97130d542b2c42f0ac91146218835b08a1159623b844a8a670ed4218858d06b619c4271900f1d1e3d443ba87731eda1d4c2b287631c6e0f4c1e885a508a207a41cc80b3023614ca5b2c6050c06480251ed0890a4a28f42c29121174228f456bc5a120c528f65d08639177a14942c591210f9a39ac51e8b890966431c5b24a3d9742422484d8d5120222d9432686490fba2b5c50087df1e22429c51e509ba1122e84845c5a11eb9422631c8a0ea0c71f3480fce6b0d453546325901097432e846a889f0974314945d0858b1422060c25c84b71f522d3c89087cf21a93ea60c18fd713ad380e3039046974318e45088e7d20c62e3c80f8fa9096212e45d08b690916060c23b8dc321c6380a831c4b71421407e31c86210c023bf43db8b1b15ba2c1432984b916d140366c791209fff38dc7b486828e3f147438f4f3f8c9a4042292c63b0a4a27ea73ec01b0d8d0bd618982f51e7e4712292d01f0a4a418c0508fff22421534852864109021884806869d0fc21e3473e4fff8f9a39ac8658524839314642888fff0392152a831c4a90a4a190480f863b20c50a5e1928e8d052e41c2820c3a303fa152a292d041014212c42924fd18c4218047e889850aa61f4c340508586261a1283bc587224140f60c183132079410629290410c7641d625b89de9daf4a3c76b8ffaa0e3182430092c4a0d30cd42e350658d5a172a820c4812082407a64bc5951509149631d89fe890b190c64b85230a4a12143325063a022277a82ac595138141467148e38a09f19042409014a09b1204820c1831e8140d6232848aa06702e429147558c4218043b5878d08b61d543344c97a0fa14840df8707192d40ae05e80a2a04f42541e5927aa03f18e431d89fca033190460b50178b7e1afa3bdc69b003514ce3bd8532a02b060c820500f9d1e4534748500d8c5a1204320902a9fcb0e841c24e6d9cda432a7f1c0c904ad3f361d691d69f970b5431486669f8711ec7394f9d8c963b9a7b7c25b0c6a1ec27aec6a31e9f1f743ef4f4b8b421a8a7a1c6cf0d1508760f98199043a07425a5c6270b0e2d2c39e4c4d83ba313279cc0bf241647e21c7c18d071d34766dc8dc30892347263ac6290e321e3463a92791c153cce2ca85e70bca108c3604f2f8862112a796c01b01413c9600d86c09e473c8c82a80a09e470aa417182d3003638aa78fc41907bd3c663398fb108663f8a76dc4190b5e3c7a76ac20d1e653b3e9258f6920613a861898ea09d730ed42b24ea99dca3b3c2894ea19d0e1b3c8508eda9603139c58049ed863e27b2542c67d15092e5e2c88b96886f19ec21b4e918c62426a527c595149d38de3188ed49c2f09d4923481b8d6a48f23e4c31f02960c2c304881b0f9136063128fe4850318a41404d0f80563d72654c51b0a3e14445da4c818caa43c2027c5950bc6013c2f44a878caa403c8784a838642383a38dc7630f1a1c6a370c6e1206129ce2cb85028dc3147c370496f8d92325a40dc56d0d310be62cf852105f11c7e2cf85c48dc33f7c77d45fb8b2e18dc24086270ec61e3417942f9a2de3bea179d2eb1df50ad617c82610c8e0ad417980a11c72343c18982d30f761c7c6c042f985f212d417980a11a1e0c4c70b85fa85e7206c17982610c8e0b4c37082f9095e0ad495e90db09562d4240dc2f91d2212ac18985fb93ce0ad617c82b51a1e028425582b51a1e028417982610c8e0b4c37082f9095e273215ac2b505f21ad42c9830f0d2d0be616982ed05520be405085fb0d820cbc71b45fb8bf60ad42c982610c8e0be40508e390f76343c188830f0c4e1e3c33a81491dda2a4427186df085e12cc53945fb85f2028470b881a85f3189c17c92ef150625bc3c7801b0bf525be3c7801b056a0b4c17682a90b261a4431c82e312dd2a0e17c82f310371e3c4f442f98f1e0c4c509801b05f117ee313878f05da0aa4253832f16da321c217847925fd0be618783110d2a18e44c842f388620b4c313864704c219d42fd87210e720ac419f816f05f22a0c17942b58c4e191c1308675150e0ad405086c7090238e470b8d0f0f7a0c4c40d84b9091632a43d8842f172712dc5a8481b856a0284687831319010ad625482b5150e189c40d878f09622e4a15ac4b1056a32063c78a13150f0b4c3c782a91902028470b8d0f061e2a1a687c2d30f8f1f1c71c4a879d421a546878639096612dc1718a8713b53a8636284b70109385e71c87bd1d0e0f2c83a4c8189523202370c6270dc13206640878f00360aa41698d0f0642385a687c6950c720b8c709831113053206218878f00360b4c313864704c20aa4640830f0bf61c8439c87bd05620cfc0e2909102fa11d40b784df255212c425684171645320634a86391c2d29be2c986bb0d2d1e3e7a587e10e46098432382d3055e06dc537878d1a1e189c51b92230a3605243c786010c72261c750851f1eee26223c7ca6f1a1e1f843c68e390142) (ReplayFast.packedGroup 6 0x32a42898b191a063b0c5908f2715b64a4c1698f729643094456f8b20963314942f687650a5201cc57790310fa61e3431c8e7d1482146c31d86011952144c6818b191d862c8419d81c5165742d45b34b219c0213c46e94b1983e6095a577ca410a3601cc2d5801b22e1290629285ed0a3e01cc2948bb50a36006c76d4a258bda149428f8073140e181c749813900e617b429285290c02146c51285110b5616dc52087650b16181c82382f5163128962f685250a5201cc5128a0c956719147fc4a258c76340c2ca83bf1e3d1d9631c8a250d8217b40398639144a34242928529177e147c5dd85ab0a36180485a8edb16da1d945a44a258c0218e429285ed00e614a45df851b0a3e2eec2d5801b22e22d2485a8b6d08f21d963228764942b02fc1128a2e88bb01cc2f685250c72180450a8a2516922c8422e8a2500e62c8459185ed142a2bbc15a8ab30a4a18e45a4858b1e4e146c189873d1fbe471222ecaef056a2acc2c58313066211748e24b2180e6289459084b316592c865128073142a2bbc31c8b49213e149222ecb23085e191423c87d50fa63db43b5878d19061cf40e28b430a360b342d5851108ba3b22512c5ed144a2bb625880a0944b2894558c5ed09021494544d0032061289650a85ed0c722bb425880a11a123fbc25b8b2a942b01cc31c8a15169212c431c85ed142a01cc5a48a891a12028459586211562060c51284fe95630c9c7cf8ab0951301cc31c8a15169216cc2f68621151234245ba84b50d662c8455890810eb61eec8484b758c722854039906516912a262558b48942b01cc4e585250bda2a2481887d70da22852544c9bb0bda16cc2928601145740c44c287d28f9f1f3c8184a258272425250ac4af12df0284460cd091ec912162428f04917b3fec4de48a388f2227e1ad8ffb200a41123dfcf691ff5117607b845c8f2b1e6c83447558a62079c92547319e2a404a242cf371649064e320908c80e72e2c0c98a2b0fbe0f2c31c904f0bda3ce405080731d1e1e544e44073832610c482787310bda190429286390c42121446088bd162e462c2c285a10a5228f454490190fc61f843ef84871eda1e6c3c683cb226613d484e849906ae079c0c8807301ae25ba242ca2b0326413c31c87df0796427409c869b0d7e0c6c84c8e8d03c33eac18a4193a09e1cc42f68f390142149431c86210c022dd40f0819314561f84512878d052e16dc4c28a15090a492456144858fc21e3492484a71571064e5ba904f0e6217b479c80a10a4a18e40c981e1962e2bfc51e8479094e2bd20c9cb75209e17b429286390c4228ac3f08a250f1a064c73492491765064e10a8a2b0fc21e343f1879b0f2e413c2f685250c7218843aa899f1146227c56a85850b4214a451e8a8920321efc0f085c7090e064c12384848eab413c31c83250eaa28125bacb75145539a628f922296eb1f8482785ed1e72028429286390c02279c734851f140a2dd476e4e698fc21e3439e84a713b1289631c85250bda3ce4050904f144a1cc49288a14944b1f843c68a3f145a14a439e84a714492e2e31c904f0e6226da50acb1712a625547fe8b8a8f2b108c2ca863b0c0a180c90092a1077644e410692a71a0638ca3aacf050eaa1f823b8c6411f5112960a584a51fa91cc62f686410a4a39a48448e690bda1e3c79c80a10a4a18e43008a150f1a1cc46bb8ac3094e2ae423c873d147a147c4cf8b7515a91cc67bb85ed0c8218e47348a150ed61a6c176873106621e54731836d1ff23c9c28d878d0c42182486586670fbe0b3474392c108de1dc275aceb521ed3dde2f686410c7228543b5869b05da1cc419887951cc60db47fc8edd896627623cac7950bda18e479c80a11cd228543c686410a4a147c39e86a10fbe3a1c25484ad0ee31dc45a847958bda18e479c80a11cd2190435087df1d0e1dc484747558f1a1e542f685250c1218043df8edd1fb51cc62f686411eee28543aa85ed0c72190479c80a11cd21cc425484ad16a13dde2f68f39014239a450a878d0b4a17b432086390c4218246bb8f7724aa423e2548b849eef16a42548a2c9cd30c4c31086390a4a17b48478f390142180486587e10f1a3ddc28d851f1cd2281419a85ab038a14441c189d89eef1cf425689d89cd31e3c4d186410a36147c5028f771e4e06dc4bb82071cd1423e9208a0a8eab17b423c842f0ea942361899089a11a3e4a827c5ed0c8214943108fa98b16423a79cd04f0bd928f6320918b21fa37aa515d0cb0bdb422487885250bda3e4c3e68e6b218e3ea451590890a4a43c42f68f930f9a39ac78a87a1147a3ce45794fa99456422429290f10bda3e4c3e68f150b1618849188f390bda28f431085252112162c87892311f261f347358f05145626c4553cf11154d3ce6969820d06363f547468139213a2b0251ed0890a4a43c42f690ea946739ac0674a2b8bda422429290f11f261f3473590a7211214948788f930f9a39ac78a8f1b0d4628cc25985591ce228aa519d0a7144517b68448a3321e212f47d48a3d0c72188430286030d8242bc87489e520a640442f689c70c92275c2d78595240210641dd8f971db6280c106820107063ce41ff50e9a11243c4292858b25a625d49139120a15f43cc8444e0388ee43a2519c525211228cc3ef86cf206128ce84490f114661a8c2ac8b079ce21ddc85c4a3393ca))) (q (q (ReplayFast.packedGroup 6 0x36b40b98d5a882b07d45ef440b80e60a9415081fb20b50f7677e825086b319ec24443578b7e1b12155c5fd0bee17c4189921b18ca487c34142979a122e8c23b8b6a844301cc019803105450776039805d006600c402d925c81af3b0c28c90410a250356201858925f9034e2c8871a80e709f431085250bda034c322842f08f2077433980730b1640c45b787d50fa63db43b1876b0f1a0884225844d0cd219941ab80d50232147c217845923120dd2039c1dd0bda034c23c842f0c8a035c03985250c7618e43108601052e0aac28d852907ba16cc2898e7d036e2a1c4c2875b0e1a1cb43b987bb0cd2424456c87b70d6628fc58b8207028239bc24f83350ab23b7a155c5ed01a6191431084790cca1f1436887bb0eb61ef41e581dd085e035c790849b02de130c576429784fa188429285ed01a6077406b82970d72028423c842f0c8a3d940c1878109fe123c3b1876b0f1a04ec07c844b089a2f94332835706b203bc28f8f7e852f035c2f680d3096211e422985c483bb077431c89e70c02035c14b85ed01a614942d98a2a852f17b406984790a4a18e415580a1052e2a245c24297855617b405085250c72180c4f340d3852e105429280d301ae102c2f640d381a6265a20ac63913b1102e56d8aec880f2ae415a8af486f300f462642ab8962035a069c0d70bda034c57642978972035a069cab101a508861ac852f09e5034e06b80d30c7212e45c940d381ae17b4292863904fa188411082972062034c3e94297864e120425c8fef15e9088614b85ed0a4a09f4310822101a71204218876308960d64226878d1ea2162c81891750fba1f3408b877f0f4a3c547db909d093202dc069855901de1bc43a5840d0a52171c19d866c844317b424080d70c7212e43c1813904410a5e06b85250c721dcc3e9909d206204e425c82218282425457a41dd896e035a0e4c6451d4d035e31c807314261494818822101ae01cc2f687d30fae1e34368873d039214244608b9e839317b415586470bee11740ee85250b16035c31087d51eda13cc1ac924b00561f4c3c6873d0f9a3c543b1822100e618ec31c8601081615642ce85a3090e142c35e80a11a1219b40e487550cde101c1bc8b53052e127a203ce71170d0de61c190b50a3207dc2a58415075e395c729840706f119be31c86bd096617162458e5e8a1712a42d185590a16127c256829780e62d8c55d8a2702820a5c57b450b80e612b45a9440b8bda0aac32385f708ba035c3e9878d0e7a1d8c3ea879b1eda0884039852504fa1884243840b120207242568d088817162c2e385c50172492c0f284f306b200ac26486db0eb2102c240850a890f121c96a866c839301cc31d86390c0200fc4a78901114e0e0c85a85b51e2212b487281c90d7a3fc2285c58b0b8e171405c924b03ca13cc1ac802b23ce1b6437887050346113400280ee855714942c580d70c421f547b684f306b2492c01585ed0fa61e3439e879b099201cc33286671df6342424387550a160aac64a85c50172102c256875912021b6a155c7d30f1a035c2f6862124460aaa285c5ed0fa61e3431080d70cca342439e82210a110aae11087d51eda14942c580d70c4213cc22e85ed0fa61e3433386650cde110c5b782ab059a1124684873d00e6142428584ad1575142e2d1822100e618e430484ad16c6289c96081cf23a61afc690450980e61422155c52501ae492c0c885ed0eaa09f41558eb50385117629280d70bda1f4c3c6873d044201cc30180a108ba167c284445d8c4214942f687d30f1a035c3ea8f6d0b16190c2798665090e180c05083590e7a1e6c110807308ba1714284c4ad16cd11762f6864301ae1f543cb850906da142c3e9878d0c42199423a85251eda3f6c3aa924b0f9a1bec039827d0c0e180468780ad017202dc64a8b6708e603dc0bd41dd8a4a162c06b86210faa3db4279835924961f4c3c6879b0f2e132411080730bda09f45a1845d167e190c2cf8ef30cca171c2e281dd090e02e468746038c861b82110c6030442035c03985ed0a4a40c43ea87d31eda1e3471b873d08ba2c8c59f86430dc212b405047bf9c6e3db43e184811df617dc7e0460380e618e4509422196ca15fc2ba80730c72088479284190b2a18ec302860320c617a46818a74844310642bf85750b2a01cc31d863907be340c1ff82211e4a3e5a3b2c59508460efc1ef44c98f7e38da06bc5ed0a4a14a403980d70eca13245a1851f176a146c4518b2a81af149426486210bda01cc3b2889f1296117413e85310a5e146c2188ffb11461f4c3b18ea301ae42d4480494b8a62147c297827d167e253c4a580d786b610c42c58ffb1dae1f543e98f6d0ea61d8c97391ff219a114422580d70166046c7d6489f899214943b285ed0a3e01cc5128b3f170e2904684889f09662d8a520c5250bda147c0398a2509522e1a512ca250952132422e87650a3601cc2f68525216a228c5a94a258c7618042d5851b0a22340c264845d0a4a0d6c58c8e4e8f9f1f3c26244c9944a16bc2f6851b148228943b2852520621f5c3688aef09912c6631c86c0899316548b885e30142342420084c895df01cc31c8f24944b17b4292852900e6147c5da85b50a3642d45b38765144a3f445c64adba0623f7c71c4a41948217b40c180a09483290429285ed0a52146c039863b0c7218045778e7d0b6a) (ReplayFast.packedGroup 6 0x2f8228bc32d13220c4441f821b13710cb630281530c360a7c27384ed065a01540d7432d8c3608642bc832d0616145c30285690d32284a196c08709d218140a9861b053e3ab415082210ae215e42b480db1de201f4473832d05da1a64197823b14890cb60a9861b0442181415080db1de2021c274829f1d5a0cb24a6d19b180d239e0a9861b0442181415080db1de2021c274829f1d5a0c4c196c07d010e15c42bc91fd143a0cbc11d42ff853e0a84756860315dd086604384e909da08540ec8219065a30dc0de8a06843308640de84e9140d086630d857905fe0c2c27484ed010e08540ec815318660b3c10c42ff89d213b4043821503b2239c10a808709d20bfc0de894d23f92bbe5f882ad1869257e27384eb257e0da24a7cc0f180e141c60c493980d2468a473c333186d21962c5862b23e240c23dfc4e909da461a383cc8d09e23092213cc2708922f720a9cb2102a632b217fc8a912a206f443242b9846e0cca10dc5790c362bda0a9c4e9010e080c27391010a8d021e04385690c0a054c348418d875e485c033848e82a72c84656821b0bb6021c27384eb23be086c213818d114e2c842bb85690c0a1a6477683df063e0bfc8d9919502a63cd415c8c8e884f2c84043821b0aee139c2b484270d7617742f088a7142227fc31287bf0902272c653922d07bd109e04382bb8ad2181434842b985720d6c4e542b989c2139c2748ba917622dfc5888a910c8619cc218825d05763bea0c6c6bb0ae215a4302818d162617a20c6c5710ad217942f4918f02af080c4a740879e4a021c5908cb2810f055c043821b09ce13a427682032366151c4a783af031a47248dd861b0c0a3ac4213418d8406253c0c64295862e0c4c52f418d8ae215a40c641e789ce13a450889ff03ce281a0c6cf250bd1055e04384e709da055c0c682dd035e021c0ab818d05ba2c8427384e905720a543838547129e0ea450985770ad20f8c28b8bc518d631b41e789ca8e0f31dc5098517862626e215cc08716420ae479284e90c0a145c88a8cb28a2f139c27483a7230a32ca15cc2b91456468a15ccf250571079e0f38f92884f467426f88a6857332445f6418d810e2c848d98323142643b463b415782ae021c59085790c3606341868fd5057246cc5fc816f1801079e7ef8fda82af079c8678e8d02ae054c0438b2109ce13a460c8bdb0406151c1d483af2349079e0438b21043615e430d81e70636210c41f818d061a0ae421391b31831109e30686190c36184c302815d1f4e02f47578d5522ee2cb20f3c61b0af20c2c0c6c843107e47f2043c18d232a0634590821b010e079c60c85dd1835079e0f3833718c6177463342bf875e123a043cb3f1842183430d8605057e0c8c11082a302ae03c40b08087150e2bba1c3c1f31df10afe15f8f7b0f562cfc6108b210af2186c27384e906360e1c1868427049e43bc03280c5010e03642a38b52884f08047688b52870f3084306861b05fa47f41618059145d0afe1878c211642086c2bc84e7064a433c84b91fd1452257c444893911ce18bc2c58ffe831b2cfc27484ed168606340f981d3057e0e1c0a990ce870f186c302832302ba0a8a15fc21b1686063427687ab057e2cfc59085790c36181414f9157142643b40f3cc770bba31e20c6cb4301922cfc6108b210436183430d82c316c6093c3028b3f0c36086c5a1860d05862c8461087ab024a3d1c5b18517053e03241548215150e3a345a4806d084e06340dfd0ed142506361c38bcd18ee308c6288c3517a231b41d7802b03ce06340df80ad18e21c1c09086cc8a2f032430d860502ba0a8c28b832296c715e430d805d0496080419891fd06163f540ae8b53a33226425a4c95f11123e447c64b439e4a086c30685710c3615a42f480cb16860b1c0928f8b03112d0e2b884e70ad213a42f485e5075a07dc2a34b3f9642086c2b884e70ad213b4520845d0bca1b048cb8c19165b15c42b485e509ba179a595c4d9225d2c8e60f84f118712c662b4857116312c8627389ff09d2284428f8a0696333c942f24b17874a468a580cf851f250d160c1834495ef47f418547ab8c1a186c27484ed058a1eac7414aef942a300a576cc0d18092b6e3278f18812315dc2b48090828b13b4275814495632ac45064ad9880627d210dca0d15762c04274821a9577006c3624145828a3cd2558c4e91966086e10d84e709d249b45d84a89817e0954543c60d0c36089c11282c29483139c27691c8947f30ac2788c8e945715dc273856909d60e941f28368811f162c08b80af1ffe023a513c0df1fcd28962da838324312616144828b1bb1253e1d6848e929715bc2ba85e4920301cc21f9092914f02844f8489f848637f23e2cdc71cbe12fc72d47a58c82189c684873122e51e5668486688f0710cc81b47559a2235a40b98dc68e970f2c3678faf0be23ef2246c05700a61232396c18319e91c362d7804700820eec79546e18c863b022d9c5b30caa4412337c5af0ada0fac2f1463b8c76188c2c385a10c82462c60b87950fc518ee2c3843d238918e63268f82845708ac04043b7876e127a301c0d920f517f602391e48bdb049c86145a38cba035a2afc3bb082e0ffa292c7190bfd0e161cf83848a1710bc325855e8a1310c4810409181220f9a247c4e909ce151a244c5870d05121e2c9869288bb07f40d744599a0a)) (q (ReplayFast.packedGroup 6 0x54460a404b8c32186c0748005009605d45ff404b80962f52024cca500922fa2025c02f09da13ac57740498892025a002cbc90162312c3d48299235a0e1426c81e7014a025c1aa84e709d2151417f80050552145c7578bef182630644a78c0f08ae136a002c2ff09b22f2405381e7014a00145228eaf1795001617f87a90a8a0a648d6838509b2079c024804d0096029404b84271d5e304c603894f181e0d1c22b83770df21d3400291c0884f0bfc26c81e7014a3abc5f742ff8f52151414c91ad070a13640f387ab0a2e0bfc26e8427181513763d585170a8a18148d683850ad229042708615235613740ae86988c2b139c2748ad115a62adc3838a88884f13a46098c19129e198c56942ff8f56145c17f8f470f56145c2a2812b235a29041c284e1084e025c5fa844917b1109e30a809709ce109c2248d0917d62f9c2788b5c8c2b31641568c3a89c3025c27384e9084e138430a87b5194d138604b84491a122f9c55b429989c22f2405981e7182204cc26c82988f6b13c456744e1814a13648848bc9014e079c1f98bca89b72d6c5208aec89b32f240f384e109b6136460a44db8166079c60884db194513862568bc909c21ea44738ca50f6a2fda473c09706aa1efe2bb856907cd1ed605880a703ce025c27384e916262f2c6048c0f0a8a291422b894f163e0d6c5ad47a9979202cc65044e19792029c059838507f62f4a14cc0a50311079e0f380af01522f0c1f9829883cf02dc3d481e709c202944738c7c8f5302a41f98bd48e0f025c1aa87070a0e2c8a2a2c3ad0a89079e05a81e7016e0fcc623457989ce13a452a4097991e48b404b421b89ce13b461891c9185d064e05f8a1c8213010c54e4097991e139c27591df191e2c5c64787bf0326025c8d3810913e1074e5968c988213074c64787a90212468c0348939032613a410d8bb70326086c6478035008205142748b831aa212b45b0421b8326323c0208035028a139c78287df0d9e15e410d87dd16f5086e64780410f52253401a861b09ce15a427586051f260c3c10d90ed054a0da407883c11de115e60848c8f0f52468c0348939141e064e04b8109191e15e402091a300d2019401a8145059a1ea44a691a709ce15a427684eb06d20f0445380231272064c25880871e0a1f843c687b5038a3f6c2568b5e8f6b189c0a287b50ee2139c4ef47b58c86404400d419389ce13a40c98b770f6a2e9a49cc95f05d51ed6218903703a712c404341938ad20b342b884e90c0a24e43da85e7228a1ae45228d5521de0bac0438c2f21be03c44d881d3032631f463f894718dd24e631385292032006a3dac56905d63bb49684579a34e05f42b8856909be27c42f18ab11965042604b91a702fa15e408484df235627c23d4c06b234515e63df8c8e89c302dc8ac42278aee15c41ff41d3805200ac5ee4109812e323c01a84e70ad213b402091a300ca01a403581d316420f040d78227144e028c0be81670ae215e430d856902121ed4186831f0652179c35f4109995a05f40b3861b0c0a0a8c8d387a9234e15c427084e70ad213a431a88a7095a12c40848087150e19c42f391b1141243d42d0842f0c961a743f087b304ba2c3a3d4c7a906461aec45342278082323c01a856916420f04778861b0c0a13b427391a300d606bc1518a2b0c3203a40ac92a717c2089c3d48cac844f025c2b885690bce089c8de41d3991e01048d1806b006a025c2bb84e70ad213ac1b483e502c224e410d8ed103a646f4768860d0c360b1c356832e83a7183430d84e909da074c0ea823105892a2665391bf1935137626e85e10d8d24e630d84e709da181414f91a300d606ba3d4c4e915162a5c0a985291525025e60a8097191e135449c818909ce13ac0328a88812f025c3d48c1a9633080c7624a8986ca15dc2b480cb22f91ea6647922d191e1ea46478b1917ae2cfc5eb91a3095a0fec0358b43224615a42b885e32356282464e8ca3195632cc87a85c308ae313c5fd8a8921cd2a5e2748a9715152d0e8d1806b0aee186c273856909da13ac302836907ca06bc7584b3f817a43e48d14b19962e323a04bcc8f162e323c04b87bf8ae215dc58c83fe8bbf04940c4454589ce13a42ef8544857b0af43df4b2d994a115c5fb4b2189ce13ac1b44b1989ce340a589c4dd195d2c4630686190086011c2394af7956227c2577c04121052ac627384e9235d2a7606c8ef094ab176c2a0407d808201f21c2c4e909d60e12522c1f3044a3be250ec2271fc1253627384ed035d239e1139102911b18cc31789fc843315a4302869883cf02a405a8bce82a7147c28e8a08810f021c4d28219010e079c28b8a4102a6186c3028c671886295415682a30c062fea28bc4e909da07cc0ea432d82663d1a17fc94d1815086600d85170d81079e0438219111a0cb419782ff03ce0c6c7918a9c911b145c28d888d16321afa0f3c51703ce284a446c5710ad2179455841e785fe0c3c16781e680fb00c427684eb00fa036c011432d8ae215e411a832d19091a260a08688843308644bc451785fe0c840a9851718aa0bfc0438ff48a2f021c52a432d89d213b40fb81d485ff0cb4634815318a2145c44682ff1f1a086a17fc08702a60bfc62885171112086a17fc61b18a213a430282fe911b021c197451780860114577432d82a6139c19685170026014c6b9888d01ea) (ReplayFast.packedGroup 6 0x10a607487ee83bb1c1c21e862d0096161c2d088df0c82462c21487df061e18440ee470780962b5c7fd443d80961c1c4478899087a3fea383c62d1662012a308c04b05cf1b3c7b541dd814a21b2025c829009618b407482e7108e2264320872b0fc21f7c3c686cf20620772173c2e70a0303a4280885f117216a410383130d3e1f34852450181d21844052830f0a021fba308c6110a020c5c18988688c2303a44248a3710891406320872b0fbe132636790a485cf09cc26480a504420c3c16690a50f9a39ac41786410e560b9a264c02f006a132428087d50f9a3db4735872b1e0a19044a0864b11f2293c85a878911be146c71b89328a03429418b87f4899303a442f884505aa0c5c173c6410c5a03a40178035149e212c2c78ffb0fa61e3433381c50a36213485a8f0710ad012e414870700ba03a400782a903a219343168033006a0b9c42f861105a6414445387651096163c0258f091c52146c42b81c50a024a7447880e91146132474b884c8c2303a42ca85911096215445184c9109a146c28f929d10ad0b9e31686f505ce0aa43fa861110090b9e786864d0552016c02e827d05ce20bc3f0878d0c5a00c401a82d11a5619a2383cf3f10291be612d8516887f10fc41b46f58c9a2b2a31dcf590d4517fe2d085c687ef0834192911c8473164428041dd806600d444888930b221404389851b07ee199a074c0e9105e188c11c81dd0c76146c29088251e4e2cc43fe41dd847203a441786230c8200cc01a882903ba17fc41085010e26146c29b87f5104a0b545e386668bff08e4074882f0c461dc20eec82901d220bc2c885951042202c45184c9101e146c28f90b5104903a641780e9106e07743fa8299104217fc4058a29105117fe16a86290472115e320923e83bb20dc14c80e904721374187831d100a202c410878f03ba1ff4166835885f30c6c26e41dd80e608e43c786250c820be40ee825916ae17fc449878d228a1e5217cc62504721904350923f0fc21e3433386691fb6146c6848f271f1e24f2074c83701d20a6411c805b00b2017402f86f51266190422b82f9204a241a37ac82f01d208e437a86f910ea224a37cd13110511bd61ad805d00b603a4174803500be1ff41698e230d7612546848e1c81d30a6411c86f901d220bc552874d0dea3a3c3b987630eea3db421886270472190433884e306b616348078b2509e611443d9851b050a1c1a3a6c871146e22b2383cf2710f11be614c823900b600d402f82f901d212a424a882f1a1239241ad86f5916228dc43b46df876a3d1230ac03b0de9184613681dc8b33433c1398f11039e197468c451789c63d8a281c58f1e8513ae7a48fb089c3161c34544dd814a491226dc1831b5511be6c3828d1b39111e1fb8881059e22621fbc2d305aa219a1f1c14d25b10f266b68cef1a850d268c6849a85f308343e44239907e08e417c800d001612dc0a642f984720be43db8349079222e444c89f1095e23e41f189570626399a1f1c299095624cc488863116090f261a4805b00be02842578491006200d438b434980b6017c25e8495097a016c02c8031006a06240c18d1c85f320bc17c86b90d6a28a441b834920d6202a1a4c0a11a121f5c36884c302fa4b6217cc23900b600bc01a805d00be0be445a82b511260cac00d84951a120f2414c8953088e236c1a485991cc60fbc1fb83e2888f414c25b890c87930ad4449805d00be152c4978f27127a147c71f42f99e5a08e4017803500ba017c1e487730fa641dc17c85490a9613bc14c84571cc612dc1f7891508623a3c24c88e307664b6a17cc23907921f4c83b805b00be12f424a848105f214a472e42f9806600d422b8f2705f2160c280882085f30be421fc29910410be602e805f128a24dc32182f90692100c47143c980b6017c25e84950f1a109c1e4843f0a52111c22bc457056a22c414c88be88af224414c88a0888f12f433f86c6887f120425e86c7097a016c02c805d00be0a642a5818903063702213c6430a423bea1e4c4810c4e0f24213851b0a523c9c49582991289109e195805d00be072433682cd084e152471f442780ba017c7938e63039e152c160829908de23f21e4c05d00be0cac24086270b0e44843eb86d10982100c1e481c90cda0b342138f271cc6073c838854b0582140c23785991199109e25c88f28793017402f851b0a523c9c495834911a90d6613582208473017402d8359084e0ba41948031006a017c86f8239063e0f24450888312ae10fc31a825b088e3bf432b849124d5111e323805b006200d402f801b092a229c6848e3918b634a470e8c570f76111c36f43c986b208e426d90dd08ae1ae41e444db861e052c09c88151b1e429211cc3590652109c106805b00b200c4017830520be184411c84570d7206240b644d98b16208222bc67f1cf908e641b85bb00b2003c02e805f0d6a0a6412b854b047208d41fd851103a910fe450888305a2255a213c65904e63a34194805b001a017418d82eb058a0e7625c810686b3016c02e895b06b23a34552831b1e4a2224175838585aa38aa1acc8a512b63c8c4ad88a503ba0ad413688c6869300cc01a85990a92140217fc65f00e609ac1ac42998c6e29ca074c321014b01cc135843e809b0e741a44005800a2fda025c6410c5a38a43334005800a012c0f3815b1829012e00281e70096))))) (q (q (q (ReplayFast.packedGroup 6 0x1a641878ac90f9222ba04cc09b1022011c0208843013612ec1e283ff0aea48240e082210bde3b9c3ef86cf20ee1fc42f785f30c42026434c87c9061e2b24403409991ca1fb420180988443210c31080fb107617bc77387df0d9e41da07dc0470082026c25d83c503820f9490480ff0082010c3b4815902be0cc40c183c8813703ec421809b0966244c0ddc6411a12405204dc09b108609040dd83b5044240bc45d42418082011c0e0824103ba3ba2120c05300a2010402181890d821d5211fcd6902ea344211cc17119b508860a090ab1e7906ee39488aa81f7026c2598843120a234c07d891f0b5e06e448e86490b4a287a07dc4b3120a168407d85bd037224743248a1e8373196c88240fb801612cc48280450026004400a885301f624742da8a250d1903ee3248ab48137011c02083bb07fe16d42ce857503820f9490483df0e1a12cc4218671002e015c1b3881d01f6243c42d8a010862139432485a71eba1f843ef83cb1d0e42743ce8139013622da07dc81d07be005c02b836701f6242c21884a11eba22cc97b894881f70f7c00b805706ce0f9478287df0d9e41dc07d884f122e052418781830e8103ee78287df07961f8432484e50ce24044218909d094204e4403809b8082010c7ea809b02be1cb204dc1490616408c4424099808e011401b80410086358c6f08e511a1603e407d81bb03720dbc1b8809b0131081e02880110129077602980470086015c300860716b107062b3856d07fd045e02080431ac6342c0b984c4820f165c77640e9823e047433440a380a601440c440a19d1e453471b408fa0ee3b847ce406f9db63e5c10084190b2a0eec62083df018a0d5404b8a85049d017e33e83bb083216542d784e907062a1453a405d87fa0fe42c0405b80e60a8a02cd10b0311012e29d8f88806b002c7e64009807a00240e04033825e48ba018c64508f637aa017c78d0e46191c1688e0b055e146c5ca402580e609c4152400f8c5a3f22005c0e9004a002c42a802f10bd002e01280e910be10fc31580e9004a002c423805d001e074402c884905323a843de9222801710fc02c80e9004a21241898429001609ac110885f059a188c01788551f261f4c3e687d90f1a3a743698fdb067e215c018843d05e217e4333851b06b21ae40c18850806310fc02c80e9004a2124189800b04d60884166885f005e21540258b00805f10fc02c80e9004a2124189800b006600d438985830b22012c21e805b23890096012805910090096417802f0fd20092017c43f001600cc01a85830e261362012c43f0c460c4c103800b04fa00c401780250066471417a87d30f9a1f6402d878d1d3a1b4c120823f05e209642fc826704d20884166833f0cce19a41cd811f0dba1b6436b86f10e0a1b8c07781a3236e32e202dc00b0f9a1f6474e86d305e20cf412c82cd0441016617c800a80970f8c414400b8852012c1f1800a8097017c414400b801612c40ee80e900b2017c02e825500b6248c0c481831d6e3652005c00b01d2016402e805f04aa0774025805b05d601bc50482d51cfa37ba037c00b062e03a47b587d90da601bc384885e80df002c7b587cd1d3a471c91585b90016017c0ee82d5088e22e4359800d89621b1a005c04b111212c40258889001603a402c805f10fa2114121805d04aa016c439818903063ada005c0e9108a002c02c80a300be21f4121805d04aa012c444805b001a33e425c81071aa605cc6ca84b10311017e3fa842900ba016c175843f105e0c5c31782d500be162c7c987d50fa63db438c878d00de146c33384f30cda17e4224829080df017c16a8033006a01bc35c8f7480df0b5402f83171f261f4c3c687190c5e03a402d8059006200bc0058033006a028c0c48f7100de37546648e211a5a340433681a100720e4c047406f85aa00c40178025006a14c429780a11a4e331c67f8117015e00e40378f6681430b548c885f91a1239ca02fc033006a028411c82d507ea017c48d805b00b206240c186ad1b3d017e25c891b00b6017c24982e711e10fd616a86b91c55028616a80a10d7212bc0188d2f006a388c02d805f0922112471340a181420b542df80e900b60164017800b006a028c0c481831b4236ac65e8ced0bb60fd46d1443f83ba20da173c47b1c4d0a6602580e910c6146c28f82ef10ad07760ee829900b6017426e882f05d61fd416a82e71c250a660ee8429053219fc074805b00b2017402f86b509ba152c12a82eb105e10fc3f787f510520b5412185291bd90286050892087c703a412187ee86b303a4007805d1e9a0bbc0e882b706b1077618f81dd00b60164006800b03120f8c25b8428887b03a410387ee8853012c41f41dd8096006c07487ef0532208454187f50c6603a47bd805d00b62a0c175882f05aa077441482431bdd0776025883f095620547c7871d1015012e02581dd1051012e417804b053210a492888208097012c41b42e7806200cc6eb828d1a5d07760ee804b085220dc26e859301d210fc3fa882f0c4a19047bd82d50e561f843c68e731fb6199c412851b0b56179435d8d0883bb012c41b882f08520c843fa830f0c821cac3ef8e870f5e0c7c40240a586b6392a025c42903ba10f4025831b0149012e02587f5214e0b9c3ef443d8a02077602584290ffa090c0ee804b0b0e168401780351e1a1f8c3cd926f0b91) (q (ReplayFast.packedGroup 6 0x16942d485570e6227dc4b882590f7649521c6c26f035d0bd67878d608007000c4fe87c913fe26742218987111a1bd44d7831704b619341c682f513bd0e363e489ff1046052c04d8e932462163c4e04003933a1f244ff838d000627e44ce8443130e0b3c3e489ff104619ac4ef821705c627ac35d8e1a88871f244ff864d0fd2172c84a90df13be04e44b886a10fbe2ad425189c1257e27f21c6c9af0f1e27ea001c9fb000616fc4ce87c913fe1e3c4d7862705a6193477387df0d9e27f435f8f6b071a386c4c3830f255e09b47e7889f12e1000e3e489ff133a193477387e10f1a1e3c4d786272446146c84882d30fda27dc39187df0ce2208c0e289d10cb61c244c382e30c72096c62981b70f62000c2218d031c291fb63e489ff1dce1f843c686271c991f263f687c90ef627aa0e4c1c90b8635ea3e4c7c913fa12dc4ef818322ea27ea405c33f05aa27ea402c62321091fa63f489ae8fdb27ec402899d096e12c425c89df13d61fb44e848058f6e25c44fd880b135e0c9c3dc8f4d13f209442a0880513ed202e40584b113d5202e40589fd0f9327ec3e4907490170c4c25889eb13f6060c264877f0902130a402c52104863822401d0cb13f51ff64e887f583061fd481689fc8feb1ff43fa8321130d1ff625e869b0fea249c4c347f58c961a843f0878d1f8627ea3f9c25d06220bc23f7c51b0a423c9c4fb47ed85a611ec32987c920ce27f43ad862322e51fa615a89fa8f9310c40c187c9138212e44e8864508f640743c092bf0f1a39cc4c347c99f5e060c78a877d203a12e44e847c18296277a3dad0a71e0a25c419289f68f5f1aec83047ad84b619cc21980fd0f621c8485e47958c4e1e523a2c6250e8a1e3427a8667033e0b3414f47ab9a1213fa3d4ce9b1f6d1e965068ad913950b4616886470cd10a8e29482a28f3b1a5434b860921c1142e31a825d0a1513f676184fd1d591e466608db9079e36f204fc41f049a027c3c4c1c10bd113f629b84fc8f0b18c431a8a8e8ed3197c32e8ed28e9b14cc14f826f03a11cbe05b86690cca03a481c45578ab2155c546463fa016017a2f7c7ad00bd156e02f86a10d461ddc85f453384d60a7a1acc1f9053d085e326805f0eee19c421884990ab21574067c69d1ede1f7a02fc7e521963d2c504805f0fca432c3eb879c80bf1f947a590cb1e0a1cbc3c884bd0d361a8c3d085a9019e2934039805f0e9a2a543b490d280bf1a8c2d4855b0d42192c31f85ef0f4219dc3c2878900be083474688970a65017e0a485a90b3a1534511885d1472085c02f841907760d623c2c6a30ab61a842fc87c0819f1f94350864b0f421a8c8658f050e5e0c3c067831f0f091e76350864b1e0a1a8435187a10bde15342d486810f391da686581410ed11e763b88bb68f0b26c43c285a91435085e2ad85a9042d1e2650d8785954e2bca299c593156e226c75e8789155e14cc5684217842e2184510853314711dc65b48a431e222b723b4cf050f421d364d88a3b1d1a2b4a075c0eb059a0a82179c48105e51d060f890c48e5b01e404a47298126445a38ec6731d711a1e1de83528527009c0168ccd198e198c665410986261a743ef8e870d9e1a142f98686805734c49044029805600a43f9881f100618cc12e8293005600b431984f68017002c0844145801605122fec00b0bf919ae005866a8e27002c3c2470980162c0a105c00b04151c1e005929e8de3002c5d5468d80163d5a336c00b209118f6005916a8c57002c649457b801615ea308c00b1f4517d60058fa48b83002c7d045b980163bd22d3c00b1cc90f1e00583c68b33002c77b40238016008a036c00b00d914ee2d692d68547382c15187ba8a7306548e490870b224852297c4bd0f490be601582f8810b1a6c04245098ce6142202cc13100b114061368900825704ac7a3437980560de2279c6471acd0b9e2be82e689bb19f476a44d98c4e14e2228c63108a1128e3168a3088af163494144358c4a115a087c0731d65038e08780e286e70e241b94325864a16621dbc435076d0df621c837c84ef164482a410384ee040a223c07324fd10fe0399056887b01cc81f442980e644aa1fac073227d0a7e039829e854b01cc15242a180e60a821f1c0730c790d662ca8e2e867b01cc6c042f984ba17d20f2c1e51a1d0bd63168ba485cf15bc7f9428f84ba0a3a157c625165d0a8e3149146853318a485842718ce6170212ac625226909067988df88443189492041178c4a4922000c115000103ee5a0809681c7034407740d585960b0c07192568137002c25140998082011c04d84bb078a0ffc2d7882b103a011c020809b09760f140e0809907be210c06a8f050fbe1b3c83b801700ae0d9c41d863701f5026602080470382210c04d84bb078a0ffc2ba859d0132035478287df0d9e41dc3f286d10c9213941108403022d088646788e50f923bb421788ab1fd221ba06ac8430136011c02084bb078a0ffc2da88f51f3a1f7c36780d520ee252206ac843008e010404d84bb078a0ffc2da88f51f3a1f8c3cd920910b2070400b805701aa235c1ef80fb0c6e0d9a04cc8430136011c02084bb078a0ffc2da85752412070431085ef0be6026442c8ee70fbe1b3c83b89490d320c3c56487c913610266421809b008e010425d83c507fe15d490481c10132214c110862d124908862f985ef0c42) (ReplayFast.packedGroup 6 0x34da3fec17102de335a055c14101550a2614483e881ab187406a426f847a203a0ebc1d704dd027e2d8809e878719643fe437d87860df2414c829050605c467d48498afe06741e342899fee0e9c1448fbe908f26e415a89a4901f15cc2bf8f990d251f2640787c8908b0d5404b8233045e0f6241fd009066520ee121896a906f052c25d426fa2760764137829e89af032c26b482f9dd6172240ac58502111f2659e8b3685170a2c7024709902a371a21bc3351c59000e3848002815710c41a440a78156029a007c3b5001d0a2e6e884371bfd02d605a828a8f3b0e9c02691cb07fd0f963e48dbc85130fa42cd8ff707ca0ef41b340b58512348c1438d1e815702d405540199506006407a4239847220bc0b8879c905f33940b78cd8902b0ce471d47af866e38aa11fc23f1b0502be3d780ae84570fe411547e98fd2205467481731a7920560b8816f19b908e66a38cf302ea35c207bc81501ee08e467a48299b92366a112c3fb044a1462412c4b10915208e1dd859b07c90e362b4857707bd0a76150838d05390a26145828d0512372a40fc06b103d208603280610921207e0338490902b03dc69d4241848238620f9d1a1044d066e0f9819a901f14a42908b328403080492d4197832e06ca405d1d1239e0532401d0ed18590a2e6e68de5051634923fec32721811fd64c682d312f5161e12189628163161c71840a9815202c201ec1731a0d00ee01e803b1a7d02a605a80a8816302a405c80b1197d007e00e801e8fe314742948ad28fdf0eec1ff446f82b2055423747ed8fde383419c8de88f2700ec3f6446f88de1e4a3f7c337067637ca160c32b05811fb601f803d1a9d11be2378289051636223c9c7931a2e0a1c68a45a99ab205cc68043c9a39e025205bc3c90b5102be6cd8df7066e37ba054c0a9015e02dc66240a9997602cc6cb40a7815233ac0538cba8fd335d467b81751a991f2668681731ac91c1e3838cd0815302bc0548cb68f8306140c3806c8f6b090c4b647b1848625d23d7c23d1b5e0ce419a8daa8f3b05cc69c474d9cb212fc72e47098a52147450140ab815602c465a470782e6344a349c2430fe119ee35686c085930b2404a4631844a07cc0e845f184e61c1a297c4310a5d172e218863e8b5334d46b6817319c10f261e4817102de33522d3ce5b199e0f3c72745578aae2af22d1c477137500d609880cb0069126e219849a8abb01cc82542f38862189c17941f7a27607dc3a6454f9eaa0cfc088811f08b5066e0cd81d481ef03dc67a816f02e6339a29ac3bb0b6a0ffa17bc141157e0bda264c6311d324a3a221c6310c6a2a4221bc4f102110a0e6bc8d7f0b863612140c4f1072a14d2084c28113d6132421b89df000627f43e48d5113fd000e08489af05061f0400187c913fe0a044f58109135e110c4c387af13f20a0c17e807313f6462c3ef83cb01fe270409c928e88871f244ff89fb0c820b5435087e10f1a0a042a789ea85070a044f58109135e1f244ff8671086e277c22189fd05062674218831f063a1e744fd82e3130e1aec16989f91e161f8462e8298863b01cc136831d23e50a0e08489af04e6110c4fe828113d60c7c18589fb050615bc3f08eed0f1a261c16a854f838a132625689d08947154c2f8849888871f244ff843713be04244d784431e7e2672141c109135e1f2414189fe886f0a0425489ea85031f244ff843713be17bc4e0843100be1ddc24c85591eba27f42ae8671257e261c2ad89fb0fc219042408280886f04244d787c913fe10dc4e091250ff910de08489af104610dc33589fc886f04244d787c913fe3fec3e68e6b05071ed43d0899c8433017c3bb8fae82131f244ff810913d608644fc8f4b0fbe0f2c3fa89d1096642b44ef421993f61f244ff88030fbe08644fe8313099108662c9828306220862141c7c913fe04244f588030fce1b4c0c1833f05aa08667768986841719047e541098212261c3e489ff146e27ea084c109041627f42c986bb0d25082e08482ed00061f24198832f13f609ac2d8807313fe208c1898d7713be19ec10c89c104ee0efc89b820a8433188c3e489ff0b1e39e478387cd13ee39ac21b8f1b13a104264fc81090fc212b44e889fb0f1a1f244ff878f133a27e4176800306621fbc39e41098f923d2c4ff4003843227f44118109135e000c139828313be110e3e489ff1e9e1ed2141c14b0b4e0c32084c21913fa000c3e489ff0c5a27ec3208109055616942d4854f1c5227dc4b8825924a908663e489ff04320c3c18f89af050635dc25489de85071f244ff8219063e26bc190898713d60c3c0c190bb0e6e202a10cc0030f9227fc411844313824afc07f89870c02182431089fb043227ac684828313be19ac51b89ae8507190421887310a5e1d7c166844d05863b0c4c242198f9227fc22189c113f6190495f89871dde000c35d821913f2277c51b89af154a460c4b8825103661a8412187e1188a37c46e782830a11110e3e489ff13f6190422189df0f9240944ff4443888627ec31387c913fe19040018671104619ac4d782191c1e321c4c384a704ba1a844e88b9d0fc10866411866b135e08644fd87c913fe1aec4fc8a372316261c3f0826b1dda0bfc3c6856713a2071439e82cd0a420a7c2d189f6888727ec684844313be12cc2458e3c8887189c3e489ff0c82000c3388a1f0862))) (q (q (ReplayFast.packedGroup 6 0x4ae002861e82332714785899481f700142d7856f0afe03ea088c56f0aea178a07dc19907fd037e32182d70a4e199a06cc3710d91035644c889a812f0c4444b4091897a0a5a046c3130be5012e10e804a810f1adc172407d8c1e035203bc3d50695012632987ac807f12f43d5402d8b6a0892005c15108dd0016002805700a6002c24a802c800b002c0168145007e001409985710ad212547a38854807f06346568005012e0d542bb8569195e00fc0ad83e71792135c06f83cf194100fe6568af7000a04cc04b835509ce2fa48e6906f092a122c2fe83ab08a632641c68ca101be03ec201840502de2de450481190a5e12e4043402d801600140168cad00920574095803f036222e2016cca5000a025c27384e90a8216fc024815d029e056c5ff8bc900e201dc65083cf01660234373875d005901de2a28157117100b604b83930819002e06c84bd000a025c6528393001600142b486050092057434c88c68017002c2df8ca100ee2f241e780b308261d5c371802c80ef025c65288b7000900b6224808d17d201c40a78bfe80172c4c002c09706aa139c27484ed001601540228047091e00144a78c19125a06bc5764005801601f40b9800508a61232002c48f008e21440218005008a00dc04b802d17ee30fc64c8cad0222078c1a38507101e1b3201fc09706aa28fc45a400b982a079c005807d012e122c8e6906f08a60afc03b806d0bfa0eac64c8ca1007e0d1c81a8bf7022202440b7c03f012e32b41ca802d06aa0f3c1b98bc90e8e1b340f681e90436312c29c8c2a8123025c6568c1503ce0d542b484ed210e025c1ca802d06aa28fc615835d03d21cd203bc097057e32b41ca802d09d213b4086812f026a04a45f48c5f17ee03440f7861505520ab40ea8c3e8017025c1aa816f0f7e32942248be900ee024400588ae82df01f4273816f114e46a404b860d0c3215a465283ef03a607cc23b84491a120d6c5f48b5d02e211ca0f9c07d09ce329404b8d0906b62ebc829814516f5074e03e84e909ce229c8d48c15194a0fbc64c803f023e079c04b802d0c1a18643e485a3089234242398be905023b4461581b1053622ca0b7ccad02de15e4657416f80fa46a4453407d80fa05bc26581739622123c0238045008613a46568c3f1932074c42d416f917601f603e82bb09a205ba0b8ceed1da105be03e816f012e0d541c684e909ce18144478541194232b406f83cf179230a40f9416f80fa181444785690d32025c1aa838d09d2139c2a08ca1195a012406f83cf02c22f2206fc4e909ce1f2459a8153167501f603e80d9899a32ba03ec8c7083a305404b8355071a01f40b7806901be22fc5fb80d923d9037e60a817107f62f540b98bf701be47b20b7c60d0c36184c2748605095a0d3a03ecc15194a047c04b839303ce32bc463802d06aa15c42b48c99009201f409186031da20aa413e816f195a179c1d8824d14820e1c615838f187d05be0f384e709d246ec625833b18be06c415e8c2b06f230fa03ecbf702de2ffc03e822682e330545ff92b502e22f52463d2d1195d22fe0b7817317fe01f45ea48bb8082011c11348b998e6317c19a8c4a916f056c2248be8916b139c08443c9818a0f22459cc5f066e31ca401d0ed1006263a458c1fd053d22be60a8bff02de2fda015c5bd005522b602b8051085522962c9916490b7141c47a448f80ae01542474847908e284242bd15302290fe642d8e3283330fe42d783f323f617a2025c56f0332012a165c3fb08e505d642b82cb19da05d46a042cb82e205bc66942c585960b122d4c6db0dd2027208ec5a91b5104562f591130bd1044e08a811d02263692450c65f058d08be117805c913f166c95041d1872e148a025c04b03a107662b78f808097012c0ec47b18f622822149c2931059045608f8114913729241698a7091330b3c16a8ab6912f190416a825d14b23d7a275c40309d50b4631482d09123224452582d314f90736311862f14e101ee32e8af900f60dfc0e6489185aa2242449c5290211224653e82cf15811e3e4e3878f1329223e2c986bb0d21016e135805a911b294c3c78a9a911318a48a7402f84b600ba165d0d10595220e7c981089103083412746c78d8e17a243ec21104f206722b9c56d0ae6178a337c66f1c6514f629f853d00d921e61d2902886970e941a5487781963aba439c26b0541087e10f833090bf217c6d6487187fa02fc2eb822a822b04540908d40823b04740888d5690db01cc89e474d8e9a371213ac275058d044e0898d48873f0e941cf835290d30ad456a48678ade08da431c6c50d2d218623b89d8884b1b043f44421884a1084036485d8b9a2172140c1e90501217e94683351b2921762ea872d818e1cb242cc5cd10b1216e2b685730bd11a2e2d784190d163e5a363c5ab10a62e822abc4310aad0f7636383dc90b317542c048579a66337c0b98d6a90ab0ebc1d585e690a70ebc1d585ea90a3025c1ca838919351a2e8fd83fe839b0734011424d8496093403640ab84ba02aa342c1830d091a263ee8b070fbe1564351468589861b4485c45f38d1217cc81e44a38d16128c342484f8b2a24a2426c7310ef9212e2c5810884772ff460e419b8b760f0c106819b047508a63628fb2843f087c114858086ef0d1c1c48376901f1d1c1bb47fd8ffa33c46a281751add1ff63fe8ce302e6) (ReplayFast.packedGroup 6 0x2a8c08e42399dda005402a81ad8c6e06b209fc4ad04de006c78287e10f1a148439e8810806f006c33f869b202e09bc00d8f05006e04ee25484ad11ee23ac38686d5119d00de137801b0b4a00dc36f84a9103100de254826f003600dc1d98f050fbe011c0208e3307cd00de137801b1e0a1f7c1e587e10ce2135425e804700820fb446e88e11c66188c2bf88d10fd600dc0208043086645e409c8387027e050409d823906e210243ac88ab21461b2c12f8fd510dd0fb6386882a87cf1f74487411d8082010c08e436f895212b4386891907ce240a137c36f04dd0f9e7dd88e886df1ae435d84d500a6011c022805507ce0f5464482e90bba011c022804100560dba1f3c943129212a4256870d0c46242c47a8fb911ad09be02380450082015402b83e70b6609bc4ae84a9095a14d42da8919120623a490c85150a963eec454896125ee0ad4465426f87da20cc02380450082015402b864104de25540e085b51dda486428c85150a961a8443f88950c0205241fa87e084df011c020853504dd0fd61878c7484df462c3f1879b008e011402084ad0b6a14541ff851b04de0024472426f8b1209bc2ff43ed8b663c5a1f3c047008224fc4a184b103822544320918b0fc21e341f38f1712910f9e1f38eed1f9621ea1f3c01500aa1aec49f8529125a165c31b8107035905d616a817487b33c0c25d43d5808e01142d59218870f011c02080430ff90e0e0b48c8b02d90dbe199824086bf094456f8e06866b2d145b48fb1171d0bbe29b82ee86130b4c167898c818f031c04a42f99cea4a2486441158da2435207dc67720c6075420c8d0301f500f66d8803d1ab9032605e80c9083e16bc0318065022a0e0c3c442f5830624220b5c7b11c0d030e0b3816b018606220f3c6770b26079a007c58f001d0b9619c8e0685b3014402b842b013104861cb81210db10af60be83e5097e0d7a146ce8f0ee61d8c807828d08a10aee07b8a510606202a159c8e91232028449d42b1818a458a132c0fd05c9098609c87e881d303a416c833e84ab07140bbd0fd219504668dc8e3281f30c4c27040b18292042203ec07d016212e44e5407d80fa265412189690162272c4dd80fd023226f407c8177134e0ca417a90dc82ef10cc32980fd04c2050470886fd0e423a2c19d82b081f302c44e585bf01f2046605884b7139501f612189690162272c2dd823d0f6e01f44d3820d1f36433c09c8119029626f208cd2290cf201742c1868f201a272203ec24312d202c44e587b70b7e01f425a80f9810a271a03ec24312d202c44e5811912fe09540b9842d065620244068247048a26ec03e81b7039e270c2cf84b1096e26fc4de818304ca0dbc07c879920fa271a07cc7770dfe127c0bb8179077203e42d442658c9e14344e387990eda2f9208cc0b11396090c4b487b7062204648698255828212dc4de41198162272c3ed8e9d0fb21cdc7b589c90d6e271c74089be816309944dd80b1134e04644bf83111aee12cc4de411984ca26ec08c81ed137a10c405889a70b42203412286a31aee05043ef8335062642ac24f8e1113920edc1dc85f9020e0be40848255138d046605882bc822f05042188e108163090c4b485bf01622a944ca81190fc21e344e392f7022e0422058c24312d216fc4e480b1056625fc31783171ed61f347358119064a3c1c4e142b3a5a6422c4de426588a63e743ef86cf001241dc4e4410b85aa1fd2004c2651376002408592f705662abc555847914790ace08592f700122a94159407b95f2011c03d42b3938e0424928896884cb26ec32580091dce1f843c6927d138d098e41f8308838f12f400485bf02160c7c34d86c5038e12ea004c10b1376002418f85930c9623b434c855d0d76181c3048621114e27b423b86a10fc21e341318a611cea2ca2131c64b0d421f843b184332086172c226817d0ef1002632586a10fc21e34504800924e6299a004d2f7166a138c32588dd0cd62c9c18f86a10fc219c42198a090c4a1ecc12c87df07961c8c46c869b0aba47d418e85830272051c0a1833d076e127c28d851f0a620ee459d807b155a0ccc16980fd04c6099410a80090565042e085838705760f3e4e285931dd90ec619080731d110e1e08583870576041c44989c687570c8449343879376192c77387e10f1a1cf44e342bb92fe0afc4dd410b9376192c34d8aeb21961f843c682bb14ae01cc190810b14990aee57582bb1ce5042e5758073020e223c15d8ae7147a2ba2070c10b01c20e1a1cad0fd1df50e4e2d585371d510b0e30482c2871f2b0c5c782b515fd0e360399242870f180c8b682a086f34a6c8e49287053d0dce2c8853d0bc50d7618b89828697151c2f142ff863610fa172c64718f50b5e74787770fca3d2a164c7b513c50afe188850a857b1e3c4d342bb95d611e4571422f9eb2462a002c005045d087e002821e854f0014438429b800a1a2a14bc0050e590a060028858849b0014436422b800a2172113c005223d0896002822a843b0014164421b800a0f6202ec00500b907ce00284dc83df001464b41ed800a0bfa0f3c0050e25078e0028a848107001404141d5800a48020e9c005087901e6002807881cb001407241b1800a0fb20ccc0050b9d063600290b682e700141fa4171800a3a52040c005010105be00282a682af001475d4151800a118a0a2c0050b01)) (q (ReplayFast.packedGroup 6 0x387c3af400f86b616341da8633062e1a0c00787d50fa63db43a987631d220f4c8ff811b034201c41cc80b31ecd028605089ca831f29ac0c782c6823710c41ad84510236112a0c7c58d06b60ed4443888b09c63a3c0508f51201e1dd43b987770a3607a41cd87530ec61f5c1e890cd08a21004059811b0dae1c0c0c7871d04e2167454c82d905c340c454f42d9810e164c2f1418f831e068a163c2c71ea229aa163cd0913190af60b8865f085a49ec02a42bb8eee017a0f9c3bb03e501360269285200d021635a8084856f342426142b388f61a12147ce351ce909be0c184ea84c30adc29940579c2e015a12fcae7146e299211cca3715f5087620d8042831b0df4011404b84e6063416381950095081e5628f23172103060cf80c083f3190486590fd0f2907de32f824c83cf11dc5a741dda0ba016471241c7897243ea0dcc6b50f6d06b60ec80351295030612e83110a4a0a3a040c5750ade030404041758486381a0a6c31f21ad000600081e6829700041b94035800200d209dc0010a7903d6000842081cb000442440df80021f02061c001163102de000866a809f000402740a3800217c204dc0010de10266000868c81070004336406d800218f202bc0010c550156000857a80a700043084051800217d2025c0010b71011e00083c6808b00042cc40238002008a021c00100d900ae00085950cf201cc01586ad0d4e074c04d8043212a039420c8441069a3ca2021c0010636140201bcecf021100ae18d800104da28647cb802b1ef216b432b80730af619e494d81570d6600dc943851903ee3202020c0010406416c58c816c806f19e42d68595060605141de808304da286435980010b2a4a6c94382a1053e036c0fc8023049e10840d48065069500ae2d686b30b2a19e41dd829b03de0c6c33c81d50422012c76d83a31f2e165401586550f9500ae13680730cf20d3c1778378802f16b40a240158b4220ba009c5850e3d004642684c08003004401580010082010c268823e8023004440081ad002a004434d801305da0cba009c01300a6028c04c80f50056005c435831f0185005e008805500a6028c04c82e1002603d400b8057059e00dc97b83670e0100de0d68011002a1a6c1974011802a00dc051802b00a6000489680110d3612ec0ee8013013203d40b282070e1a08a2008c0150b4a19dc000805300a2011400980110086026407a816702ca0c3c10383db07ae3a4c1f8870d0c3a183c782821d058e1f7c10282cd1d0e18ec3fc87f3016d00de023891d030600dc48e801500021004485805f0da21312023c047008a16d490c40a38056005434d80410086028c21240b7816e07cc40340998132000205bc6931055026654192bf1dda1754456402b8002014c02884d3002a1a6c0238041008600ac0a58a51065e0cc47318099103a00de00a80010802060c262877d096639ac01b402b80a6014402a8057101600ac04cc0010082010c268875480570154028804300a6010402b82bb0cfa005434d800107e20fac3aa814505020b642cd86c2802b210c00a802b0036014c02880130022010402184b70d5a05340c480b68057005401580990026005c25b86a7097211040e9409981be015402982e100a2062440080410086026200ac015005712c44214015808200040298043225a1d52000c015000220ac0208051008e011402a82571c0e00ac34940df8cb20c9c0e340018276005402980470082010c02b866f0b5e1c34719851b0f120ecc1e281b9047216cc25884b91e8e124c0008feb057a05d2000c05300ae124c0208d11008e010c4dd88fb11d623bc47a86230e96060c88883e50f7a35346dd80ad2446037c00042398e1a014c020804312ba23a448c836f0c463d1c7de87cd1e2a098424e41b98082011c71983c50b5e1e24337851b0e1a015402b81b91fee0acc2d985468373014c023804300ae258425884b9124a3d1c2498fed11fd04ee00a85bf0e1a0104023866f0a3638cc1e281b902762564489905311c104ee86586410c4e1f843ef878d0796199411c87e10f1a342439e813a84732394747891683730104023866f0b5e0704022805500ae3fdc2a385190c021a4201bcf050d42192c47a4015802a00dc33f81b90d81071e1398d4a8373005435681ad80a601440208043031229420bac9f111a63eec4824099861233f201bc015006e0264360892500a6014402b86ad0312060c25c849311fe11ec6d9409982ea1ad400a809882eb05d425b808482eb0054362403da31619041ca4037806e005401e86c4827f04e431f403d808e010435686ab13e2282401e84030fde238201ec05300a201040218189007900de4ac8015008e011435a89f112ba19c401b894307aa32242d58537113a06e449a864d0f4223ec3f087631f8a10bc0e386f9023b4afc4c640378d6a25742d28649008e01043868e3311c20f1450f8912802b00dc08e801514121aec4ac4015806e0474137801b1e0a1f7c1e587e10f1a135402980470082010c02a84a9095a070400a8955122e23fc71983b30afe45e409c814111863f541758175110900567768505002a015435d887f05aa3f6c49885970359047602a826f0a0a006c02b85bf0a9200dc78287e31eda1f84324867109aa014c0238041095212b40e0813f122623ec4ac84331dda26341758239126a161428e85170c66) (ReplayFast.packedGroup 6 0xa840a891dc80cf04bc0a88490808309b4029867d00e60544020806701b60204010807700da110203bc04100a609b433e8073000205440338081004207fc03b8ecb21de04bc095808b014238ca045c12f23b615ca040c0db008e09b400081ff00ee3b2c877867d00e6054409788210bfa38ca03bc26d0cfa01cc0a888211101019e13681ff06162204062816880a70004028404184da010450c87b904da0a840ff929b05d1010613682a500820c2c10682b102c50106000804100a3137c3e288a6808309b4020867d00e60542020c26d05420a940ff804123c23a34158816c8083000426f88368003005c000804100da1292025c41d002e0eac3604041883a12ea00bc0170d4e005c32c860f04da00ac025804101b61abc1f78ecb230615fc10980671296008c1a98a4718920a52020c0170cb209b41509293008200ac2e0404b802e1964020826d0b5a00ac33e830b0ade019c4a58297075a02bc94980c302c5010600b865904da102c0a780f30616446c8968067060e15bc0d6894b011622c406f40178cfa01cc136812b00da00ac33e807304da04ac43c8001002e15bc2c885d50bb2174c185922901ce1104010804b00d20104057404b835e0e32020c26d03f601a4384828a802f0004039867d0096005c0938226802f012c015841d10ee0fcc20f841b07d60a6400b821300ce031c02086ad14a101062d680410bc9012e33e807304da04ac4528001087e03741a8801700ce286404091d30962012c183867b047d012e181814f0481000625c8000804b09b4039829f082a0332000c41f009609b40008053004a014414f838d250e080c65840518002014c012805100960fcc76583330a7609b4039807709fa08dc0ff821c80a709b4028830b009619f40fb80d1043a069c02940d18cfa07dc136830b1d960984066c19d00a7051c02940258cfa01440cc826d1d9614ec199814507e609c40f880d10719000633e805104da0c2c025841d05021b0420d804303e2009407281a70001014603980a3041a0ccc028408b80d60eb41d290871d9a0a7a028c213042241e40a18023009609b4029857f0ade19f41cf807302ae0d4c20f804300a208143a1829e80d3053c034810e804b036c012806983f60a82033c26d019a07fc4404051808606ac102837c809709b4039804b00a2196c109821101460834045806100ce01a483c82a317be35544a5800702860632034c04b041a01cc05183328097022c030806904da01cc33e8ecb061603bc082810d06660a6432f826100961d040cc8a631d850436136806900c204140fa80ef06663b2a082c26d06163b2c0828123087d03be136808b00ce19f4746838d01a216c41f9823707d60662068ce8d1d96088c0ca8ead14c606ba045c26d054604b415281270262018403482990baa176c2f085cd021a09f433e82ed0832107485a86c11d5a19fc115816303620834181808106f603bc045845901a20ce46a140ef8116116407786f30e660c620d8c67d1d9606c415c42a381e610fa0fac299114107c60fa81f1053d07fe0ff835885330b7416f8042852b14fc1c6428f861e417a146c75f0ec639ac5844285971a00145d642718ace219a12fc4371c0d005e33c8016849b097c59b400f801e2ce2067c6710c9a033a125c4011e5108b623d828e844b188c3f087df0f1a1b3c835872e841f0c8c4018e3a840b106452341fda292291c2f541e99076275205fc3fd017d028623380a083c7189437040818afa02020dfc6270f09066e194819a834319cc2ab40bf817e08920c7ce1b1c82198c72241378c020b0a08dcddf1abe0ab470c40a1874202847f240fb8ed23d82059c1fd09f6480c75f40a18cb61242045c7071a3501c60e9824d065d0016277800f00e21654002842307764a8489c8d031c6646e400d84230b2a0eec71985af1f163b6c14d8a1504960ea430590a081131aec07d4005892e13bc0078071083216bc1dd8595011219dc07d81d520c61ca46818e3305ce0a9c002822d0bce0f641d491850a8e47a4120408989de003c0388089083216bc0df84310116050484e87770fae0b8412e8348811706fc2ca84ef08860f3458e8b0b14be2314464858b0d06060c3ea87d91e821f3c7b686d3090611fc1a085bf047a02e42f38f5b0a360684925408988320eec2ca867d03c60754044872905cd022620c85951a063ca2038c07115760d7a038c0710112003c2cd831f0f0e006c4314089811226e2038c089137226440388a0d1422284c2948b4b05f501c650686bd086213bc339808b064a1504730852900e1022e271808b17820a8c570408b89c641dc3e989a505322842044c00f0112022c4c88a1315be097418886770b360eec2de8145040a0bda045c991141a4ba418882ed086213bc27186731422211c29492f31112022c4bc864313ea281c00d8f271cc6381c1d19212811704dc39b834481130bb414a84ef0886162c95c407182a62ee2007c9cb001e26e4107818e801f272c050818f00e20a34007407189c64a3c22b84c90ee61d8c0448450801f063c050883d1082003c509831f09de04e488d81b31bb20d6c218858d076a18cc271807107a61d443b184510896022614285090cc22842038c139107a21040078a13063e0d6c2c683b5011201c41e887510ec64ab4228407180e2068431983990166022c37286db0236)))) (q (q (q (ReplayFast.packedGroup 6 0x8d41f983fb1046011c0118e77009a0d4a00cc89105c60b246f3400f805e000e258802500523bbc00180e500cd000e0148025012e033c5378e3b0d2a180434b856d0ace3bbc00780190b4e022c7df836b2292144426f806b22463f8c12f810902a6000c50040198052009404b8eef0032056c0c38095003a0da42678716803300a400780cf004a137c00c910b018a02ba00cc0251dde00642e040298052009400780dd09be11d403380cf01ae01e432086a10fc21e34739902512fd01e6007802501ba137c04b80291f7e019c03c85a701c901e6067800f004a037426f80891db200a404b8159185201e48598a090f1620a203cc6770b2603a494c80c500f216c41274089801e009406e808909bd00a6012800f01ba137c0148089895a207a014c025001e037426f82890126025c014808904ad00a606e8029004a003c26f828902b20c7c06b809701d242cc0734029812e022418f830f00ce033c04b802900ce1904012800f01ba137c23a831f061e033c06b90cb0fc21e346bb8e7314b503760af889f01b9039e5048283028226d206ec06701ba0396256800881bb057c033800f01ae025c01280dd0b2603042d340dd85ae40bc5044067819e019c06b400f81ae033c0078067800a0372007c02501ae003c18f878714de039432090250c82033c04b897f0212019c4e240e594120b5c4e3400f883a033c012809701ae105c523800f01ce393a007c401001e03945048ae9146e299a073c35b02110396007824d162a271a06bc4a9012e009454180d7063e1e1c53789e501ca29dc540897f10ea29ea072c10913d20b5421a89e281af12a44d584a913ca12a40128a83012e04244f480d714de0c3c0df859301ce190451b80e501de1ef43dd8e87146503be0f1866514f2146c8a840e58952009454189e9146e11e42568a6c81af27a408489e501ae0392074c5930d8d039e20e84a913c610042548097021227a458a89e4803304bc00c40e5850a29ec11c8a0881bb025c08440cf804a2a0a060ca1706d648340fe4097804a3fda043c2510592381a03ec25102e9009600d808700fa009418f89b4810f025c0128086812f01f41878d7680fb009435d8a09029220542d084bd01820f3495f80ff131a06fc303882d1062042427180dd062226d482389e50d4610c43f187e7019e3db43cd86d3134201f42e385c90a5614b40bf8343050e025c27b40dd8d76052408484e30182009407f860714124afc0df898d0ce2037407289b500fa411c4d089e51e16193412d8be281cb142c6bb89d7094e279206ec0c1004a1aec50492bf131a052440a85a12386268406e85c7203e1e8a06eca090a36000c79382511be9030635d80251412271c16b80878952279203ec7b11d1a26d2012c07d0d7603040a486410ef6042404389b3004a25cc39587e101ce262c2ae91f504da159c2c187450a361c9406e80e481cf190403e86bb0182021c01289730e561f843c6814905aa3f2c28d8725216a49a2012c9b3029204243208e8d133e00944c580e70a363f2c3dd8e6b0f41039e207825b05a643fc50086250c8219c4391878d0df213cc31c909108aa37ea012c9b31d1a267c0a4810905a643fc50085b7041a085431288270c82157418e826d004a160c09c89d50f4203f48f790730fc20cf408f818108fa1c8c2988fd8810f1aec03e808681af0884014407d81820524084807d01ae0884073802880fb03040a4810900e603fc8c591290fc601f47b6838081830c84187877b063e03a406082e3065e03bc4be899305aa19043388f0b04b61f84629911881df0c7c07480c1056a28dc4bd40e98d76021c4d940c1863e0c3c01480e923161f8c3ef87e70e1e3a1c36980c112fa11ac4b140c1a3161f843c6864105aa18a47e5822f0a36090c77280c112cd03a6187864123161f8438c878d01d20b543148fcb1c9a146c7728f27033e4b1c4d840e992fa35dc25489828053042440a86250a5200a48c59129162a28f421a87e30fbe091c12282d51eda3a1c4be87f709ea048438282090346064417840e7a3161f9c36987e10f1a1f8c3cb8f6d0c8218942c2852922522c5451e80e91f9613d411e8247072e07942c383f720fa262206bc10b0869009632d81d301ae0092072c33323e9037632e851301ae098204bc3552501019e13f8ee6805f04244f282d5062227740c182f5012e0cfc4b689e90e761e347ed89e1005e26640dc806681973d64350400d801a1afa021c3ad0196010a058c1e91c0d021e3bd82b501ba1afc4cf8073010e1904072830f029203fc34c80b1138a159c24290251402278c32e80d703da14cc07389d481cb1dec15a899f0d7e021c06e8d7701ca3bb40838321257e159c5bc8b27090a2e0432e80d7095a14cc5a680e7859a0952072c77b0d7e0374776877b056a267c06e81ed0d7e021c32085670b36165c4e289d5021212143508a0115ca1f8206ec77b0d7e021c51b898a81b70c4c31186750aa23a948e240cd859a0c3c19b885e81870c6c0a780c2818f16ec77140c384da102a050d09117e6419a048c4290135022e1f091d8810334243138641034210c429782590e620b34150875f198501de8a58f530bc901b65b580910ede3ec2033c6550cf20cac73181cf1e4e49641608137256605bc8f64053853e080c1c6404180a60104429826d000217ac039867d00ce) (ReplayFast.packedGroup 6 0x5e0018017134a00bc4cc89a30f062682017c0590952266a00bc0591336005c2558998802f000c00b899313460c4c4d092b71009005e001805913361dec4d1802f002e011c033831712f6030c0204017800600bc2d6805913361dec4d180472236019c18b897b008209b47ea8017030a061c088814b08ba014a033c05913361dec71d404780b2266c3bd831b12f626841718384805f019c02c899b0ef6267c02390dd005d011e001813900b2266c25589990ef6268c4cb849b0eee1f5c023828f09c1019e02c84af1335016602c804d0966266400189a30fba1dfc25e88c113410166033899900b24b0a033c003134a268c03387cd0fba44843ef854d0d45019e735855a80b3000c02c89a50c961fec3ff89a30c5a11dc816901b09821a8411289a080b3000c4d2808f134501364cb8059133e013423b900280b3016425b899880b3265c03380591329019e00189a31f76268202cc9971342000c4d1847b045a02344bd802b1325013600190771345011e2df802f0063000c023402f933e01f44b240138006083a008c003176e21a44d8400f839609d2005c0030d860782002c25102d5000e00584b9000a016400189cd139e00444ea800f13024afc4dd801313ad003e002800e8023001400586b5090e2604007c00f13ad002e00280030016273c02c89cd005e275c00780311301002e00188a7009a00bc005805f0eee000c21885ef0ab612643ef85631d0e1fcc033898d12fe166c008406780064afc1908081138d002e026802f0006002c4da800f12fa00c61908080801700bc026831f086217bc005865f154a09cc004805f0c6e1ddc3688499076600c44e3806720c6310420c8d03023100c600188c0801700bc02685ef00da0c7c01880ff0c12002a036c31f00064afc04085ef138d01360178059000627740dd89e48063265410b897e805f00bc03c8990805f01644f4800313ea10c495f89cb1f5e3c543be88c1142100a632690bc8023189c68484310c821cc4008875f08020314012401984a202c2009c4030f51002e2e581392075002609f8054800b0064004800b002600c40148005005e003c22990fb1ea2271a017c6b5001e1e1c777830f015626d2002c02904fa00140054029801e00a4508800f0d6a042431b8fb3138d00a6007827d00160f340848a1124420c7c01489b50c6a280c12e802e80630064004800b009a3ec478a877d00620f3400187a51e25013600c8009002600c4026800f00162d1c0458bb0809b003c31b804d000608a45a3404d801e002c2298a09080601b2018c01908a6000c23b848b1cbe1ab471e40138062263400c8009001600c40268013064201dc4528a0904de271a03bc45300b2000c25d403180260064004800b08f600c403b8fc7079d01de229800300320024009848b006211ec005843300b202245358a67010a16b43d3859308f619143b1878d0bf6136477d8a6500ee13c46ed40898032002423d8fc7001500c623d84530b7e0164001848b1cbe021436240138032166c0098637023a11ec38d87a6802704242cd80190012002c2198089023a191423d862500620abc3e187bd0f760d543cd87610eb62f9422d8389068e004c1ba87490dda038c70140138496004a045d2bf0009022695f898d257e0064004800b000a11ec95f845301121ad44c5408980061712005c0590112002c95f8983257e02d2005c08900b2002c045809700b2279400186c500b2021204bc05900061ad41d58a808117022422980590006025c05b80c70b26121c0608a7714c2022c24580a4818f114c02c80870f6e2a0c4c682e3112211ec4128e26816f022405b400b84fa002a04bc05913d102260448ff700b202140078059020e2a02044c05913c9002600c8059012e031c066808900124bdc57e40098c6e26340048fb30866192c34d80030d8a18d4398875f1712418a004c45300120aec7d84089819a031c2298088819b031c04b86370b2e00643258059001e432c3f087630f1a0bcc4c140c7820e025e04b80030761025e00c8097131a11ec3259014812f0064325845308ee10bc31a80970012166c05b80110e6210043af8565018b0d5479440b784fa02d602c800a812f09f43258059204a002a04ac85f251a033419d8df0811701640018d0903cd02264c683110a16275a014c6370b2e00a202cc4b700b101e60078a1080cf000c12887b10d8a381a02cc4b3016e016400789d714220afc4da4059803212cc00183ab130226440c19042809b01cc4c640478b7e0032017c4e515b500b613982bc80530e4c2878b54804b342479740198006229a007c003114e09f40018183001e01647ee8dbf00063422007c18305aa09f40018d09000607746d3400b801e26ac005800313ca0b540fc400b8006229c00589e90cb20c9c5668273063e053455292292306051c0a182c904a2065c00c91232472009403d82c4804b17b4080839c80330f0c76880b480170b8c448820700161ab435883290f0e021c2c98a171c4604241ad89bc8017000c1718891063e19dc40d91830f3e1a9c355800b251a150c1289291143208340a381431dfe182401180ff1e7612e40238145003218c4100925b005a046c8868109133e1fc43a6401983820dfc0cd400b863e1e7c35586a7230606cc40d800305c605f48f48fe300324a4450c820d018e051c0a1800b0c3a)) (q (ReplayFast.packedGroup 6 0x108c4f283c10c821a743f0878d0046095439e82cd05aa146c4c1831b0121012e01c801b13d2010402580558f9a39ac78d8022809700e400d89e90c5a1bd400b82ab1026205c02080011e02220c07c8683137a278c2aa85830a9a108c34f89e507821eec3208a3701b61a744c1825904d2099c3f087df00e61dac74387d1027204f402589cd156641fc5788ac701c6278406c86ea809701cc0258055088e13540b3816901e2024c09d809a80ab0d84320805502ba037c0d5816280ab03b402a8c6102d5015604981610276040c04d404b9c76012c84d846504760542025c423030e06140af91070295006e01c80410d12006c0008a11214a38ec3e987cd0f1a3aac4dc831b13220b5478e4041807201044fa868913b9010601c81830002010440b881313d2045485c8685214a120c23f86d10f9a1f642628e6b0da6429c19f834103d640ca020c00102de1f7c0c190a522ea1f3478a8e710ab21a8c50840398962002201bd20f007205ea004c0090002229c0b7877f038e3d92004c4b7001200dc0068040806f12c44f28d09006e26ac311903d13b900de02589e5096227740c1802b006e26f2025c9e5096227740c1800113060b5419f80010e721b3c86d40418f6e021a004c0170012260c4f2804109622772020c2cf00021f1a004c017001226ac15a89e48013000418d8e3b13ca1dec4ee800105a600347c3802b0e72140c4de4001801212c40ac804100122794000801713d22e64011c4ad139900060ac804106ba0c3c0698001001a012c4f489e50c4609b40398e8d12da28d43f087df0ec61e3436780231faa15fc05189cd1ff603ac4de83551779008e0ac80d3008227a44f2830f1d1a25b451a87e10f1a190431180550046199a02ac15901a601044f489e506ba0c3c746896d146a1f7c3678001001a0b3417f8ffb02aa31044de402382b201044f280d313d20d741878e8d12da146c0a18147146a1f7c367807b13c243fc084809b117900060ac804113ca034c4f486410c460d741368009061e015400080590186061c746802312da3f5451a814f00d21f8421f824f0f1a0b3473d85ea80ab0564069804113d22794311830f13c6021c7468b31002d010600486890082028402a82fa81870164061909881431a24020812280ab1a240208a110c46034c187805506be3a3400b8479014101560378fb9139501062588009914e00240ac818320a6279401bd06b0fae1b4415b4009801205644de89bf209a271a004c0d302ea0564004804d00562a8407e800d026e001404380171c0e191c1698fd30ecd008e00080d48013229c069867d02ea056408684bb008207dc216865f04da01cc187802313ca00245084023821a034c0ba826d00e6056433e830f0976114c02082a90cbe07dc05180d100aa10e421d819f028e008c0c581a9032a042401b8de310ca14c428f81c30e161d3c1bb81571ca901061879099018601046e380f5255e0b920bac159062e263408f904d13050566069830f010503d63d78dc681a70c4c06989b301ea26e408acad720ed034e07a83131372034c4d484b3136a42a40ac40d3862603d44dc8d51135604544d6864b0c5a43b403989b501a6269c3b28355051a1362069cffb11461f4c0698108822b03d418989b9056643ca07ac313096226b40c180f5134e3fec0bf87d7022a26a207ac1750b2a0c4c25889ad030643b4039830f0c5a05fc4d48fd721aa26ac3c0877f077e1d8c3b586cf0aca41b43408355002e212c5de9181088e03d20bfc313096226b40c184b502b245d4879417582ea0c4c4d94175862605d418990770fae1b440c190d5097226a20bac4b11359056e0ad815f10e502b6056817881d711e40e2842f01d6113a0b7c3cb0d9e128a088c61d04f61a1c01140fd801a436206ac1d904a60442026c4b1114e035407e8477009903f635386af1c81035632b848a80b30c6c020404d809a12c432b89ce809b195c04480590cae01340e6865901aa180407e8f870e761ce436786831106160c4eb8c75130103f618b898080b3196402c404d8cb2195432b804d132d00660068018809b0c6c02686a71c750136550831b03ae060c25e804d05a605d40b780fd23d2416c6ee4175954225aa0b7c1bd13a503f607e8d8c809b01344eb40fd8d523642026c30f01c2060c02680fd0d5e42540618d4282d701cc3678f93110639e413b91eb137a176c763416380e6016c92991ea8233046418a4159862626aa0a9c32f03de0cca0a6c9ad0626011a001c00306690526001838e828b000c446413f8006218209bc00307b904b600187708257000c203412780063cca091c0031e4904860018d7c823f000c5cd411d8006497a08dc0030ddd04660018faa821f000c352410d80061b02085c0031551041e0018ac2820b000c55c4101800628b207fc003141d03be0018b1a81d3000c57a40e780062972072c003171d03760018afe81af000c5a840cf80062e12066c003176d031e0018adc818b000c50940c1800620e205bc003106902d600183228163000c54f40a5800629fa04bc003131d023e0018a68811b000c4e4408b800625da044c00313b1021600189b68103000c502407d8006282a03cc00316f901de00183e280db09ec01140678006200a006c0030019014e88791d310e5011e00189f2805f000c4f3401780b2266c00b84ad132d) (ReplayFast.packedGroup 6 0xe9c04c80270b4e30a49048d548043169c0134015820e048401480a48017039c6bb80a4800b0014005801b002a005c01080ff0076025c9698031005d00ee1698f0b0fc21e3439182650c7218a4705803b011100c600d80ff000a005400b8f0b0fc21dac0188b0d011100ee0db8e4d0a36327c0404031803603fc0028015002e3c2c3f286d1095a25ba010c01b0041005600d800b002a2dc401040158036002c0028097006203fc08c82d50c520c9480c85210101002e00d80150952002c01b803e8017001434d8357002609f400a82a903da002c01d8183008d00ee2d086a30fce1b4c3f0876b06820cfc1238245018202dc02380890c9611dc2178e9f0a9e131c1c586dd0b861c9c01e82da801700142d0869b06ae004c00a81ed0d461f843c6876b001600fc0a6811b0c963a7c1b68e630102109c07f4015800a00fc2d0801b018202dc01782d71aee050421886a32156172c24f83b70fc61f7c3f2855307721e6c08b86ff0bf2099c13486cb0dd21d6400a824704860ce404e8178802b00542ff8561030202b2002c03b0082001401fc01b010900ee020803f0552006c01bc017056a03fa013c01b01190086018811880030004017400d801a00240338c3d0042051c0a192051fc206940318027006e00c40228333007601ec07880d3036a015a022c00d00423f84885920500ce002400c8094807700348dc8021006e00c407581390012020c000804501020004017808d076a00ea022c001018900ee78287df079612740174037801a00847f0910b240a019c0048019015d009e00680211fc2442c9028067001200641818094804300348dc8067001205a400cd17b205601fc131400d8012019c74682e300fa01a4006811f021a136a006cc3d00ce00247468069001a00642568f0e80330fcc10a80671d1a01a41068019060a08c461e800905c601f40068193008a017401b803b10fa08cc03a84cd0042009a02ec0e318510086033820d00320c141188c3d00123a341718069001a064c022803b10fa0084119806b01720172035c075099a044c25e81b5229601ac0ed80f506ca0fec6148793006e0a4c05987ec80eb028c03680b9229501160338e8d05c601a401880ae8077019c1068019060a30f40048e8d05c601f4034800d032608c40a18215008a30a41f9813f006e133401383391b31009e0898d8b1b2600ec65e8da31b4a077c01381d08033019c61e80091d1a0b8c03e8069001a051c30e8301003202ec0338c3d1d1a0b8c034820d00ea04fc04a80d5017d04fe1f9838309bd02ee0188e1a80eb02ec61483fb04361a1a006ce8d20763a140b48c29108a01d40064069827e13540338e8d00d104fe0338e8d00fa0b8c004810d1c550026258811f0012000407f809705f212e404440b39cfe10441cb83911c8d02ae059805a80df0434037408f855200fa041c30f0106019a020c01b018900fe25880098012000a012c2e300fa38aa001c8a70306005c0a98003000a00c425c87b70916008c6e1813f0082090c7f789668007229c0a9818300060504012803f062202aa01fc03f131900960a98003114e009425c8022804b05cc21681411f6a3d92001c8a702a6000c0b9842d004a0c9c25c80231eca409c3bf4025885a229c0778d091eca1e043bf8763079600947d7835501fa269a001c8a7000603bc073822d097203a2001c8a7096e060c19382730972008c047898d0c6a10c47b284ff0f021dfc09c876307960c3422580030ade15fc1aa80a907bd023e19384b904e6060c218803f1eca04e43c0877f061a1d8c3c683cb0ade00947d78355029e023c73a89ba82a712dc0174151a53205920a7c0a91e51052e0a884ba828b030c0f9407d8612005a026c04d00f900162df8004827f16fc871400b8b7e002a025c04b00f901062df8040808b011403e4099813201f209ecbbd00f904ee0a9807c80b3016403e41198b7e0462064c0c900f900ae015807c826f2bc403e412787f201f2091c85700f90476337807c822b15cc03e40a1814201f2088c85300f9040e427807c81fb418c03e409f813e01f207ccedb00f903d6093807c81e32e5c03e404f809e01f2076d29d00f903ae620807c81c7075403e40e19efa01f206dcf9500f903667cb807c81ab175c03e40d38ba201f2068c5af00f9030e2ca807c8173164403e40b1883e01f2054c41900f9029e20e807c814717a403e406f8bc601f2036c5eb00f901a617180a31c5501360378012803309e4036400d87f601a2002c04d001a12c403e82510232001402086230ece2dcc3e987d70f1a1b440e484b900310136006804c8147000408e40258c4e0092050c3bb0141014e02980e08143165414d407d803601f2026c04d1df9026621184df1b6a026204dd1b902d10246320864b13ad021e058814501cd011602281ee80d309e40884055899e4172025cf470bd501060068e06806f02a41f980a6804704fc453401b8002429400d84b70fae1b440118037030643544ed84b3003500de011801b096e27d4254801a80471f34735801b1e36008c25484b3139d008e3ec86d30fae1b443e686fb1cd61f4c3b1862d0002060c3428f4b214e3c4c19f8341090611fc35080b903d617dc1248ea30e2200dc291401b8072010400d89e900aa006c316804b135600e44f4804100023c044418683091226f42c1854d13c6))) (q (q (ReplayFast.packedGroup 5 0x5e00281891e8e02f406d8127004215ac2368469007d001e079813105fe00ac014826b02b6016c9608007003d005600291e901522cac021803501e60bfc721802b00b6312438b401189660104453809100464052005c0110016009c00b802e8023002c01380e5001b27bc007400b81fe006404b80050082190435087e10f1a004400581450032082c00a830f001a146c02e8093000a030c06884ad2272040c2af8a2f01f5005600280410c82082c28d82d5019608f4081400b800a010400c800b01ba039c077864105aa005435080cb0fc208f43c6820b0a36005c0818026802f40bc02040158032019a005c01900ce010400c800b008228dc18880411aee0392008c041003200540a48047002e1e843ef8e87002245040774011800a010402380170f421f843918639036e1e3412d82d11c16146c23c812b0e2a03b400840178082031c51b810a802b005c020802d003201f401b800f0fc21c64391878d0072039405281070002005408086410c52082c739825b0c720a4428d81b7088a327c32880ce8073003c3ef83cb1d1e009a016c017011600140a240178032025c07f801905c601f410a803318a618a40178017009212b40444019803600bc00d807300d209b418d800f0fbe0f2c84e802d027200ec84a90cf00a600e400c809a8073135407b400f80821e84007402da13a00b409c803880d300140208431094203bc32090250e62009c3af80a7077604f41aa84d9095a03a202ec00501d5003e0208f050d42429c86580cd0c9604b2001c003001d015e001806e8033000c00c40418006010202ac0030295011e0018086808b000c4f4403f800601c201ec003043d00ee00190988073000c81d40378006043a019c003066500ae001832e8053000c1984021800612ea004c10d0007023c01c84b1000600e425b802f004200cc00284b1005200ec39f80090056009c74787730ed600da004c02100fa00247c3403b80421db401bd06d0972275a019c021007212c401b80ef005338e482c896e804312c4453400f86620cbc05a800f035e016a00ec48b099a008440f848b000a029c00e80d1075e0e8408881150c2d0076248812f091600142588021003a0eec09d802901f900762488129025e122c00280a701a200cc01084a9003a30a43aa401d82ca007c0b682fd003900ce267848a8043122c2668e42803f0fa4010401d903e122c1d380331f7e0d8c06f8123003a007c0a840298052133400280f901560132018c627012200c40bb86688063001403e82d300e6041c08290011d1e04243b980b90e3500a601484cd091500a6002813500aa477424588210dee11c4248806d022a) (ReplayFast.packedGroup 3 0x4a3c0128dc7085a04e432f80c90bbe0b2c11f400d800a0132003c0110006397c01088a70306117c23080072212371a003c00501a2019403180610162027c009867d0142009c0038db7006605c400683c921de1e4408e84f90f390036002812300ed001e002832d23aa049a001c005000601644538007001a009c06180d90776060c60e803d1b6d001e00280110006016403988a701ca05240c1826b183a01542408dc2800705f4453800f0fca1b4400184010989000e00280110042001c00a80f302620bfc092813301a247a402b80b901fe0a740c780030cbe00aa00ac005225a012a003c011002a390c00b8125000d)) (q (ReplayFast.packedGroup 2 0xc23c873d004e00c428d8137019e12140708078800f000400d80410122002c0019025004d000e00084ad000a000402e80930776029c068804f003a061402840018012006c00180110082229c00380a501ca060c16a80011cd9001e0088021000e11d40018041114e060c00288a700be1ddc00680270432) (ReplayFast.packedGroup 0 0x42548001095a00040028007008a024435087e10f1a006c00580d701ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26628 : (runProg 6 (evenMask 217) (s26628,get4 s26628 0) p26628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h42 h46 h64 h78 h86 h96 h103 h106 h110 h111 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26628 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4132 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1015 68),(R (R Z5183 u22 22) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨(R u121 Z2930 121),(R Z7666 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4302 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1291,Z5396,Z1291,Z1291⟩,⟨(R u42 Z2254 42),(R (R (R Z6585 u31 31) u46 46) u110 110),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z529,Z4619,Z529,Z529⟩,⟨Z1485,Z5566,Z1485,Z1485⟩,⟨Z2609,Z6990,Z2609,Z2609⟩,Z3488⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5079 u22 22) u86 86),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1805,Z5828,Z1805,Z1805⟩,⟨(R u117 Z2752 117),(R Z7391 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4166 u22 22) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,(R Z5255 u124 124),Z1158,Z1158⟩,⟨Z2068,Z6358,Z2068,Z2068⟩,⟨Z2946,Z7710,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z323 103),Z4362,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1337,Z5423,Z1337,Z1337⟩,⟨(R Z2321 u47 47),(R (R Z6658 u46 46) u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u4 Z566 4),(R Z4662 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1545 78),Z5678,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2671,(R Z7106 u64 64),Z2671,Z2671⟩,Z3574⟩,⟨⟨Z879,(R (R (R Z5099 u22 22) u86 86) u124 124),Z879,Z879⟩,⟨(R u68 Z1853 68),(R Z5850 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),Z7436,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4187 u22 22) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1190 32),Z5309,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2131 u106 106),Z6442,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7790 u31 31) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4415,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1388,(R Z5485 u124 124),Z1388,Z1388⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6792 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u15 Z615 15),(R Z4698 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5702 u124 124),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2713 u124 124),Z7191,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3619⟩,⟨⟨Z940,(R (R Z5132 u22 22) u86 86),Z940,Z940⟩,⟨(R u117 Z1907 117),(R Z5872 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2865,Z7481,Z2865,Z2865⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4243 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),Z5355,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2220 111),(R (R Z6519 u46 46) u110 110),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3060,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3060,Z3060⟩⟩,⟨⟨(R u65 Z427 65),(R Z4504 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1441 u96 96),Z5508,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2507,(R Z6923 u31 31),Z2507,Z2507⟩,Z3359⟩,⟨⟨(R u78 Z695 78),Z4732,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1750,(R Z5808 u124 124),Z1750,Z1750⟩,⟨(R u53 Z2734 53),(R (R Z7264 u31 31) u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3708⟩,⟨⟨(R u4 Z978 4),(R (R Z5167 u22 22) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1972 u110 110),Z6126,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2905,(R (R Z7619 u46 46) u110 110),Z2905,Z2905⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4141 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z5187 u22 22) u86 86) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2051 u39 39),Z6302,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u121 Z2934 121),(R Z7687 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z228,Z4310,Z228,Z228⟩,⟨Z1300,Z5402,Z1300,Z1300⟩,⟨Z2275,(R (R Z6598 u31 31) u64 64),Z2275,Z2275⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z544 u79 79),Z4628,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1497,Z5570,Z1497,Z1497⟩,⟨Z2634,(R (R (R Z7005 u31 31) u46 46) u110 110),Z2634,Z2634⟩,Z3505⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5083 u22 22) u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1822 4),(R Z5832 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),Z7401,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4174 u22 22) u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1164,Z5285,Z1164,Z1164⟩,⟨Z2076,Z6384,Z2076,Z2076⟩,⟨(R u57 Z2950 57),(R (R Z7728 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4368,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨(R u111 (R u103 Z2429 103) 111),(R Z6685 u64 64),(R u111 (R u103 Z2429 103) 111),(R u111 (R u103 Z2429 103) 111)⟩,Z3244⟩,⟨⟨(R u68 Z581 68),Z4672,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,(R Z5684 u124 124),Z1594,Z1594⟩,⟨Z2677,Z7123,Z2677,Z2677⟩,Z3589⟩,⟨⟨Z899,(R (R Z5106 u22 22) u86 86),Z899,Z899⟩,⟨(R u68 Z1860 68),Z5856,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),Z7442,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4198,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1205 u22 22),Z5318,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u42 Z2151 42),Z6476,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3010 57),(R (R Z7808 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4419,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1392,Z5490,Z1392,Z1392⟩,⟨(R (R Z2480 u46 46) u64 64),Z6837,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3317⟩,⟨⟨(R u78 Z634 78),Z4704,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),Z5707,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2717 u124 124),Z7197,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3644⟩,⟨⟨Z952,(R (R Z5136 u22 22) u86 86),Z952,Z952⟩,⟨(R u117 Z1914 117),(R (R Z6014 u46 46) u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),(R Z7488 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4258,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1254 57),Z5361,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u111 Z2226 111),(R Z6534 u31 31),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R Z3075 u64 64)⟩,⟨⟨Z436,Z4512,Z436,Z436⟩,⟨(R (R Z1445 u96 96) u124 124),Z5528,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3385⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5061 u22 22) u86 86),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1763 u106 106),(R Z5814 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2738 117),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3716⟩,⟨⟨(R u4 Z986 4),(R (R Z5171 u22 22) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1976 u110 110),(R (R Z6154 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2909,Z7637,Z2909,Z2909⟩,(R (R Z3903 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4156 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5191 u22 22) u86 86) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2055 u39 39),Z6326,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2938 121),(R (R Z7693 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4346,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1311,Z5407,Z1311,Z1311⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6626 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u4 Z551 4),(R Z4638 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1501 32),Z5576,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2660,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2660,Z2660⟩,Z3547⟩,⟨⟨(R u1 Z819 1),(R (R Z5087 u22 22) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1831 4),(R Z5836 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2780 117),(R Z7422 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4179 u22 22) u86 86) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1172,Z5294,Z1172,Z1172⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6402,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7740 u31 31) u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1364 u31 31),Z5452,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u111 (R u103 Z2435 103) 111),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u111 (R u103 Z2435 103) 111),(R u111 (R u103 Z2435 103) 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u68 Z589 68),Z4680,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5691,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2681,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2681,Z2681⟩,Z3596⟩,⟨⟨Z914,(R (R Z5110 u22 22) u86 86),Z914,Z914⟩,⟨Z1865,(R Z5861 u124 124),Z1865,Z1865⟩,⟨(R u117 Z2836 117),(R Z7455 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4226,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5323,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6494,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z3014 57),(R (R Z7819 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4484,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1398,(R Z5496 u124 124),Z1398,Z1398⟩,⟨(R u111 Z2488 111),(R Z6892 u31 31),(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3337⟩,⟨⟨(R u78 Z680 78),Z4708,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1703 65),Z5794,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2723 53),(R (R Z7223 u46 46) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3674⟩,⟨⟨Z964,(R (R Z5159 u22 22) u86 86),Z964,Z964⟩,⟨(R Z1945 u46 46),Z6062,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2896,(R (R Z7508 u46 46) u110 110),Z2896,Z2896⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4282,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R Z5387 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z6550,Z2235,Z2235⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z472 78),Z4598,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1469 u31 31),Z5552,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2576,Z6939,Z2576,Z2576⟩,Z3417⟩,⟨⟨(R u15 Z707 15),(R (R Z5067 u22 22) u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1779,Z5819,Z1779,Z1779⟩,⟨(R u117 Z2742 117),Z7301,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3735⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5175 u22 22) u86 86) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u111 (R u103 Z2011 103) 111),Z6194,(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,⟨(R u57 Z2917 57),(R Z7643 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4124 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4160 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u31 31),Z5215,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2059 103),Z6342,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2942 121),(R (R (R Z7701 u31 31) u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4358 u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1328,Z5414,Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6638 u46 46) u110 110),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u4 Z560 4),Z4648,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5583,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2665,Z7072,Z2665,Z2665⟩,Z3566⟩,⟨⟨(R u65 Z849 65),(R (R Z5094 u22 22) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),Z5843,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),(R (R Z7430 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4183 u22 22) u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,(R Z5300 u124 124),Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),(R (R Z7764 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4410 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1373,Z5479,Z1373,Z1373⟩,⟨(R u111 (R u103 Z2444 103) 111),Z6734,(R u111 (R u103 Z2444 103) 111),(R u111 (R u103 Z2444 103) 111)⟩,Z3298⟩,⟨⟨Z599,Z4690,Z599,Z599⟩,⟨(R u32 Z1620 32),Z5697,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2696,Z7182,Z2696,Z2696⟩,Z3615⟩,⟨⟨Z924,(R (R Z5114 u22 22) u86 86),Z924,Z924⟩,⟨(R u53 Z1891 53),(R Z5867 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7467 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4236,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,Z5333,Z1235,Z1235⟩,⟨(R Z2210 u47 47),Z6514,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3038 121),(R (R Z7838 u46 46) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4497,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1413 32),Z5504,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2498,Z6911,Z2498,Z2498⟩,Z3352⟩,⟨⟨(R u78 Z686 78),(R Z4724 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u42 Z1726 42),Z5801,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2728 53),Z7246,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩,⟨⟨Z969,(R (R Z5163 u22 22) u86 86),Z969,Z969⟩,⟨Z1957,Z6102,Z1957,Z1957⟩,⟨Z2901,(R (R Z7527 u46 46) u110 110),Z2901,Z2901⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4294,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z5392,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2245 42),(R Z6566 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z500 15),(R Z4610 u124 124),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1473 u31 31),Z5559,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2600,(R Z6973 u31 31),Z2600,Z2600⟩,Z3430⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z5072 u22 22) u86 86),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1790 u39 39),Z5824,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2748 117),(R Z7342 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3741⟩,⟨⟨(R u68 Z1008 68),(R (R Z5179 u22 22) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u111 (R u103 Z2018 103) 111),Z6226,(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨(R u57 Z2922 57),(R (R (R Z7656 u31 31) u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4128 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4133 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5184 u22 22) u86 86) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2044,(R Z6292 u64 64),Z2044,Z2044⟩,⟨(R u121 Z2931 121),(R Z7681 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4306,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1293,Z5397,Z1293,Z1293⟩,⟨(R u42 Z2255 42),(R (R (R Z6586 u31 31) u46 46) u110 110),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R Z3180 u64 64)⟩,⟨⟨Z535,Z4620,Z535,Z535⟩,⟨Z1487,Z5567,Z1487,Z1487⟩,⟨Z2611,(R Z6991 u64 64),Z2611,Z2611⟩,Z3489⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5080 u22 22) u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u103 Z1808 103),(R Z5829 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2753,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2753,Z2753⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4168 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R Z5282 u124 124),Z1160,Z1160⟩,⟨Z2070,Z6362,Z2070,Z2070⟩,⟨(R u57 Z2947 57),(R Z7711 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4363,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1338,Z5424,Z1338,Z1338⟩,⟨(R u111 Z2334 111),(R Z6670 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u68 Z574 68),Z4666,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5679,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2672,Z7107,Z2672,Z2672⟩,Z3575⟩,⟨⟨(R Z885 u22 22),(R (R Z5100 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1854 68),(R Z5851 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2810 53),Z7438,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4188 u22 22) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1191 32),(R Z5310 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2138 42),(R Z6446 u64 64),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3001 57),(R (R (R (R Z7793 u31 31) u46 46) u64 64) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4416,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1389,Z5486,Z1389,Z1389⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6814 u46 46) u110 110),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u78 Z631 78),(R Z4700 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5704,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R Z2714 u124 124),(R Z7193 u31 31),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3620⟩,⟨⟨Z941,(R (R Z5133 u22 22) u86 86),Z941,Z941⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5954,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2878,(R Z7482 u64 64),Z2878,Z2878⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4250,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1250 57),Z5356,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2221 111),Z6526,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3072⟩,⟨⟨(R u65 Z428 65),Z4506,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5523,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6925,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3373⟩,⟨⟨(R u78 Z699 78),(R (R Z5057 u22 22) u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1760 u106 106),Z5810,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2735 53),(R (R Z7279 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3710⟩,⟨⟨(R u4 Z980 4),(R (R Z5168 u22 22) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,Z6130,Z1973,Z1973⟩,⟨Z2906,(R (R (R Z7629 u46 46) u64 64) u110 110),Z2906,Z2906⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4142 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R (R Z5188 u22 22) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2052 u39 39),Z6306,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2935 121),(R Z7688 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4311,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1302,Z5403,Z1302,Z1302⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6600 u31 31) u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R Z545 u79 79),Z4632,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1498,Z5571,Z1498,Z1498⟩,⟨Z2635,(R (R Z7023 u46 46) u110 110),Z2635,Z2635⟩,Z3506⟩,⟨⟨Z811,(R (R Z5084 u22 22) u86 86),Z811,Z811⟩,⟨(R u4 Z1825 4),Z5833,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),Z7412,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4176 u22 22) u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1165,(R Z5289 u124 124),Z1165,Z1165⟩,⟨Z2082,(R (R Z6386 u46 46) u110 110),Z2082,Z2082⟩,⟨(R u57 Z2951 57),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4376,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1343,Z5448,Z1343,Z1343⟩,⟨(R u111 Z2430 111),(R Z6686 u64 64),(R u111 Z2430 111),(R u111 Z2430 111)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u68 Z583 68),Z4674,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1597,Z5685,Z1597,Z1597⟩,⟨Z2678,(R (R Z7124 u46 46) u110 110),Z2678,Z2678⟩,Z3591⟩,⟨⟨Z905,(R (R Z5107 u22 22) u86 86),Z905,Z905⟩,⟨(R u68 Z1862 68),Z5858,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2833 117),(R Z7443 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4206,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1215,Z5319,Z1215,Z1215⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z6478 u46 46) u110 110),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z3011 57),(R Z7811 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4420,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨(R u111 Z2485 111),Z6858,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3321⟩,⟨⟨(R u78 Z635 78),Z4705,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1692 65),Z5789,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2718 u124 124),(R (R Z7198 u46 46) u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3647⟩,⟨⟨Z954,(R (R Z5137 u22 22) u86 86),Z954,Z954⟩,⟨(R u117 Z1917 117),Z6042,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2885 u64 64),Z7501,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4260,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1265 121),Z5362,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,Z6538,Z2230,Z2230⟩,Z3076⟩,⟨⟨Z440,Z4592,Z440,Z440⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5529 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6934,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3412⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5064 u22 22) u86 86),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1764 u106 106),(R Z5815 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2739 117),Z7296,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3719⟩,⟨⟨(R u4 Z987 4),(R (R Z5172 u22 22) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u111 (R u103 Z2005 103) 111),Z6162,(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨Z2910,(R (R Z7639 u46 46) u110 110),Z2910,Z2910⟩,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4157 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R (R Z5192 u22 22) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,Z6330,Z2056,Z2056⟩,⟨(R u121 Z2939 121),(R Z7696 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4354,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1313,Z5408,Z1313,Z1313⟩,⟨(R Z2293 u124 124),Z6632,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3206⟩,⟨⟨(R u4 Z554 4),(R Z4640 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1504 32),(R Z5578 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2661,(R Z7044 u31 31),Z2661,Z2661⟩,Z3550⟩,⟨⟨(R u1 Z825 1),(R (R Z5088 u22 22) u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1833 4),Z5837,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),Z7423,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4180 u22 22) u86 86) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1175,(R Z5295 u124 124),Z1175,Z1175⟩,⟨(R u57 Z2095 57),Z6406,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),(R Z7747 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4404,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1366 u31 31),Z5453,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u111 (R u103 Z2438 103) 111),(R Z6710 u64 64),(R u111 (R u103 Z2438 103) 111),(R u111 (R u103 Z2438 103) 111)⟩,Z3259⟩,⟨⟨(R u68 Z590 68),(R Z4682 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5693,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2691,Z7177,Z2691,Z2691⟩,Z3603⟩,⟨⟨(R Z915 u86 86),(R (R Z5111 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R u117 Z2843 117),(R Z7456 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4228,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5325,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2189,(R Z6497 u31 31),Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R Z7826 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4488,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1401 32),(R Z5500 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u111 Z2489 111),Z6906,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3339⟩,⟨⟨(R u78 Z681 78),Z4714,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1706,Z5795,Z1706,Z1706⟩,⟨(R u53 Z2724 53),(R Z7229 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3675⟩,⟨⟨Z966,(R (R Z5160 u22 22) u86 86),Z966,Z966⟩,⟨(R Z1949 u46 46),Z6078,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2897,(R Z7511 u64 64),Z2897,Z2897⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4286,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1274 121),Z5389,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,(R (R Z6554 u46 46) u110 110),Z2239,Z2239⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z478 78),Z4602,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1470 u31 31),(R Z5556 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2581,Z6940,Z2581,Z2581⟩,Z3418⟩,⟨⟨(R u15 Z710 15),(R (R Z5069 u22 22) u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1787 u39 39),Z5821,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2744 117),(R (R Z7303 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3737⟩,⟨⟨(R u68 Z1002 68),(R (R Z5176 u22 22) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u111 (R u103 Z2012 103) 111),Z6212,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R u57 Z2918 57),Z7646,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4125 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4162 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u31 31),(R Z5232 u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2062 103),(R Z6346 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2943 121),(R (R Z7704 u31 31) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4359 u124 124),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1331,(R Z5415 u124 124),Z1331,Z1331⟩,⟨(R (R Z2318 u46 46) u47 47),Z6646,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3211⟩,⟨⟨(R u4 Z561 4),Z4650,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1532 78),(R Z5584 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2666,(R Z7073 u31 31),Z2666,Z2666⟩,Z3568⟩,⟨⟨(R u65 Z851 65),(R (R Z5095 u22 22) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),Z5845,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R Z7433 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4184 u22 22) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1181,(R Z5304 u124 124),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z6430,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4412 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1374,Z5480,Z1374,Z1374⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6781,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3304⟩,⟨⟨(R u15 Z612 15),Z4692,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1623 32),Z5698,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2699,(R (R Z7184 u46 46) u110 110),Z2699,Z2699⟩,Z3616⟩,⟨⟨Z930,(R (R Z5129 u22 22) u86 86),Z930,Z930⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5868,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2847 117),(R Z7473 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4240,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),Z5336,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u47 47),Z6515,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3039 121),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4498,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1418,Z5505,Z1418,Z1418⟩,⟨Z2499,(R (R Z6913 u46 46) u110 110),Z2499,Z2499⟩,Z3353⟩,⟨⟨(R u78 Z689 78),(R Z4726 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u42 Z1729 42),Z5802,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2729 53),(R Z7248 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3692⟩,⟨⟨Z970,(R (R Z5164 u22 22) u86 86),Z970,Z970⟩,⟨Z1966,Z6110,Z1966,Z1966⟩,⟨Z2902,(R Z7560 u64 64),Z2902,Z2902⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4296,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),Z5393,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z6568 u64 64),Z2248,Z2248⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z506 15),(R Z4612 u124 124),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1475,Z5562,Z1475,Z1475⟩,⟨Z2602,(R Z6981 u64 64),Z2602,Z2602⟩,Z3460⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z5073 u22 22) u86 86),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u103 Z1796 103),(R Z5825 u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2749 117),(R Z7344 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3756⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5180 u22 22) u86 86) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u111 (R u103 Z2021 103) 111),(R Z6230 u64 64),(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨(R u57 Z2927 57),(R Z7658 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4129 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4134 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5185 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2045,Z6294,Z2045,Z2045⟩,⟨(R u121 Z2932 121),(R (R Z7683 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4308,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1296,Z5399,Z1296,Z1296⟩,⟨(R u42 Z2256 42),(R Z6594 u31 31),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z540 u79 79),Z4624,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1495,Z5568,Z1495,Z1495⟩,⟨Z2613,(R Z6992 u31 31),Z2613,Z2613⟩,Z3495⟩,⟨⟨(R u78 Z797 78),(R (R Z5081 u22 22) u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1815,Z5830,Z1815,Z1815⟩,⟨(R u53 Z2754 53),(R Z7397 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R (R Z4170 u22 22) u86 86),Z35,Z35⟩,⟨Z1161,Z5283,Z1161,Z1161⟩,⟨Z2072,Z6374,Z2072,Z2072⟩,⟨(R u57 Z2948 57),(R (R Z7723 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,Z4366,Z334,Z334⟩,⟨Z1339,Z5425,Z1339,Z1339⟩,⟨(R Z2346 u110 110),(R (R Z6674 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u68 Z577 68),Z4668,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1590,Z5680,Z1590,Z1590⟩,⟨Z2674,Z7108,Z2674,Z2674⟩,Z3577⟩,⟨⟨(R Z887 u22 22),(R (R Z5101 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1857 68),Z5852,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2817 53),Z7439,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4190,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1200 32),Z5312,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2140 42),(R Z6457 u31 31),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3002 57),(R (R Z7796 u31 31) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4417,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1390,Z5487,Z1390,Z1390⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6823,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5705 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2715,Z7195,Z2715,Z2715⟩,Z3641⟩,⟨⟨Z942,(R (R Z5134 u22 22) u86 86),Z942,Z942⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5990,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2880 u64 64),(R (R Z7484 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4252,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1251 57),Z5357,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u111 Z2222 111),(R Z6529 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z430 65),Z4508,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5525,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6926,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3375⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5058 u22 22) u86 86),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1761,(R Z5811 u124 124),Z1761,Z1761⟩,⟨(R u53 Z2736 53),(R Z7282 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3712⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5169 u22 22) u86 86) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1974 u110 110),Z6132,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2907,Z7633,Z2907,Z2907⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4143 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z5189 u22 22) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2053 u39 39),Z6318,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2936 121),Z7691,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4312,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1305,Z5404,Z1305,Z1305⟩,⟨(R Z2290 u106 106),Z6602,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3197⟩,⟨⟨Z546,Z4634,Z546,Z546⟩,⟨Z1499,Z5572,Z1499,Z1499⟩,⟨Z2639,(R Z7026 u64 64),Z2639,Z2639⟩,Z3539⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5085 u22 22) u86 86) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z5834,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z7414 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4177 u22 22) u86 86) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1167,Z5290,Z1167,Z1167⟩,⟨Z2083,(R (R Z6388 u46 46) u110 110),Z2083,Z2083⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7732 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4390,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,Z5450,Z1349,Z1349⟩,⟨(R u111 (R u103 Z2432 103) 111),(R (R Z6694 u46 46) u110 110),(R u111 (R u103 Z2432 103) 111),(R u111 (R u103 Z2432 103) 111)⟩,(R u111 Z3247 111)⟩,⟨⟨(R u68 Z586 68),Z4676,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1601 u96 96),Z5686,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2679,Z7126,Z2679,Z2679⟩,Z3593⟩,⟨⟨(R Z911 u86 86),(R (R Z5108 u22 22) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1863 68),Z5859,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2834 117),(R Z7444 u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4218,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1218,Z5320,Z1218,Z1218⟩,⟨(R (R u42 Z2159 42) u46 46),Z6486,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 Z3012 57),(R (R Z7813 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4478,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z5493,Z1394,Z1394⟩,⟨(R u111 Z2486 111),Z6861,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3325⟩,⟨⟨(R Z651 u79 79),Z4706,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),Z5792,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),(R Z7201 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3649⟩,⟨⟨Z958,(R (R Z5157 u22 22) u86 86),Z958,Z958⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨Z2893,Z7502,Z2893,Z2893⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4266,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),Z5382,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2232 111),Z6546,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u42 Z456 42),Z4594,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1447,Z5530,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6935,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3413⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5065 u22 22) u86 86),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R Z7298 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩,⟨⟨(R u4 Z989 4),(R (R Z5173 u22 22) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2007 103),(R Z6166 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2911,Z7641,Z2911,Z2911⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4158 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z5193,Z1129,Z1129⟩,⟨(R u103 Z2057 103),(R (R Z6334 u46 46) u110 110),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2940 121),(R Z7697 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4356,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1326,(R Z5409 u124 124),Z1326,Z1326⟩,⟨(R (R Z2294 u106 106) u124 124),Z6634,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u4 Z555 4),Z4642,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R Z5581 u124 124),Z1507,Z1507⟩,⟨Z2662,Z7068,Z2662,Z2662⟩,Z3563⟩,⟨⟨(R u65 Z840 65),(R (R Z5090 u22 22) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z5838,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2782 117),(R Z7425 u31 31),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4181 u22 22) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1177,Z5296,Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z6410,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7754,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4406,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1368,Z5474,Z1368,Z1368⟩,⟨(R u111 Z2439 111),Z6716,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3292⟩,⟨⟨(R u68 Z592 68),(R Z4684 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1617 32),Z5694,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2692,(R Z7179 u31 31),Z2692,Z2692⟩,Z3613⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5112 u22 22) u86 86) u124 124),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1879 53),Z5865,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7457 u31 31) u46 46) u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4230,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1233 u96 96),Z5326,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2193,(R Z6498 u31 31),Z2193,Z2193⟩,⟨(R u121 Z3036 121),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4494,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1407 32),Z5501,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u111 Z2490 111),(R Z6908 u31 31),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3341⟩,⟨⟨(R u78 Z683 78),Z4716,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,Z5798,Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R Z7239 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3677⟩,⟨⟨Z967,(R (R Z5161 u22 22) u86 86),Z967,Z967⟩,⟨Z1951,(R (R Z6086 u46 46) u110 110),Z1951,Z1951⟩,⟨Z2899,Z7520,Z2899,Z2899⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4288,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1276 121),Z5390,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z6556 u46 46) u110 110),Z2242,Z2242⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z490 u106 106),Z4604,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1471 u31 31),Z5557,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2582,(R (R Z6942 u46 46) u110 110),Z2582,Z2582⟩,Z3422⟩,⟨⟨(R u15 Z716 15),(R (R (R Z5070 u22 22) u86 86) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1788 u39 39),Z5822,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2745 117),(R Z7306 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3738⟩,⟨⟨(R u68 Z1004 68),(R (R Z5177 u22 22) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2013 103),Z6214,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2920 57),(R (R Z7648 u46 46) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4164 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1156,Z5234,Z1156,Z1156⟩,⟨(R u103 Z2064 103),(R Z6348 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2944 121),Z7707,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4360 u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1335,(R Z5416 u124 124),Z1335,Z1335⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6650 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z563 4),Z4656,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1533,Z5586,Z1533,Z1533⟩,⟨Z2667,(R Z7081 u64 64),Z2667,Z2667⟩,Z3570⟩,⟨⟨Z859,(R (R Z5096 u22 22) u86 86),Z859,Z859⟩,⟨(R u68 Z1848 68),Z5848,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z7434,Z2806,Z2806⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4185 u22 22) u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,(R Z5307 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6432,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R (R Z7787 u31 31) u46 46) u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4413,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1375,Z5481,Z1375,Z1375⟩,⟨Z2454,Z6782,Z2454,Z2454⟩,(R Z3311 u124 124)⟩,⟨⟨(R u15 Z613 15),Z4694,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5699 u124 124),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2704,(R Z7187 u64 64),Z2704,Z2704⟩,Z3617⟩,⟨⟨Z935,(R (R Z5130 u22 22) u86 86),Z935,Z935⟩,⟨(R u117 Z1903 117),(R Z5869 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7478 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4241 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),Z5338,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,(R (R Z6517 u46 46) u110 110),Z2213,Z2213⟩,⟨(R u121 Z3040 121),(R (R Z7844 u46 46) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4500,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1422,(R Z5506 u124 124),Z1422,Z1422⟩,⟨Z2500,(R Z6916 u64 64),Z2500,Z2500⟩,Z3355⟩,⟨⟨(R u78 Z690 78),(R Z4728 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1735,(R Z5804 u124 124),Z1735,Z1735⟩,⟨(R u53 Z2731 53),(R Z7259 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3696⟩,⟨⟨(R u4 Z973 4),(R (R Z5165 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨Z2903,(R (R Z7584 u46 46) u110 110),Z2903,Z2903⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4298,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,(R Z5394 u124 124),Z1288,Z1288⟩,⟨Z2250,(R Z6578 u31 31),Z2250,Z2250⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z512 15),Z4614,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1476,(R Z5563 u124 124),Z1476,Z1476⟩,⟨Z2607,(R Z6983 u31 31),Z2607,Z2607⟩,Z3462⟩,⟨⟨Z758,(R (R Z5074 u22 22) u86 86),Z758,Z758⟩,⟨(R u103 Z1802 103),Z5826,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2750 117),(R (R (R Z7366 u31 31) u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3758⟩,⟨⟨(R u68 Z1012 68),(R (R Z5181 u22 22) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u111 (R u103 Z2023 103) 111),(R Z6232 u64 64),(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨(R u57 Z2928 57),(R (R Z7659 u31 31) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4130 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4136 u22 22) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R (R Z5186 u22 22) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2050,Z6298,Z2050,Z2050⟩,⟨(R u121 Z2933 121),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z225,Z4309,Z225,Z225⟩,⟨Z1299,Z5401,Z1299,Z1299⟩,⟨(R u42 Z2258 42),(R (R Z6597 u31 31) u64 64),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z541 u79 79),Z4626,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1496,(R Z5569 u124 124),Z1496,Z1496⟩,⟨Z2623,(R Z7003 u31 31),Z2623,Z2623⟩,Z3498⟩,⟨⟨(R u78 Z799 78),(R (R Z5082 u22 22) u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1818,Z5831,Z1818,Z1818⟩,⟨(R u53 Z2755 53),Z7400,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4173 u22 22) u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1163,Z5284,Z1163,Z1163⟩,⟨Z2073,Z6382,Z2073,Z2073⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7726 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4367,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,(R Z5428 u124 124),Z1340,Z1340⟩,⟨(R u111 Z2428 111),Z6682,(R u111 Z2428 111),(R u111 Z2428 111)⟩,(R u111 Z3243 111)⟩,⟨⟨(R u68 Z580 68),Z4670,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1592,Z5683,Z1592,Z1592⟩,⟨Z2675,Z7120,Z2675,Z2675⟩,Z3585⟩,⟨⟨Z892,(R (R Z5103 u22 22) u86 86),Z892,Z892⟩,⟨(R u68 Z1859 68),Z5855,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R (R Z7440 u46 46) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4194,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1202 32),Z5313,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2145 42),Z6470,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3003 57),Z7798,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4418,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,Z5488,Z1391,Z1391⟩,⟨(R (R Z2479 u47 47) u64 64),Z6831,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u78 Z633 78),Z4703,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u1 Z1663 1),(R Z5706 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),Z7196,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3642⟩,⟨⟨Z948,(R (R (R Z5135 u22 22) u86 86) u124 124),Z948,Z948⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6006,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2881 u64 64),(R (R (R Z7485 u46 46) u64 64) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4254,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1253 57),Z5359,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2223,(R Z6530 u64 64),Z2223,Z2223⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z431 65),Z4510,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1444 u124 124),Z5526,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6928 u46 46) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3380⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5059 u22 22) u86 86),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1762 u106 106),Z5813,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2737 117),(R Z7286 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3713⟩,⟨⟨(R u4 Z984 4),(R (R Z5170 u22 22) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1975 u110 110),Z6142,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2908,(R Z7634 u31 31),Z2908,Z2908⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5190 u22 22) u86 86) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2054 u39 39),Z6322,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2937 121),Z7692,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4322,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1310,(R Z5405 u124 124),Z1310,Z1310⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6614 u46 46) u110 110),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3199⟩,⟨⟨(R u4 Z548 4),Z4636,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,(R Z5574 u124 124),Z1500,Z1500⟩,⟨Z2648,(R Z7030 u64 64),Z2648,Z2648⟩,Z3540⟩,⟨⟨(R u1 Z817 1),(R (R Z5086 u22 22) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1828 4),(R Z5835 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R (R Z7419 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4178 u22 22) u86 86) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1169,Z5292,Z1169,Z1169⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6394,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2953 57),(R (R (R Z7737 u31 31) u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4396,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1363 u31 31),(R Z5451 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u111 Z2433 111),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u68 Z587 68),Z4678,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5689,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2680,(R Z7127 u64 64),Z2680,Z2680⟩,Z3595⟩,⟨⟨(R Z913 u86 86),(R (R Z5109 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1864 68),(R Z5860 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7452 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4224,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5321,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u42 Z2160 42),(R Z6490 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z3013 57),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z387,Z4480,Z387,Z387⟩,⟨(R u32 Z1395 32),Z5494,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2487 111),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3331⟩,⟨⟨(R u78 Z679 78),Z4707,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1700 65),(R Z5793 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),Z7220,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3651⟩,⟨⟨Z961,(R (R Z5158 u22 22) u86 86),Z961,Z961⟩,⟨Z1937,Z6054,Z1937,Z1937⟩,⟨Z2895,(R Z7503 u31 31),Z2895,Z2895⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4268,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),Z5383,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2233 111),Z6548,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z461 u14 14),Z4596,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1464,Z5531,Z1464,Z1464⟩,⟨Z2560,(R Z6937 u31 31),Z2560,Z2560⟩,Z3415⟩,⟨⟨(R u15 Z706 15),(R (R Z5066 u22 22) u86 86),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1773,Z5817,Z1773,Z1773⟩,⟨(R u117 Z2741 117),Z7300,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3733⟩,⟨⟨(R u4 Z990 4),(R (R Z5174 u22 22) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u111 (R u103 Z2008 103) 111),Z6174,(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨(R u57 Z2914 57),(R Z7642 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4122 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4159 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1151 u31 31),Z5201,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2058 103),(R (R Z6336 u46 46) u110 110),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2941 121),(R Z7700 u31 31),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z281,(R Z4357 u124 124),Z281,Z281⟩,⟨Z1327,(R Z5412 u124 124),Z1327,Z1327⟩,⟨Z2295,Z6636,Z2295,Z2295⟩,(R Z3208 u110 110)⟩,⟨⟨(R u4 Z557 4),Z4644,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1513 32),Z5582,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2663,Z7071,Z2663,Z2663⟩,Z3564⟩,⟨⟨(R u65 Z843 65),(R (R Z5093 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z5839,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),Z7428,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3789⟩⟩,⟨⟨⟨Z88,(R (R Z4182 u22 22) u86 86),Z88,Z88⟩,⟨Z1178,Z5297,Z1178,Z1178⟩,⟨(R u121 Z2121 121),(R Z6414 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),(R Z7762 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4408,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1372,(R Z5478 u124 124),Z1372,Z1372⟩,⟨(R u111 (R u103 Z2441 103) 111),Z6719,(R u111 (R u103 Z2441 103) 111),(R u111 (R u103 Z2441 103) 111)⟩,Z3293⟩,⟨⟨Z595,Z4686,Z595,Z595⟩,⟨(R u32 Z1618 32),(R Z5695 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2693,Z7181,Z2693,Z2693⟩,Z3614⟩,⟨⟨Z917,(R (R Z5113 u22 22) u86 86),Z917,Z917⟩,⟨(R u53 Z1888 53),(R Z5866 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2845 117),(R (R Z7460 u31 31) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4234,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5328,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2198,Z6513,Z2198,Z2198⟩,⟨(R u121 Z3037 121),(R Z7836 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4496,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1412 32),(R Z5503 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2497,Z6910,Z2497,Z2497⟩,Z3351⟩,⟨⟨(R u78 Z684 78),(R Z4722 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u42 Z1720 42),Z5800,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2726 53),Z7243,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3690⟩,⟨⟨Z968,(R (R (R Z5162 u22 22) u86 86) u124 124),Z968,Z968⟩,⟨Z1954,(R Z6098 u64 64),Z1954,Z1954⟩,⟨Z2900,(R Z7521 u64 64),Z2900,Z2900⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4290,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1277 121),Z5391,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2243 42),Z6562,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z493,Z4608,Z493,Z493⟩,⟨Z1472,Z5558,Z1472,Z1472⟩,⟨Z2585,(R Z6945 u64 64),Z2585,Z2585⟩,Z3427⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z5071 u22 22) u86 86),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1789,Z5823,Z1789,Z1789⟩,⟨(R u117 Z2747 117),(R (R Z7328 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3739⟩,⟨⟨(R u68 Z1006 68),(R (R Z5178 u22 22) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u111 (R u103 Z2014 103) 111),(R (R Z6218 u46 46) u110 110),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨(R u57 Z2921 57),(R Z7651 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4127 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4165 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1157,Z5251,Z1157,Z1157⟩,⟨(R u103 Z2066 103),Z6350,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2945 121),(R (R Z7708 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4361,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1336,Z5417,Z1336,Z1336⟩,⟨(R Z2320 u46 46),Z6656,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u4 Z564 4),Z4660,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1536 78),Z5675,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2668,Z7083,Z2668,Z2668⟩,Z3572⟩,⟨⟨Z864,(R (R Z5098 u22 22) u86 86),Z864,Z864⟩,⟨(R u68 Z1851 68),Z5849,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),(R Z7435 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4186 u22 22) u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1187 32),Z5308,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2128 121),(R (R Z6434 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,(R Z7789 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z366 68),Z4414,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1384,Z5482,Z1384,Z1384⟩,⟨Z2472,Z6787,Z2472,Z2472⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u15 Z614 15),Z4696,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5701,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2705,Z7189,Z2705,Z2705⟩,Z3618⟩,⟨⟨Z938,(R (R Z5131 u22 22) u86 86),Z938,Z938⟩,⟨(R u117 Z1905 117),Z5871,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2859,(R (R Z7479 u46 46) u110 110),Z2859,Z2859⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4242 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1244 57),Z5339,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2216 111),(R (R Z6518 u46 46) u110 110),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3041 121),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4502 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1423,(R Z5507 u124 124),Z1423,Z1423⟩,⟨(R Z2506 u110 110),Z6921,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3357⟩,⟨⟨(R u78 Z692 78),Z4730,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1744,Z5805,Z1744,Z1744⟩,⟨(R u53 Z2732 53),(R (R (R Z7261 u31 31) u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3707⟩,⟨⟨(R u4 Z976 4),(R (R Z5166 u22 22) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1971 u110 110),Z6124,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2904,(R (R (R Z7601 u31 31) u46 46) u110 110),Z2904,Z2904⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4300,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1290,Z5395,Z1290,Z1290⟩,⟨(R u42 Z2253 42),(R Z6582 u31 31),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3158⟩,⟨⟨Z517,Z4616,Z517,Z517⟩,⟨Z1484,Z5564,Z1484,Z1484⟩,⟨Z2608,Z6984,Z2608,Z2608⟩,Z3465⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5076 u22 22) u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u103 Z1803 103),Z5827,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2751 117),(R Z7387 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3759⟩,⟨⟨(R u68 Z1013 68),(R (R Z5182 u22 22) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2026 103),(R (R Z6278 u46 46) u110 110),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2929 57),(R (R Z7663 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4131 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26628 ok26628)
