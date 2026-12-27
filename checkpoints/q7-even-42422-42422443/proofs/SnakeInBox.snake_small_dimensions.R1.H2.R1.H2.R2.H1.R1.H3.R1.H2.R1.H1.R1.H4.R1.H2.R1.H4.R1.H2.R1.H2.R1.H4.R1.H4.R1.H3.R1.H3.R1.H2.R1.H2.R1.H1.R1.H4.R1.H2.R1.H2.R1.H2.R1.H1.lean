import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s30614 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260777) (lf 140752254009424) (lf 90119)) (node (lf 56628540153895) (lf 1026940568519524396) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 1022425976594284558) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 8560226076996030562318) (lf 17114734831) (lf 17114734831))) (node (node (lf 1006739467) (lf 139647037456428) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 8412553067204515938358) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 1022408385884373028) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 7969876227838769135638) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 123154362794060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 8855446063959214129210) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 124809335308356) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106302) (lf 1153040262600785952) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990879889287708812) (lf 1135033558861054054) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1613893) (lf 9371981935014948159574) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 8191183108030599725068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211559) (lf 1153049059767681072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 1144046255204073516) (lf 3825541157) (lf 3825541157)) (node (lf 1080987069898621072) (lf 1130511268542185492) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347177) (lf 6051225691885624573972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731940491) (lf 1035926877187244039) (lf 9731940491) (lf 9731940491)) (node (lf 12550824099) (lf 8486466144289054965814) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905540248) (lf 1022418281623388198) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249001705) (lf 6051252716781923729434) (lf 17249001705) (lf 17249001705))) (node (node (lf 3825410071) (lf 131950455947348) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078618) (lf 1080981565829988428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179297) (lf 120960238706768) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227907) (lf 7674728330355460833316) (lf 3227907) (lf 3227907))) (node (node (lf 12819062935) (lf 1008905279020367916) (lf 12819062935) (lf 12819062935)) (node (lf 127008023044291) (lf 9372081016405773746266) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 1153043559793541132) (lf 15638241481) (lf 15638241481)) (node (lf 3260741) (lf 140752253812792) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 98965106622469) (lf 122887) (lf 122887)) (node (lf 3020251171) (lf 1026919677798481972) (lf 3020251171) (lf 3020251171)) (node (lf 12544308436063486623764) (lf 1022431474689376278) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974947) (lf 7969876226739257507860) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296319140) (lf 9372080996614564446262) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120410684874907) (lf 1022431476434206768) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153056760913395896) (lf 8191291202118238208026) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14563942553) (lf 1144031962022789206) (lf 14563942553) (lf 14563942553)) (node (lf 8523341883) (lf 1135039055815114828) (lf 8523341883) (lf 8523341883)) (node (lf 9445746397716005191840) (lf 127558584336488) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260685) (lf 7969849215037097885734) (lf 3260685) (lf 3260685))) (node (node (lf 6509830161) (lf 102260219002924) (lf 6509830161) (lf 6509830161)) (node (lf 7047159881) (lf 9372026979807314968678) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1153006176531857422) (lf 1941675) (lf 1941675)) (node (lf 3375445) (lf 999920076306759742) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1187975) (lf 117656804573228) (lf 1187975) (lf 1187975)) (node (lf 12819243179) (lf 8855446060660679245876) (lf 12819243179) (lf 12819243179)) (node (lf 122610110881991) (lf 140752723329050) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 1153009475603660822) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1008908580172857402) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1144016568389894202) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 1044959920468590648) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131228) (lf 1153018272367902752) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 1080987064797626464) (lf 14698111123) (lf 14698111123)) (node (lf 4228325409) (lf 1144046255204073556) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 7969660049559096819724) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 7969876242132420296752) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 139646433067052) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 1022431474018287628) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 8191183109130111352846) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 140752253911108) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 1044956074325377112) (lf 286731)) (node (lf 12282306727) (lf 1026943867054456876) (lf 12282306727) (lf 12282306727)) (node (lf 7584096337) (lf 124809334865934) (lf 7584096337) (lf 7584096337)) (node (lf 2089199) (lf 1153040261392826382) (lf 2089199) (lf 2089199))) (node (node (lf 9597722763) (lf 98965106819124) (lf 9597722763) (lf 9597722763)) (node (lf 131953274978448) (lf 100061195894838) (lf 131953274978448) (lf 131953274978448)) (node (lf 53332287348761) (lf 1022424878559035428) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 8191246163922941165590) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 138547391594572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 8855464078357723643962) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332689952801) (lf 140752723673156) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249067261) (lf 1153043561135718432) (lf 17249067261) (lf 17249067261))) (node (node (lf 120957017686156) (lf 1135039056419192944) (lf 120957017686156) (lf 120957017686156)) (node (lf 97926681115941660810297348) (lf 8412724223781565628506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227497) (lf 1153025967607234572) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408183) (lf 8191210153817619808312) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 8855256909476329340980) (lf 7046897705) (lf 7046897705)) (node (lf 6107603027) (lf 1022439171136667668) (lf 6107603027) (lf 6107603027)) (node (lf 141303419314385) (lf 7969714097152671875092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187983) (lf 1080962875676033076) (lf 1187983) (lf 1187983)) (node (lf 3557187605) (lf 8486484158687564480566) (lf 3557187605) (lf 3557187605)) (node (lf 12765696389844702937114) (lf 1022431475763118118) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577667257) (lf 6493992588950267789338) (lf 16577667257) (lf 16577667257))) (node (node (lf 5972893717) (lf 139647037456468) (lf 5972893717) (lf 5972893717)) (node (lf 483381) (lf 1080983764853276748) (lf 483381) (lf 483381)) (node (lf 123709890961617) (lf 1044959922079203408) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 1153035864822644772) (lf 3514795) (lf 3514795))) (node (node (lf 14966841499) (lf 1144013269854748716) (lf 14966841499) (lf 14966841499)) (node (lf 1035945575462789254) (lf 9298194964217533874272) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 8191020979543525720078) (lf 909421) (lf 909421)) (node (lf 3342663) (lf 990899682912272446) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171591) (lf 98964972404780) (lf 1171591) (lf 1171591)) (node (lf 1532075) (lf 963869282075836468) (lf 1532075) (lf 1532075)) (node (lf 52232775721031) (lf 1022439171270885398) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 1153035863748902932) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 1080963975187660854) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296204436) (lf 1008908577555447866) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224362949183415074970) (lf 1022439173015715888) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056315) (lf 8560262112390119358490) (lf 2056315) (lf 2056315))) (node (node (lf 1270046982567772170) (lf 1026940570734198874) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12819325111) (lf 1144031961552699476) (lf 12819325111) (lf 12819325111)) (node (lf 827491) (lf 1044959923018727518) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 7969930279830390702118) (lf 3211535) (lf 3211535))) (node (node (lf 1843361) (lf 1026922976333217836) (lf 1843361) (lf 1843361)) (node (lf 15638012103) (lf 1022398488668962828) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 8560009904213916385294) (lf 1958059) (lf 1958059)) (node (lf 3424599) (lf 1153043563148984382) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187973) (lf 123154362794028) (lf 1187973) (lf 1187973)) (node (lf 12819243151) (lf 9298185932829023305780) (lf 12819243151) (lf 12819243151)) (node (lf 135804250415255) (lf 1022418281220735008) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 7674593214670058078230) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8486466146488078221370) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604059) (lf 1022425979815510078) (lf 8523604059) (lf 8523604059)) (node (lf 1139548161054703836) (lf 7674701306558673305632) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 120409073868939) (lf 1144037459580928096) (lf 120409073868939) (lf 120409073868939)) (node (lf 401441) (lf 9298140915524447191126) (lf 401441) (lf 401441)) (node (lf 9003074083391570215076) (lf 1153009474932572172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195163) (lf 1153030368069730352) (lf 3195163) (lf 3195163))) (node (node (lf 88253503491431971867082756) (lf 125351037141036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12248998395249496195084) (lf 1022439170599796748) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315497005) (lf 1153025967741452302) (lf 7315497005) (lf 7315497005)) (node (lf 3440993) (lf 1153035867104346182) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 1044957174105440350) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 1144037459110920236) (lf 15503646887) (lf 15503646887)) (node (lf 62127843418129) (lf 140754333843470) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 1153043559927758862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403045515) (lf 963869285364187188) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 1135007169977614390) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 1022435873675477028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023639) (lf 8191291199919214952470) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 117656670355540) (lf 14429659287) (lf 14429659287)) (node (lf 12416639129) (lf 9298194943326812946490) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457250336) (lf 124809335324742) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249067233) (lf 7969786163542802956324) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966595739) (lf 1144046255808168048) (lf 14966595739) (lf 14966595739)) (node (lf 1026930679425286276) (lf 8486529214475047567450) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960214593576) (lf 1153030365653811212) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277113) (lf 990899682509619256) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3506557) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 8043618184630142189620) (lf 15637749927) (lf 15637749927)) (node (lf 14430134419) (lf 1022401787874983958) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 6493992585651732906004) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214731791) (lf 1144013269854748679) (lf 2214731791) (lf 2214731791)) (node (lf 3557072917) (lf 9298167919530025418806) (lf 3557072917) (lf 3557072917)) (node (lf 122610379350219) (lf 1044959919260631078) (lf 122610379350219) (lf 122610379350219)) (node (lf 16443580601) (lf 7969786158045244817434) (lf 16443580601) (lf 16443580601))) (node (node (lf 10268893333) (lf 1026938371710943318) (lf 10268893333) (lf 10268893333)) (node (lf 8389091381) (lf 1035951066443415628) (lf 8389091381) (lf 8389091381)) (node (lf 123709890896033) (lf 124809335472216) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 1153040262869221412) (lf 3211529) (lf 3211529))) (node (node (lf 14966841487) (lf 963870381587218476) (lf 14966841487) (lf 14966841487)) (node (lf 5436416071) (lf 9372081019704308629600) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 7231799294908138962958) (lf 909387) (lf 909387)) (node (lf 3457357) (lf 990900782423916606) (lf 3457357) (lf 3457357)))) (node (node (node (lf 139271) (lf 102263641554988) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 1144013269855010868) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470487) (lf 1022408385213284378) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056439) (lf 6051225692985136201750) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 102263507484730) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 1135009369000869946) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980353243) (lf 140749300523056) (lf 16980353243) (lf 16980353243)) (node (lf 1007675) (lf 6493992592248802672672) (lf 1007675) (lf 1007675))) (node (node (lf 1269899) (lf 1080983766396960858) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 1080987063388209236) (lf 1564855) (lf 1564855)) (node (lf 1892579) (lf 140754334580840) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 140752253665318) (lf 3195157) (lf 3195157))) (node (node (lf 15100813457) (lf 5637767212) (lf 15100813457) (lf 15100813457)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 7969741115451901263886) (lf 1663147) (lf 1663147)) (node (lf 3211609) (lf 7969930296323065118788) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1253521) (lf 126452897726508) (lf 1253521) (lf 1253521)) (node (lf 855780697633505422) (lf 9298239976024551850036) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 135804653068439) (lf 1022431475360464928) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852433461) (lf 7674674279463350894614) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 1135009369739460666) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8265123232001670463546) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321435) (lf 124809335259198) (lf 15101321435) (lf 15101321435)) (node (lf 14093884496544902398014) (lf 7674728328156437577760) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 10403094669) (lf 10403094669)) (node (lf 97322144410151951708749891) (lf 9298167937122211463254) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563297027211302) (lf 1153011673955860492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 1153035865627951152) (lf 3211553) (lf 3211553))) (node (node (lf 125906229436579) (lf 139646433132588) (lf 125906229436579) (lf 125906229436579)) (node (lf 6376005703) (lf 1022398488803180558) (lf 6376005703) (lf 6376005703)) (node (lf 1957999) (lf 8191237152325639897102) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 140752253927494) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1144039658134208556) (lf 3288670247) (lf 3288670247)) (node (lf 131956429430984) (lf 1022413882368851988) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419363561) (lf 7231799298206673846292) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887652990688889487364) (lf 1026919680013271092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170899) (lf 1035927976699134006) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 1044959919126413348) (lf 14564384969) (lf 14564384969)) (node (lf 17114783927) (lf 1153040261929697302) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 123154362794068) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 9372080998813587701818) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 140754334302278) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224686305) (lf 7674701308757696561188) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12819112079) (lf 837768490630152236) (lf 12819112079) (lf 12819112079)) (node (lf 6912925767) (lf 9298194960918998990938) (lf 6912925767) (lf 6912925767)) (node (lf 132506789404873) (lf 990910674673270796) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522881) (lf 8191291218610912624696) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 9297996781644673400884) (lf 12416589993) (lf 12416589993)) (node (lf 64327403610181) (lf 1022413882503069718) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818464106941382832) (lf 1153018271562596372) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288473613) (lf 100064618446902) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 9298194941127789690934) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733373595) (lf 1022421580829409328) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248755897) (lf 7674701303260138422298) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805780629) (lf 1080981567239487574) (lf 10805780629) (lf 10805780629)) (node (lf 1024045) (lf 1144039658134208588) (lf 1024045) (lf 1024045)) (node (lf 141302345441441) (lf 140752723837016) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326217) (lf 7674674288259443916838) (lf 3326217) (lf 3326217))) (node (node (lf 999903581619568782) (lf 1080963973643681836) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5973286981) (lf 9298240002412830916708) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 990874390923231246) (lf 1958125) (lf 1958125)) (node (lf 3457359) (lf 8191291221909447508030) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204817) (lf 9060319276) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 8265123228703135580212) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 1022435873004388378) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 7231844335302459260950) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 963872583764852794) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 1008908577555513402) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690034775) (lf 1022425979412856888) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056379) (lf 7231916398394055458848) (lf 2056379) (lf 2056379))) (node (node (lf 12550627467) (lf 1144034161180262490) (lf 12550627467) (lf 12550627467)) (node (lf 516153) (lf 1080990361923141716) (lf 516153) (lf 516153)) (node (lf 57731139018789) (lf 8190993956846249820172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 1153022671488221232) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 125351037075500) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1022421578413490188) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 8191147080333092323342) (lf 8389533805) (lf 8389533805)) (node (lf 3359067) (lf 990910678431367236) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646745) (lf 138547391594540) (lf 1646745) (lf 1646745)) (node (lf 1071961176731336846) (lf 837769591886659638) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9076798002144061571222) (lf 1022439171941974048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 7969849206241004863510) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 9060384844) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 9298140900131284402234) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612375) (lf 140754334236734) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887647) (lf 8191291205416773091360) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832378005) (lf 1135032459483644004) (lf 14832378005) (lf 14832378005)) (node (lf 13624729795) (lf 9298185951520720978006) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 990888684440387596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 999920075367235632) (lf 3227941) (lf 3227941))) (node (node (lf 8412526037914533249156) (lf 1080981565829988396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375923727) (lf 1022408384407977998) (lf 6375923727) (lf 6375923727)) (node (lf 8523735143) (lf 8560181040999756775438) (lf 8523735143) (lf 8523735143)) (node (lf 3506533) (lf 8191327260602071187536) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 8560289163674697580624) (lf 155655)) (node (lf 10846928731713944436742) (lf 1080983764853276716) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436448841) (lf 1022431474152505358) (lf 5436448841) (lf 5436448841)) (node (lf 1974511) (lf 1153035863346249742) (lf 1974511) (lf 1974511))) (node (node (lf 1812045835) (lf 819754097153851444) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 8486340043499488362550) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348821) (lf 1022413883442593828) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 8560172038198548529174) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 125353386082380) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 9298167921729048674362) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 138003474841668) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 999920074293493792) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120957017735316) (lf 1135033558995271782) (lf 120957017735316) (lf 120957017735316)) (node (lf 55531042086981) (lf 9298239994716249522262) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 7969849200743446724620) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 7674701319752812838968) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 1144052852273938476) (lf 7046766629) (lf 7046766629)) (node (lf 1080987069898621072) (lf 1022425976996937748) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347153) (lf 6493947549655459119124) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 79174300680324) (lf 1035926879402246196) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 8855401025763917086774) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1022421580158320678) (lf 1794139) (lf 1794139)) (node (lf 17249001689) (lf 7231844337501482516506) (lf 17249001689) (lf 17249001689))) (node (node (lf 5972893719) (lf 138547391594580) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998013082) (lf 1135024762163740748) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345490641) (lf 138003474939984) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260675) (lf 1153029267752779812) (lf 3260675) (lf 3260675))) (node (node (lf 14966546583) (lf 1026919677798285356) (lf 14966546583) (lf 14966546583)) (node (lf 963880284776317062) (lf 8855464099248444571744) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175145161) (lf 5534689832924518449166) (lf 16175145161) (lf 16175145161)) (node (lf 3342661) (lf 8560289150480558047288) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 100064618266629) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 1080962874132234292) (lf 3959791659) (lf 3959791659)) (node (lf 12544308434414017740820) (lf 1130517865746268182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 990899680093700116) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 1026920779524898870) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 102260219150394) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675210) (lf 936845487771353136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1108019664322756792) (lf 8560226083593100328986) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14564139161) (lf 1144031962157006934) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 1144046255204073548) (lf 8523341879) (lf 8523341879)) (node (lf 9445746397716005126304) (lf 138004280344680) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293453) (lf 990896382766727206) (lf 3293453) (lf 3293453))) (node (node (lf 1297089471455625232) (lf 963872580610506796) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13490512069) (lf 9372081023002843512934) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 6493974567954688507918) (lf 1958115) (lf 1958115)) (node (lf 3424597) (lf 1044956072580546622) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253511) (lf 119855693643820) (lf 1253511) (lf 1253511)) (node (lf 11879669903) (lf 9298167918430513791028) (lf 11879669903) (lf 11879669903)) (node (lf 135804653084887) (lf 1022407286104293408) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 7231862349700968775702) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1026922978548154426) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8043744288718243676218) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523620447) (lf 140752723574840) (lf 8523620447) (lf 8523620447)) (node (lf 1153060609606975724) (lf 7674674284960909033504) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627467) (lf 1080987064931844192) (lf 12550627467) (lf 12550627467)) (node (lf 4228259873) (lf 1144052852273938516) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229124) (lf 7969669056758351577100) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 990899681972748336) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 117653516222508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 1022435872064864268) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 1153022669206519822) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 1153043563551637572) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 140752254074968) (lf 548875)) (node (lf 15503532199) (lf 1035951066443415596) (lf 15503532199) (lf 15503532199)) (node (lf 6510223377) (lf 1022439170734014478) (lf 6510223377) (lf 6510223377)) (node (lf 1974385) (lf 999920073085534222) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 98964972666932) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1008906378532192310) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1130511269615927332) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 1153030366324899862) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238822162438) (lf 138547525812300) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974297) (lf 9298185936127558189114) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 140754334285892) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002353) (lf 1153049058693939232) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10805797015) (lf 1135039056553410672) (lf 10805797015) (lf 10805797015)) (node (lf 125907571876035) (lf 8855446081551400173658) (lf 125907571876035) (lf 125907571876035)) (node (lf 108807456308923179341512744) (lf 990899679556829196) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 8560145035292481929272) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 9297978767246163886132) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 1044959918052671508) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 8191075026037589147668) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1171595) (lf 1135006071070359604) (lf 1171595) (lf 1171595)) (node (lf 3825639461) (lf 8855419040162426601526) (lf 3825639461) (lf 3825639461)) (node (lf 12765696388194831515674) (lf 1022435873809694758) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248985305) (lf 7969732114849716273178) (lf 17248985305) (lf 17248985305))) (node (node (lf 3825475609) (lf 981902375437156438) (lf 3825475609) (lf 3825475609)) (node (lf 483373) (lf 1135026961187029068) (lf 483373) (lf 483373)) (node (lf 141302345474265) (lf 140751447810128) (lf 141302345474265) (lf 141302345474265)) (node (lf 3547567) (lf 990910676283883556) (lf 3547567) (lf 3547567))) (node (node (lf 12819030159) (lf 837769590141796396) (lf 12819030159) (lf 12819030159)) (node (lf 1035945575395639430) (lf 9371981940512506298464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893003) (lf 1153002877996924942) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 8191237178713918963774) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 100064484048940) (lf 1237127) (lf 1237127)) (node (lf 1400971) (lf 1008905279020630068) (lf 1400971) (lf 1400971)) (node (lf 65427317923927) (lf 1044959918186889238) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007267) (lf 8560262109091584475156) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 1135007170581987382) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1026922976333365306) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1044959919931719728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 1153040262198132762) (lf 1024123) (lf 1024123))) (node (node (lf 1270064574753816586) (lf 1026940570868416602) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1564859) (lf 1080983764853276756) (lf 1564859) (lf 1564859)) (node (lf 843875) (lf 140752723886174) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 8191291208715307974694) (lf 3244303) (lf 3244303))) (node (node (lf 15100813465) (lf 1035930175722176556) (lf 15100813465) (lf 15100813465)) (node (lf 14027399365) (lf 1022399588180606988) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 1153009475066789902) (lf 1859787) (lf 1859787)) (node (lf 3473751) (lf 1153049060707205182) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253509) (lf 125353251864620) (lf 1253509) (lf 1253509)) (node (lf 16040583345) (lf 9371972909123995729972) (lf 16040583345) (lf 16040583345)) (node (lf 122609976631447) (lf 1022421579755667488) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 990883187553255446) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 1080966174076698682) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 8855401027962940342330) (lf 105015642841255) (lf 105015642841255)) (node (lf 8523604055) (lf 1022431477373730878) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 7969849211738563002400) (lf 2089087) (lf 2089087))) (node (node (lf 10805797013) (lf 1144037459110920199) (lf 10805797013) (lf 10805797013)) (node (lf 3825606689) (lf 9371927891819419615318) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 7231862344203410636812) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 990906279042613296) (lf 3244315) (lf 3244315))) (node (node (lf 88255274414891845003001860) (lf 126450682986540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386380) (lf 1044959917515800588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177957) (lf 7305793436785970806798) (lf 16175177957) (lf 16175177957)) (node (lf 3473761) (lf 8191327255104513048646) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 140752388325470) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1035953265466703916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 101553901350691461164236816) (lf 1022405086275698708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 1153049057485979662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7453250302387237781643) (lf 981883683873701940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 1144014369366573110) (lf 12282405043) (lf 12282405043)) (node (lf 12691792317210304249880) (lf 124809335046180) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023607) (lf 8560226081394077073430) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 117656804573268) (lf 12282159251) (lf 12282159251)) (node (lf 12416622761) (lf 9371981919621785370682) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738332016672) (lf 1022439174492110918) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 141304358904033) (lf 990888686051000356) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10805764239) (lf 1144052852743716988) (lf 10805764239) (lf 10805764239)) (node (lf 125357547602052) (lf 8855464095949909688410) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404901) (lf 990906276626694156) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506491) (lf 8191237175415384080440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 8264979113515059462196) (lf 11879653541) (lf 11879653541)) (node (lf 14698569923) (lf 1022405086409916438) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014896) (lf 7231862348601457147924) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473615) (lf 1144013270459334708) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 8486529194683838267446) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350171) (lf 140752723427366) (lf 122610379350171) (lf 122610379350171)) (node (lf 16443449529) (lf 8560081968405024210970) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805780631) (lf 1026938371845161046) (lf 10805780631) (lf 10805780631)) (node (lf 8389091373) (lf 1080987063388209228) (lf 8389091373) (lf 8389091373)) (node (lf 141302345474209) (lf 138003475005528) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227913) (lf 999920074561929252) (lf 3227913) (lf 3227913))) (node (node (lf 855771900466610318) (lf 981884780365135916) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5973286983) (lf 8855473108646722584676) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 7305586271203111387150) (lf 811083) (lf 811083)) (node (lf 3490125) (lf 8191246185913173721150) (lf 3490125) (lf 3490125)))) (node (node (node (lf 204807) (lf 5100634117) (lf 204807) (lf 204807)) (node (lf 24741897609229) (lf 8043744285419708792884) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 1022413882771505178) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 7231817313704694988822) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 102263641702458) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 1144016568389828666) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 140754334122032) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 990882088712699936) (lf 2072827) (lf 2072827))) (node (node (lf 1532059) (lf 1135026961791287386) (lf 1532059) (lf 1532059)) (node (lf 17114325175) (lf 1144037459110920276) (lf 17114325175) (lf 17114325175)) (node (lf 1859779) (lf 5903597691702104670220) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 7674674293757002055728) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 117653516156972) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 1022408384273760268) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 8191102044336818536462) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3227993) (lf 990906280384790596) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384593) (lf 131950321729580) (lf 1384593) (lf 1384593)) (node (lf 1071961176731369638) (lf 9372026952319524274228) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 135804116066455) (lf 1022435873407041568) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 990893083158052886) (lf 2072821) (lf 2072821))) (node (node (lf 46732801122323) (lf 1144016568860000314) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 8412697184591615311930) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862871) (lf 1022439173955239998) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884496544365527102) (lf 990899680899006496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832328853) (lf 1080989263820882020) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 9371954913417183887446) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 7674593209172499939340) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244321) (lf 990910677089189936) (lf 3244321) (lf 3244321))) (node (node (lf 125906229469349) (lf 981902372551442476) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436399631) (lf 1022399588314824718) (lf 5436399631) (lf 5436399631)) (node (lf 7584211047) (lf 1153029266276384782) (lf 7584211047) (lf 7584211047)) (node (lf 3391845) (lf 8560289158177139441734) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 1080990361923141676) (lf 3825541159) (lf 3825541159)) (node (lf 123159329702032) (lf 1022418280415428628) (lf 123159329702032) (lf 123159329702032)) (node (lf 141303419363537) (lf 7969669061156398088212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9887797105876965343236) (lf 1026919677798285319) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550856883) (lf 1135007169977679926) (lf 12550856883) (lf 12550856883)) (node (lf 14564384921) (lf 140752723410980) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 999920073622405142) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 125351037140999) (lf 1253401) (lf 1253401)) (node (lf 4228341787) (lf 138546787287116) (lf 4228341787) (lf 4228341787)) (node (lf 123710025212065) (lf 1022435876628267088) (lf 123710025212065) (lf 123710025212065)) (node (lf 17248952545) (lf 7969849213937586257956) (lf 17248952545) (lf 17248952545))) (node (node (lf 14966595727) (lf 98961147199532) (lf 14966595727) (lf 14966595727)) (node (lf 98531217821732469624815622) (lf 9371981937213971415130) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 1153040261258608652) (lf 15638257865) (lf 15638257865)) (node (lf 3547567) (lf 990910677626060856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 9371783757939645825076) (lf 15637815465) (lf 15637815465)) (node (lf 48933972254741) (lf 1022418280549646358) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818463007429755056) (lf 990893083023835156) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5435957261) (lf 100064618512438) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 9371981917422762115126) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610245066955) (lf 1022424879364341808) (lf 122610245066955) (lf 122610245066955)) (node (lf 15638143161) (lf 1153025968546758682) (lf 15638143161) (lf 15638143161))) (node (node (lf 12416393365) (lf 1080981567373705302) (lf 12416393365) (lf 12416393365)) (node (lf 8389042221) (lf 1080990361923141708) (lf 8389042221) (lf 8389042221)) (node (lf 141302345375905) (lf 140754334449752) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178765) (lf 990893084231794726) (lf 3178765) (lf 3178765))) (node (node (lf 999903581619536014) (lf 1135007169977434156) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 7047028805) (lf 9372026978707803340900) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 8191029986742780477454) (lf 1941731) (lf 1941731)) (node (lf 3490127) (lf 8560226103384309628990) (lf 3490127) (lf 3490127)))) (node (node (node (lf 335889) (lf 8926167084) (lf 335889) (lf 335889)) (node (lf 3288702989) (lf 8412697181293080428596) (lf 3288702989) (lf 3288702989)) (node (lf 103367511432038389123694614) (lf 124809334964250) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 7969714098252183502870) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 963872583899070522) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 1035930175722389562) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338139) (lf 1022431476971077688) (lf 6510338139) (lf 6510338139)) (node (lf 2072701) (lf 7674638256163890004000) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1026943867054456839) (lf 14698111115) (lf 14698111115)) (node (lf 516145) (lf 1135033558256894036) (lf 516145) (lf 516145)) (node (lf 107598678076773038304280644) (lf 1152999579327774732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 990896383437815856) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 126450682921004) (lf 11476967587) (lf 11476967587)) (node (lf 630859) (lf 1022424876948422668) (lf 630859) (lf 630859)) (node (lf 7584194637) (lf 8560081961807954444302) (lf 7584194637) (lf 7584194637)) (node (lf 3391835) (lf 8191327254005001420868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646761) (lf 138546786959367) (lf 1646761) (lf 1646761)) (node (lf 1071961176328683662) (lf 7896044233139708969014) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9076770979996205891734) (lf 1044959918857977888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 990896381692985366) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981059645284720644) (lf 117656670355532) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076626847213796245654) (lf 9371927876426256826426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070935) (lf 1022425980218163268) (lf 14967070935) (lf 14967070935)) (node (lf 141304358887615) (lf 1153035864554209312) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832377997) (lf 1144039658604183652) (lf 14832377997) (lf 14832377997)) (node (lf 14161600707) (lf 9371972927815693402198) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 8191147079233580695564) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 1044956071641022512) (lf 3260709) (lf 3260709))) (node (node (lf 1026919682161262724) (lf 1135024762163740716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12322920488879407054918) (lf 1022413881966198798) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 909415) (lf 1153030365788028942) (lf 909415) (lf 909415)) (node (lf 3424615) (lf 8560262142076933308496) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 548871) (lf 3359083) (lf 1153043564356943952) (lf 548871)) (node (lf 10847144904496058220550) (lf 1135026961187029036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510223437) (lf 1130517865209397262) (lf 6510223437) (lf 6510223437)) (node (lf 17114718439) (lf 8191327224318187470862) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885787659) (lf 819754097288069172) (lf 2885787659) (lf 2885787659)) (node (lf 16174686377) (lf 8855274924974350483510) (lf 16174686377) (lf 16174686377)) (node (lf 48934106603545) (lf 1022418281489170468) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800631) (lf 7969885235038023893014) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632912558071889926) (lf 126452897726540) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 9371954898024021098554) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690018385) (lf 1022439174357893188) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099197104318) (lf 1044956070567280672) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120957017735308) (lf 1144040758115811430) (lf 120957017735308) (lf 120957017735308)) (node (lf 97926090784102505085681668) (lf 9372026971011221946454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 990896381021896716) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 7969849224932702535736) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 819754093328646196) (lf 3825606697) (lf 3825606697)) (node (lf 1728595) (lf 1022435872601735188) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 8559982885914686996500) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1171471) (lf 1080962875541815348) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 9298122883533751631926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765696389844703002698) (lf 1022424878693253158) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249001657) (lf 8560009910810986151962) (lf 17249001657) (lf 17249001657))) (node (node (lf 2214797333) (lf 138547525812308) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 1144031961552699468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025113761) (lf 1022439175163199568) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293443) (lf 1153030367264423972) (lf 3293443) (lf 3293443))) (node (node (lf 12819062927) (lf 1080962874132037676) (lf 12819062927) (lf 12819062927)) (node (lf 1035937878814244998) (lf 9371972933313251541088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145129) (lf 7674512145478718750734) (lf 16175145129) (lf 16175145129)) (node (lf 3162439) (lf 1153043562746331192) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 8926167047) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 1135006070465986612) (lf 3959775267) (lf 3959775267)) (node (lf 12544308436063486509076) (lf 1022435872735952918) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 111830139851395718072385586) (lf 8191246162823429537812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 1035927978779656246) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 963872580610654266) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 1022435874480783408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153056760108089528) (lf 1153035864151556122) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1269787) (lf 1008926172224684122) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1144052852273938508) (lf 69823216705591) (lf 69823216705591)) (node (lf 9445746397715736690848) (lf 17181728988) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326221) (lf 8191210143922015158310) (lf 3326221) (lf 3326221))) (node (node (lf 1319065) (lf 981886979388424236) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 9372081028500401651824) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 7674566188674247294990) (lf 2056431) (lf 2056431)) (node (lf 3473749) (lf 140752253861950) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384583) (lf 119855827861548) (lf 1384583) (lf 1384583)) (node (lf 12819243175) (lf 9371954894725486215220) (lf 12819243175) (lf 12819243175)) (node (lf 122610110881943) (lf 1022408385615937568) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 7674584207470803320854) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1026922978682372154) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 8265105217603160948794) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376087639) (lf 140754334187576) (lf 6376087639) (lf 6376087639)) (node (lf 1153060609606975708) (lf 7969822190140798730272) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 1135030260326170720) (lf 14698111115) (lf 14698111115)) (node (lf 466993) (lf 8265123247394833252438) (lf 466993) (lf 466993)) (node (lf 9003074085041039229092) (lf 6051252709085342334988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 1153029268558086192) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 119852807913516) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 124809334849548) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 7674701296663068655630) (lf 8389501005) (lf 8389501005)) (node (lf 3375457) (lf 990906280519008326) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 8560289168072744091736) (lf 286739)) (node (lf 12282290339) (lf 1080987063388209196) (lf 12282290339) (lf 12282290339)) (node (lf 62128917192781) (lf 1044959917650018318) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 140752253468686) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476770955) (lf 98961684070407) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 1035927976699068470) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 1022425978070679588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089207) (lf 7969930271034297679894) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 139646903238732) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 9371972912422530613306) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315920) (lf 1022431477910601798) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002337) (lf 7231916400593078714404) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10805797007) (lf 1144046255673950320) (lf 10805797007) (lf 10805797007)) (node (lf 109964384813188) (lf 9298167939321234718810) (lf 109964384813188) (lf 109964384813188)) (node (lf 13282128667113555558440) (lf 7674737324360576057356) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178809) (lf 1153025970560024632) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 837768491838160948) (lf 11879653543) (lf 11879653543)) (node (lf 14698602707) (lf 140752723279892) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 8560009907512451268628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 1144013269854748677) (lf 1187857) (lf 1187857)) (node (lf 3825639445) (lf 9298140897932261146678) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825607806998102042) (lf 124809335062566) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248985273) (lf 8560036932408750424090) (lf 17248985273) (lf 17248985273))) (node (node (lf 5972959257) (lf 981902375571374166) (lf 5972959257) (lf 5972959257)) (node (lf 1024059) (lf 1144034160575987788) (lf 1024059) (lf 1024059)) (node (lf 123709890961569) (lf 140752723771472) (lf 123709890961569) (lf 123709890961569)) (node (lf 3383707) (lf 8191327236412815376420) (lf 3383707) (lf 3383707))) (node (node (lf 14966513807) (lf 100060658843692) (lf 14966513807) (lf 14966513807)) (node (lf 1646665) (lf 9298240000213807661152) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 5682272792713718054926) (lf 892971) (lf 892971)) (node (lf 3391821) (lf 1153029269497610302) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 100064618266668) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 1026919677798547508) (lf 12550758563) (lf 12550758563)) (node (lf 52232775720983) (lf 140754333909014) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 1153040261795479572) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 1135007170716205110) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796967) (lf 1035930175722324026) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 140749300326448) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040507) (lf 140752253567002) (lf 1040507) (lf 1040507))) (node (node (lf 10404369013426299748362) (lf 1035947770123173978) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17114325179) (lf 1135026961187029076) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 140754334498910) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 1153035864956862502) (lf 3260687) (lf 3260687))) (node (node (lf 15100813457) (lf 1135009369000722476) (lf 15100813457) (lf 15100813457)) (node (lf 14564270277) (lf 1022401787203895308) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1153011674090078222) (lf 1859755) (lf 1859755)) (node (lf 3490135) (lf 7674737355146901635140) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384581) (lf 125353386082348) (lf 1384581) (lf 1384581)) (node (lf 12819193999) (lf 8855473082258443518004) (lf 12819193999) (lf 12819193999)) (node (lf 118211661586583) (lf 1022424878290599968) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 1153012774138593302) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 1080966174210916410) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 9298122885732774887482) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195735) (lf 1130517868430622782) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544902529118) (lf 990896382364074016) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805797005) (lf 1144037459715145824) (lf 10805797005) (lf 10805797005)) (node (lf 1441185969377509408) (lf 8412724221582542372950) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277083) (lf 8191291214212866113584) (lf 3277083) (lf 3277083))) (node (node (lf 88255274414894044026257412) (lf 131948912214060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12249124496039062568972) (lf 140752723214348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980517101) (lf 7674728318260832927758) (lf 16980517101) (lf 16980517101)) (node (lf 3490145) (lf 1153040265150922822) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 140753059414120) (lf 1204357)) (node (lf 1384489) (lf 1080989262411497516) (lf 1384489) (lf 1384489)) (node (lf 132506252353737) (lf 1022407285298987028) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 5903633724897170210836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 1008905281503756340) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 963870381587464246) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 138003474579492) (lf 15101272279) (lf 15101272279)) (node (lf 17114783975) (lf 1153035863883120662) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429642899) (lf 119855693643860) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 9298239979323086733370) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212121) (lf 1044959921408114758) (lf 123710025212121) (lf 123710025212121)) (node (lf 17249050865) (lf 8560081973902582349860) (lf 17249050865) (lf 17249050865))) (node (node (lf 12819112087) (lf 1144052852273938439) (lf 12819112087) (lf 12819112087)) (node (lf 125357748953220) (lf 9371972930014716657754) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638257893) (lf 8191291194421656813580) (lf 15638257893) (lf 15638257893)) (node (lf 3522875) (lf 8191246182614638837816) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 8412553066105004310580) (lf 12416524453) (lf 12416524453)) (node (lf 14698569875) (lf 1022407285433204758) (lf 14698569875) (lf 14698569875)) (node (lf 8892402629997261095088) (lf 7969732111551181389844) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957263) (lf 837769595174993974) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 9298185933928534933558) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439179) (lf 140754334040102) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248887001) (lf 1153018271965249562) (lf 17248887001) (lf 17248887001))) (node (node (lf 12416393367) (lf 1035945570965700694) (lf 12416393367) (lf 12416393367)) (node (lf 434221) (lf 1135030259721961548) (lf 434221) (lf 434221)) (node (lf 141302345441489) (lf 1022439175700070488) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260681) (lf 140752253648932) (lf 3260681) (lf 3260681))) (node (node (lf 999887088542466190) (lf 1008906378532012076) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028807) (lf 9298194966416557129828) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 7674521152677973508110) (lf 614443) (lf 614443)) (node (lf 3359055) (lf 1153030369009254462) (lf 3359055) (lf 3359055)))) (node (node (node (lf 335879) (lf 8926101548) (lf 335879) (lf 335879)) (node (lf 3020251149) (lf 8265105214304626065460) (lf 3020251149) (lf 3020251149)) (node (lf 65427317907479) (lf 1022424877887946778) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023635) (lf 8559982887014198624278) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 102263507550266) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 963872580610719802) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499295962) (lf 1022421581366280248) (lf 138553499295962) (lf 138553499295962)) (node (lf 2089211) (lf 8560027928508030550048) (lf 2089211) (lf 2089211))) (node (node (lf 1794203) (lf 1135026961925505114) (lf 1794203) (lf 1794203)) (node (lf 17114325175) (lf 1135032458745249876) (lf 17114325175) (lf 17114325175)) (node (lf 1859747) (lf 7305550241306580729868) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 990893084902883376) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 119852807847980) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 1022413881831981068) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1153012773601722382) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 8191291225207982391364) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646737) (lf 131950455947308) (lf 1646737) (lf 1646737)) (node (lf 1071953479747289230) (lf 9372080995515052818484) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9076798002144061571270) (lf 124809335013408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 8191183113528157863958) (lf 2007269) (lf 2007269))) (node (node (lf 10182836929063844724740) (lf 1144016568389681159) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 8486484160886587736122) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 1044959920871243838) (lf 15101321431) (lf 15101321431)) (node (lf 115457101795695841518534718) (lf 1153029267484344352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14832328845) (lf 1080989263955099748) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 8486529212276024311894) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 7674638245168773726220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 8560262124484747264048) (lf 3277089) (lf 3277089))) (node (node (lf 810740302977712260) (lf 1008923970718318636) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449862225) (lf 1022405085873045518) (lf 7449862225) (lf 7449862225)) (node (lf 8523751535) (lf 7674737325460087685134) (lf 8523751535) (lf 8523751535)) (node (lf 3424613) (lf 1153043563685855302) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1135033558256893996) (lf 7046766631) (lf 7046766631)) (node (lf 131955422724240) (lf 1022421578950361108) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419363505) (lf 8559964871516177481748) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887797121270128132100) (lf 1026919680147488820) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388643) (lf 1144014369366638646) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 140754334023716) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 140752253534230) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 125353386082388) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 139646433132620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179345) (lf 120960238510160) (lf 123710025179345) (lf 123710025179345)) (node (lf 1157564759124345056) (lf 990896382632509476) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14966841505) (lf 98961684070444) (lf 14966841505) (lf 14966841505)) (node (lf 127007083520195) (lf 9298239996915272777818) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257833) (lf 999920072951316492) (lf 15638257833) (lf 15638257833)) (node (lf 3490115) (lf 999920075904106552) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 963869282075770932) (lf 15637881001) (lf 15637881001)) (node (lf 12544308436063486623812) (lf 1022424877619511318) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974965) (lf 7969849205141493235732) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 9298239977124063477814) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610245066907) (lf 1022425978875985968) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153056760913527000) (lf 7674728324857902694426) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14563877013) (lf 1135024762768031830) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 1135033558256894028) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191888) (lf 124809469722718) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195149) (lf 8191183122324250886182) (lf 3195149) (lf 3195149))) (node (node (lf 999903581216882830) (lf 1144014369366392876) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5973352521) (lf 9372081021903331885156) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 1153003977508569102) (lf 2056429) (lf 2056429)) (node (lf 3244369) (lf 1153035866567475262) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598033) (lf 9060384812) (lf 598033) (lf 598033)) (node (lf 3020201997) (lf 9371927873127721943092) (lf 3020201997) (lf 3020201997)) (node (lf 122610110882003) (lf 1022439171539320858) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 990879889018322966) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 981886982274367546) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 1080966172667183162) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701915) (lf 124809335210040) (lf 69825498701915) (lf 69825498701915)) (node (lf 1711436586065756268) (lf 7969786161343779700768) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698373275) (lf 1026943869403299936) (lf 14698373275) (lf 14698373275)) (node (lf 516129) (lf 1144040757645852756) (lf 516129) (lf 516129)) (node (lf 107598678076773038304280612) (lf 5903624713299868942348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 1153025970023153712) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 131948912148524) (lf 12013838499) (lf 12013838499)) (node (lf 6107537483) (lf 1130511268005314572) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 1153018271159943182) (lf 7584194605) (lf 7584194605)) (node (lf 3440987) (lf 8560262135479863541828) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7379454317793767374980) (lf 138547525812268) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 8043618185729653817398) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 140752723378208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 8191210135125922136086) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 117656804573260) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 8412724206189379584058) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587355) (lf 1022431477776384068) (lf 17114587355) (lf 17114587355)) (node (lf 141304358756543) (lf 990910676015448096) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832279693) (lf 1144039658738401380) (lf 14832279693) (lf 14832279693)) (node (lf 14161633475) (lf 8855473100950141190230) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1153018271025725452) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 140752253747248) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682362613892) (lf 1144031961552699436) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12322920488879407054862) (lf 1022418280012775438) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1040495) (lf 990906276760911886) (lf 1040495) (lf 1040495)) (node (lf 3457383) (lf 1153040265822011472) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 999920078051590232) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1144034160575987756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965261) (lf 1022435872199081998) (lf 7583965261) (lf 7583965261)) (node (lf 1958119) (lf 8560262105793049591822) (lf 1958119) (lf 1958119))) (node (node (lf 1812062219) (lf 98964972601396) (lf 1812062219) (lf 1812062219)) (node (lf 16174686353) (lf 9297996782744185028662) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348809) (lf 1022421580024102948) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 990900779739562006) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777027746147745798) (lf 131950455947340) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825655849) (lf 8486529196882861523002) (lf 3825655849) (lf 3825655849)) (node (lf 53332690018337) (lf 1044959921273897028) (lf 53332690018337) (lf 53332690018337)) (node (lf 9408965512754617893054) (lf 140752253616160) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120956615032972) (lf 1144040758250029158) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681079912863791333380) (lf 9372081014206750490710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 8191210129628363997196) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309873) (lf 990896383974686776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 8486322028001467220020) (lf 7046832169) (lf 7046832169)) (node (lf 5839167571) (lf 124809334915092) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 7674566191972782178324) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1215980696489771014) (lf 1080962874132037639) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1482805) (lf 9371909859828724056118) (lf 1482805) (lf 1482805)) (node (lf 12765696389844703002650) (lf 1022425978204897318) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577798329) (lf 1153009475872096282) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410069) (lf 139646903238740) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1026940568519524428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490593) (lf 1130525566220091472) (lf 141302345490593) (lf 141302345490593)) (node (lf 3416479) (lf 8560226089090658467876) (lf 3416479) (lf 3416479))) (node (node (lf 14966546575) (lf 1135006070465789996) (lf 14966546575) (lf 14966546575)) (node (lf 8486466154191170060422) (lf 8855473106447699329120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 7969660050658608447502) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 7674728344649111994430) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 131950455947269) (lf 581639) (lf 581639)) (node (lf 1400995) (lf 1144013269854945332) (lf 1400995) (lf 1400995)) (node (lf 1761367) (lf 124809334931478) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8191291198819703324692) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 1035927978913873974) (lf 11879456911) (lf 11879456911)) (node (lf 1098977826827436180) (lf 981886979388571706) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029609626) (lf 124809335144496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153055660596461752) (lf 8191327230915257237530) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 50031738707979) (lf 1008926172358901850) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325111) (lf 1135024762163740756) (lf 12819325111) (lf 12819325111)) (node (lf 9445746396616225063072) (lf 17181925596) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3162383) (lf 8191246172719034187814) (lf 3162383) (lf 3162383))) (node (node (lf 1319057) (lf 1008908577555300396) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 1022395190134030348) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 990879888481452046) (lf 1958091) (lf 1958091)) (node (lf 3490133) (lf 8560289153779092930622) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646727) (lf 123154228576300) (lf 1646727) (lf 1646727)) (node (lf 11879637135) (lf 8855464075059188760628) (lf 11879637135) (lf 11879637135)) (node (lf 119311441649815) (lf 1022413883174158368) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 7969732112650693017622) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8412679170193105797178) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 1022424880303865918) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606910172) (lf 1153022670414479392) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698373275) (lf 1135030260460388448) (lf 14698373275) (lf 14698373275)) (node (lf 466977) (lf 8855419057754612645974) (lf 466977) (lf 466977)) (node (lf 9003056068993060733092) (lf 7674566187574735667212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162395) (lf 8191246178216592326704) (lf 3162395) (lf 3162395))) (node (node (lf 55528894341157) (lf 123151745450028) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386436) (lf 138003474382860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 990896381156114446) (lf 8389500973) (lf 8389500973)) (node (lf 3408225) (lf 8191291226307494019142) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 1153043564893814872) (lf 548883)) (node (lf 15503515811) (lf 1135030259721961516) (lf 15503515811) (lf 15503515811)) (node (lf 53331750395921) (lf 140752723230734) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 8560289127390813863950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 963869285229969460) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 1080963973643862070) (lf 3959857203) (lf 3959857203)) (node (lf 12691760790363645214744) (lf 1022431475628900388) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023655) (lf 990906277297782806) (lf 2023655) (lf 2023655))) (node (node (lf 12282175639) (lf 139647037456460) (lf 12282175639) (lf 12282175639)) (node (lf 12416639145) (lf 8855473085556978401338) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401457315872) (lf 1022435875957178438) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 17249067249) (lf 7674638258362913259556) (lf 17249067249) (lf 17249067249))) (node (node (lf 12819112091) (lf 1144046255204073479) (lf 12819112091) (lf 12819112091)) (node (lf 1026930679425286276) (lf 9371954915616207143002) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960348811304) (lf 8191246158425383026700) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3227961) (lf 7674728341350577111096) (lf 3227961) (lf 3227961)))) (node (node (node (lf 106501) (lf 3473789) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 7896044232040197341236) (lf 12416524455) (lf 12416524455)) (node (lf 14430134467) (lf 140754333892628) (lf 14430134467) (lf 14430134467)) (node (lf 141303419117745) (lf 1153009475469443092) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1140973581) (lf 1144013270325116980) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 9371927874227233570870) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350227) (lf 1022439172344627238) (lf 122610379350227) (lf 122610379350227)) (node (lf 16443580633) (lf 7231916395095520575514) (lf 16443580633) (lf 16443580633))) (node (node (lf 5973155865) (lf 1008923973335646294) (lf 5973155865) (lf 5973155865)) (node (lf 3959857197) (lf 1026943867054456908) (lf 3959857197) (lf 3959857197)) (node (lf 141302345474257) (lf 140754334384208) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178761) (lf 8560262117887677497380) (lf 3178761) (lf 3178761))) (node (node (lf 14966841495) (lf 100061195714604) (lf 14966841495) (lf 14966841495)) (node (lf 4899528773) (lf 9372026976508780085344) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 5903633721598635327502) (lf 909411) (lf 909411)) (node (lf 3440973) (lf 7674737351848366751806) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1630343) (lf 102263507337260) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1135006070466052148) (lf 12550758539) (lf 12550758539)) (node (lf 48934106488855) (lf 1022405086678351898) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 1153043560330412052) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 1144014369970962486) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 1080966172667117626) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305051) (lf 140752723509296) (lf 15101305051) (lf 15101305051)) (node (lf 1007707) (lf 1153043560733065242) (lf 1007707) (lf 1007707))) (node (node (lf 1269907) (lf 1080983766262743130) (lf 1269907) (lf 1269907)) (node (lf 17114325179) (lf 1144034160575987796) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 140753059471464) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 999920074696146982) (lf 3178773) (lf 3178773))) (node (node (lf 15100813465) (lf 1144016568389681196) (lf 15100813465) (lf 15100813465)) (node (lf 15638012101) (lf 1022405085738827788) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 7305658328797149446158) (lf 2056363) (lf 2056363)) (node (lf 3178841) (lf 8191246189211708604484) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646725) (lf 126452763508780) (lf 1646725) (lf 1646725)) (node (lf 12819161231) (lf 9371981916323250487348) (lf 12819161231) (lf 12819161231)) (node (lf 122609976533143) (lf 1022425977802244128) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 1153018271696814102) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 1135009369605242938) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 9371909862027747311674) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862875) (lf 1022435875420307518) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093884496544902529086) (lf 1153025968949411872) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832378011) (lf 1035953267547095140) (lf 14832378011) (lf 14832378011)) (node (lf 4765294659) (lf 8855446079352376918102) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 990882087370522636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 8560226095687728234544) (lf 3178785) (lf 3178785))) (node (node (lf 88255274414894044227608580) (lf 138546787287084) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12249124497688531337228) (lf 140754333827084) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484325) (lf 990899679691046926) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 999920076843630662) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1153049062854688862) (lf 1597573)) (node (lf 2751782949) (lf 1135032458745249836) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353681) (lf 1022408384810631188) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 6051207677487115059220) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 42334217707533) (lf 1008905281637974068) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170915) (lf 981884780365381686) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509721) (lf 1022439172210409508) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 8560262110191096102934) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429905047) (lf 119855827861588) (lf 14429905047) (lf 14429905047)) (node (lf 833265998702641304) (lf 9372026955618059157562) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025212113) (lf 140752723689542) (lf 123710025212113) (lf 123710025212113)) (node (lf 17249050849) (lf 1153018272636338212) (lf 17249050849) (lf 17249050849))) (node (node (lf 14966595735) (lf 1144052852877934716) (lf 14966595735) (lf 14966595735)) (node (lf 1630279) (lf 8855473103149164445786) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1153035863212032012) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 990906279579484216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 8855274923874838855732) (lf 15637749925) (lf 15637749925)) (node (lf 981902380672499858) (lf 1022408384944848918) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445818464107209818288) (lf 8560081965106489327636) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214731789) (lf 837769595309211702) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 8855473083357955145782) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439131) (lf 1022418282294476848) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248886969) (lf 8191183115727181119514) (lf 17248886969) (lf 17248886969))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 1024053) (lf 1144037459110920268) (lf 1024053) (lf 1024053)) (node (lf 123709622460577) (lf 1044959922616074328) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 1153018272770555942) (lf 3293449) (lf 3293449))) (node (node (lf 999903581619568790) (lf 1026920777309929516) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5436416069) (lf 9371981942711529554020) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7969669057857863204878) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440975) (lf 990906279982137406) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598023) (lf 5100634119) (lf 598023) (lf 598023)) (node (lf 3288703013) (lf 9371909858729212428340) (lf 3288703013) (lf 3288703013)) (node (lf 103367511432038939215151174) (lf 1130517866014703642) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 6051252714582900473878) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 102263641767994) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 981886979388637242) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1022424879901212728) (lf 1826911) (lf 1826911)) (node (lf 2056411) (lf 1153011675298037792) (lf 2056411) (lf 2056411))) (node (node (lf 12550627475) (lf 1144034161046044762) (lf 12550627475) (lf 12550627475)) (node (lf 2089151) (lf 1144039658134208596) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 7674485122781442850828) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8191183127821809025072) (lf 3293461) (lf 3293461))) (node (node (lf 2885984291) (lf 123151745384492) (lf 2885984291) (lf 2885984291)) (node (lf 8560262142083443769540) (lf 1022418279878557708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 7674638246268285353998) (lf 7584194661) (lf 7584194661)) (node (lf 3342681) (lf 8560226106682844512324) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384601) (lf 138546786959365) (lf 1384601) (lf 1384601)) (node (lf 1071961176731369614) (lf 837769591349788726) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191327264458147414166) (lf 138003474546720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007221) (lf 7674701301061115166742) (lf 2007221) (lf 2007221))) (node (node (lf 10182981044251920580612) (lf 1144016568994218042) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 8855419042361449857082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603743) (lf 140750239850558) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953183) (lf 990906277968871456) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805747853) (lf 1135032459349426276) (lf 10805747853) (lf 10805747853)) (node (lf 14161584323) (lf 8855464093750886432854) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 7969786150348663422988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 1153040263674527792) (lf 3195173) (lf 3195173))) (node (node (lf 1026913085091496068) (lf 1026938369496236076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6376005647) (lf 1022407284896333838) (lf 6376005647) (lf 6376005647)) (node (lf 925807) (lf 990900779202691086) (lf 925807) (lf 925807)) (node (lf 3457381) (lf 990910679236673616) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 1144040757645852716) (lf 3288670245) (lf 3288670245)) (node (lf 131956429430928) (lf 1022424877485293588) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507191877809) (lf 1153003977911222292) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887797121270329483268) (lf 1035926879268028468) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 8265105215404137693238) (lf 12282388627) (lf 12282388627)) (node (lf 15101272217) (lf 1022413883576811558) (lf 15101272217) (lf 15101272217)) (node (lf 16577650871) (lf 1153043560464629782) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797335) (lf 126452897726548) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 1035945568885194828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 141302345490649) (lf 124809335406672) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195139) (lf 1153025969217847332) (lf 3195139) (lf 3195139))) (node (node (lf 10403111055) (lf 981883680853491756) (lf 10403111055) (lf 10403111055)) (node (lf 127008023060679) (lf 9372026973210245202010) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145189) (lf 140752253452300) (lf 16175145189) (lf 16175145189)) (node (lf 3195205) (lf 1044956072177893432) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1008905279020564532) (lf 1400875) (lf 1400875)) (node (lf 12544182333624451366932) (lf 1022425977131155478) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958547) (lf 1153025968144105492) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 981884783385329718) (lf 5436088337) (lf 5436088337)) (node (lf 828761849185206420) (lf 9372026953419035902006) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245001371) (lf 936845486160740400) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153056760913526968) (lf 8560172040397571784730) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12416458905) (lf 1135024762902249558) (lf 12416458905) (lf 12416458905)) (node (lf 4228341815) (lf 1144040757645852748) (lf 4228341815) (lf 4228341815)) (node (lf 8302034753247350751392) (lf 138003609256030) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244301) (lf 7674701309857208188966) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 102259682132012) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 9298240003512342544486) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 8559982882616152113166) (lf 1941707) (lf 1941707)) (node (lf 3260753) (lf 1153040264614051902) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014184452) (lf 117656670355500) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879669927) (lf 8412724202890844700724) (lf 11879669927) (lf 11879669927)) (node (lf 119311441748119) (lf 1044959918455324698) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 8560009908611962896406) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 981886982408585274) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1135009369000935482) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338135) (lf 1022439173552586808) (lf 6510338135) (lf 6510338135)) (node (lf 141304224653533) (lf 990888685782564896) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627475) (lf 1035951068658057312) (lf 12550627475) (lf 12550627475)) (node (lf 4228325425) (lf 1135039055815114836) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 7674512144379207122956) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 7674728336952530599984) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 138546787221548) (lf 12013854883) (lf 12013854883)) (node (lf 745547) (lf 1022425976460066828) (lf 745547) (lf 745547)) (node (lf 8389501029) (lf 7305739393590442262542) (lf 8389501029) (lf 8389501029)) (node (lf 3473755) (lf 999920076709412932) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 139646903238700) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 8264979114614571089974) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 140754333990944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1153025968278323222) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 119855827861580) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 8486511182484352008250) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 1022435875822960708) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 8560262115688654241824) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87971266199692) (lf 1080990363466727526) (lf 87971266199692) (lf 87971266199692)) (node (lf 8338874188302428700867) (lf 9298194958719975735382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 990893082486964236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 1153043562209460272) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 1008926169741606956) (lf 1368103) (lf 1368103)) (node (lf 12322920488879004368910) (lf 1022424877082640398) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16175194343) (lf 8191291195521168441358) (lf 16175194343) (lf 16175194343)) (node (lf 3228009) (lf 999920077514719312) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p30614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446e06986490ca21afc11c911900fa41942e286590ca215f402786d9196a0cb44744cb59aa232d42b68d1890fb448c32c86510b8a192488d911d0b3e18cc31885630d7e08e4069803d00fa21f436c8339224b0cb4428487d8db223c4195887ca24719442e286490b4618c4890c3d10d79447e068807ca23b1b6488e8339065a272288ec6d916160cac50b511b8ca21b64324911922361b04672814106ce31fa88dc59f062a446c585832914d1446e18a859f146b0cdc1968a34a233194432486bd02861afa88bcd1907e6304288ac73d104a1d72889cd470dae13524a4c94b129201f2888c7770e610e5601e83948e6b1cd407b880b0ea9443e1de812d0a16124c20987d3103e1ef2886c04904f51de640f8778a21725ec4be807ca213032403e5107828601f2882c60304ed440e81986690b561b72880c42d06f60e8a87bc6d7098e13142e390f6a1871b5430490c2a1ff1b5434a86050e0143f6368834510651f2641087c8a1f7050c11c879b81a601f23cac79b0f291ff640a87fca1f3184c13e8272a1ef195438350f58856136425250f38732345a878c82b0fcd1ed641a87b4a11b152c84650ef8d0217e437650ed8b96197c26450eb873215ba874c3cf00f90c9636c9023064a409415082a321691d9e4118766a0f341e402f50238db21744126824f20451e3e40f878e88b310ac22c50e7821e01f2396c5f50e5943962fa86eca1c720242db50e18c021bfa86fc60304e5437634b86fea1671b6433182a1054642cc26547278e4e20a286dc4070c29427636783dd0bca4272854c2490ba51cb636787ed0e5a42a286cc15321991cb63ec86ed0e5a18f441386dca1af20d43ec50a98d9e12a425385b121511bce36686f282d31b641278169064943562fe86f2a07f1b6481f50d38c021c12823d0470f6920ce34286f08fdb1b2c41988370e5a1c9c41387db21a51ca639487eca1a712a425385ab0c7e1b72868c5f50d0a1bb2867c48308b1433636c829b06920c82865c6d9069e1c1a864c6d906960c9a863c69f022e0bfa23ec7d90e5a203430a447788fa195423b50c58d9a1b7483f86ef8d9a1a042fc86ee8ae3152c2b850c3869a1c02860c3530e01201639688050b6d42fe27a85448fc31ca43f050bd8bca42ee27486cd21721b74413872d0fb220cc81550b989d20f7c2fe86cd0c7a18fc376841f094942de41587daa16b0f8c859c3e1005942c6376841f883e1f6a857c5dd10661cb440690ad84fe184a855c7fb107142a632186eca14f154c2aa802ca14b10b427d84caa1471a0c27586eca14320bc3d8c8150f61427e816880ca13b20dc39387db10661cb441386dd0c7e129284dc5f521331b34377509784fe185284ac54f0cf217bc2b250838db2420a849c24904ed424634f811705f141fe83f8832a11f198c23f47fb90421fea403c8070b6d42361cc8570a1171ff440a87caa11316dc3ef88151011421e2138456a10b10b434f84fb022e11fa376c6cd0dd91eae3ec88350f55420e0a98326a1031f6483fc835104d41f63038212a0f70374080507990161cd283bc373074941d601d822b03b207e2164c2e3062d0afe15f864f059141ce3a89071904a1dc2837c42d0989038e07180e10cc90c7e14a831ea03f0a4c17c44638d3a407a22ec45d08c61992836c039027601f2831c5750792418a835c1d903ed41a633b82c2871f153c2a9838ea0c701348315067844e088c7685065809a08bc03e5063842600ac1d35061809e0f2403e4e2f9e16183c77d4e2b9c5e1bf4715505f862e417633b82c6a0b705dc1634777904a1dda82cc22b009a076410947a590461e9282bc6d30bde19e4371505587a601f2829c07109414146213848308ad413e348849908e941360b081650059412e21686d709960f841d25049a0821432823c8350fc9107e39388368833106403a841ea07b045c0de5029880a0f6c1f55021a042132a5d9c4050a212e5e2a4866f0bc640f25bec11708f12ade14a82c6943706dc13481b48f33286c19c8bbf17661cb43f28bc109c61e645cb84d102aa1b4c5be84fb156d2df6262842d156f2cec5ac8b7d080a29b6241850c8f33286c19c8bbf17821b3426e8a6d0f321f6c393883720520cf4378868506a22ada814c7990fb61c9c41b86d320520cac58750458a9e158a81fc3210646193c2e086e8a06f1a7c33250298d9a40a481f4bb3976640da81fc153064140de19c8bbea0571b342fe83df0dda190c2524bb397821f643cc86d3100a40ac5cb8155206e2cec2f486d30d9a16fc2e085ef204a2ecc5878549048617f41ed85b6a0572f048158b3aa06f19cc374502b89ba20cc3ec86cd07ba129425486430de20cf481b831b161d1e6636684d1172e1374815903e8e571cac3cc5043879a1af2820d02d0fc940fe2688b9716760f742524a6d94da286a81ec1e70abd40ee202850ca0731b343ec87db0e5a1c9c41388370dba16a437650378db21b3437690290b6212a40a28249064d40d62db8837100f20ac40350338d9e40c621484a4a05f0dcc1e18675072140b641a8832a05710a45ac502985362adc34285fd0dd929b6195833506722c3c5368bbf0db20a5433d86e90b82054c19250278e5220f2812c4c90cc60c92811c4c9204310cc21a802ca03f154430382110b01407634c8706a037137c1ed839907f5406603880770511) (ReplayFast.packedGroup 6 0x1c9400847218e42004238fc71f00211f6e41b882b0fb612b286ac6cd21a90c76368831c8dbb1b2c36e46f58d9a1bd2254c6cf095112b636784ac894b1b3c25244a78d9e129a255c6cf095515762a4855c8abf15242af4379809e0de28a7c553229d40c636a903091a31b54468411b8da6046a880c04f2201434e36a90d2a1c31b5487050dd8daa437283ec04d20f941ee01c907aa14717f485150a58dae4292837c6d720dd0c7e36c831ea0d708ac83550638462418a109c04d04250e9e02783a68757013c1d543a5809e0e921d1c04f07450ea602783a88e071b5438147018daa1c02382c6d50e091bfe36a86fe8e0f1b54383501d8daa40720fbc03b03ed131e36b84c6898b1b5c26243278db20c9a265c6d70995130e36b84c289931b5c26446e58da61b920f1c55503c50dfe2a9837e8b0315442c0411980960462051c0370145040601c81008acb153c2b245678a9e159a2bfc5510afd15f62a8857c8af715442bd41f5807607d20fec03b03f907e601d81f883f700ec0fd438d807a0e321c9c03d07250e4601e839086431b6419043238db20c8a2b4c54f0ad11ba636986e88dcf1b4c37346e38da61b8a370c6d30dc145963659164a2bf1b2c8af4e45807639122dbc5eb0b6d43b636b90ec871f00f41c7502f807a40ba6b8c25b04ae35c28b9c3a70aa60dec33251718cca03bc049516f8b9a093c126866522db10bc218802c812717340494cb5825200d465a40938b96024c853516b85ee06bc17d51698312060c04580a2a04f1b342fe83fd0dea1eee81387ba86f30de41d251678c96194c35e487d8aa2084443e51658d9e1b4457c51638cea153c2b286bf046a45228b0c6750b3e1af28afc6cf0d9a2e82363c6c722bb013c23b515b87b610141fe51599f4a0dac78451578d021a0c5bf515589ea2df28a3c311228d454e27184eb16e1158e33a90430ac54546088849b22a11b1e34884770d8e11e28a8c69108ee11e41e286c786f60e92362c6c50c8e1b1a8a7c3c7079a0dfa8a5c137026a1b028a4c6bd0d7e050c18b5147861e01f2723c6930b4a0c3c35f4e4580ca00740fc4da99c8e36a41f98e44a273012c02682fe821f1a4c188810f05f143c681687f0905343c441451238c9a117c36051118aa221f2818c68d11a125de4bb903106720cb4427503192ee444481850c38d1a430a888c33712ed41de1ef9032a0630ce478f88489e470e646894f1f807200ec33b8ab69a9b1d9c0a44d3b89ae06d243ec5970d1e21f268cc5970bfe18ca685c42b09ce129a3dcc8150f71339627386ec996b10ec8a44c9d854a1992617c677185d25de43c803b023625dc67288cb066a22ac64e8cb511de0cfc78f4ce590f2342c6178ce49a1719dc672c335115525de01e85b712ee21e408d8ce4993b327443c4ce583ce22ac64e8c8b196b092418f4c9d8696322e19588ee98ff0a3418182d8989b172431b4c2f807200ec149830d0589308610b8cb097df451c02f4bdd84c609a4193498187063c8a468c6010e0121f62ff857c8fb31f6441a87e50a1920263d583e68d931a4424a86bc8b6f153c33a859f0ac5046e43e811b196a165c2a486d70daa1b2436c88d10bc22f744a9899311de260443c83dd048617e42db8809102a1f7c49184e920612f7636c8bdd17dd1fde40a87f691a32344484833310a92fbe46a833310b52f7601c8037007600f432e864907062f746108c8b04ba0ac416388488feb34bc68583e517dd1cce40f873300bd1f4e02f911103d11ef63fa88211059046e3248651224632d42d285c5023618dc672914b0b2e182c6978c7f017e35343608d3b077a04b428587bd0752327468c80c7008e01f48368135185e44e462647bd9a5e34ec1de865b0ca2111c24887d3103e1ef42099077193a11ec063914d826a01f283bc3a520ee009468583e517de032c0514d4d9a5e453424d807d018e304464e83f708c235328a6cd2f0dae1b541d48c9d1a32031c1f8807d1a9a127c280512ba25612428a5d1191aa21b0289cc0d7089e124408391178f9e1d6e411875aa2271ff43ef4d51827e3542672c049009e327240cc82b1032191264ed1171a5d046e43e8cb52246444c328864919ca1b0431685970b4a155c6698d3b227201f4836811b062a04fc09a8311185e31fc626803101ae02f4021914b042641d40158c9d0722087c68583b908761cd639a805ea297010c66980bd0b9e171413a8273036235342268507228a44a60e191290ebd45268a480f70fa21d464128750a227105c88951498772124a8a3d11d0e61339631686bb22920344672914719a5452635d862d0b4a3394669913900fa05048a3c36b18fd44e62e280490b9e44e28a2c0d7020d450636a91412287136c27484e516e5450636b86d522822e3c5b2c4eb16c9450636b86d509c644fe26f8b6aa0e32ec45c684e716e11cf6838873ca27b105c03e513b809244e60268274a26f032413b5135867e2b02899c2db10721e2e410878aa26319bc40dc82110361912897c81f0fa544b63b7874790461d1a895c7d32253207c3b9512786820d0c543508b8656288a2b7c68708ae422c2b7511d904a1cf288dc4e909d62da288cc1411aa3033c03e4cb590fa448c32c86510b8a192431986310d7e446411c80d32236354403e9065009e15f465a8982a237446c6a8c03b007a354464e85591a15)) (q (ReplayFast.packedGroup 6 0x4a562d2897700f94a4e08c929181d2039c332528f848e083c946c60704e54a2e21d80d701f14a2614b829d062d49d6150824d21910e161d7836f01ee49d41c252878ada0812942c75b02094a0e15c8100a50319f42b4479f8f3e1d923c3c6050e0d0a0e398878705051e5e285900e8e8b0e143cb8744a3470f4c1e8807b00f2468a93fc0d3084549f603d8077094149ee082800d040549e60aa84c4a4ef114c74c52758f2e1d6280bc60f202d49ce03d8073084149c61da8732a4df0a4c928508f8d3e045c84790c6a4db1a7430382110af90bf633d86e885eb0bf432b82f4922b13a448a524b8186492a075c0eb0cc949ae0ee81f8a4d314a4250477d8cea15923a1c77d0e85499e3bc873f013149962b08390a4c7036407b52618ea203da92fc0d701ee1d3c3ad88128eaf1df43ab525da23a1d2290fc0f5243e041a92dc0db0296041c3af876aa4b3020c04c814b0ece1cea92bc6610ca60bea92ac23303f1494e11a81f6a4a31a4c17b50e9807a43a2927c561072928e636c89990db21b4c92789a794720cac4d3524f8db21b4c926c33506522732925c08901454926574832d16fd491e21b8664a48b10ac2138b4ca487271c19c8b02a4530cb491452418672270a91fc0db020948f605980b11db5370e05f80b51b8538ce0188035006638ca91dcd0f195615b469b45918e621e742c852398856109c5a752379ee6142c7b5523581de00b2919c1d503d148c62858cb4a45f30ac916c2b1193148ae33390c4a4530cac4fd52278a16035c65a499986720cb419b8998a44b1bcc8208510a447109c220522181ea487e3a8875ca43b19ec14a86e30b824322344c28d0d112c862028b20863f092418f521b844641e28ffc5e123fd48661ee83eca42f29845d181e7141948568b79082a4071a4c901521384220bfa908c303051a0b6a2d4c83d10621bcc37885a90c7a1b72907c405159d483614d8664a38712048e152038cee480a905c1e70cde1572904c6750ad1481e33d86e2902f1a643048816a40b19cc3605203861a1b02900c293061a0b028ffc3830abd47f614a91d8a3f7101452151f9852a45bc18f51f78dba41fc37851f5a2de43228f9c67d208947c62d984a4a3df022401651ed852a4322344c54b0d12206a8f5c295064147a6399874aa19f109c86751e780e2108a8f2c2950585478e33491232102406a8f0c5ab0db9477e0ae8324a3bb1a0c24186f12082143a8edc2950cc9476612490c8a3af1f8441e86f0a3ab20dc39386dca3a7177c33386dca3a310a48e251bf8d1e46fa8e4c6690d06120c8e4850ea39f0ddc1c651cd8d2a181437f5039a07212942d585b10dba41fc37651cb8ce2206a8e2c6691a1640e42528837238947263f387e50e4e40b436e85a90dd9471e81684a5238b16c437651c38b061af28e0c583072e15ea8dfc5952379129e3f084a6a37b181c2bd51bb83ba07d28dcc3730745440e8918405220620c28dbc5e1090619b421391b5870610f41f387b10f8946ce34a859b0d7a46c63028695078e0f542bd51af89a61b828d6c13b062d46ae21d8e4ea3531f8441e90eea34f42dc25251a589a614f28d1c6bd0cee0c5a8d0c6692245467e2418ff8a33b17bc33c86e0a3370f1c1e486bc8ac716842b15199903220da8c1c5ef2305465e1c19188a32b08f42d3519384720c5a8c8c731231f1e14101518d84ee09e41238212a317115c3e487dca2b345647bf50218bc240828c4d02b2035461e41b90b72035342e85b87271a1546161c18483084e19b421e51838cf241128c0c4d30dc945fe2df86e0a2fb18248bdc68d0dfd45e61ee8800a2ef182486e47058c121c128bac4051fcd45562ad9151887a1f1c3fc514589a21b82891c5e50db920862028820a1eb179487a90810db9443e3dc87dea2071ca428650f5885643ae1ee84a4a1c719cc35f50c18476169a825c3df094940ae21e90258f461f72810c3830ab51ede3db87c908ad406e1ee90329aa3018c8a8456f8a9615ba685c6cb22052f7636b90208ac7153c2b14835817e443a419c68721d520ae027904a904b1b64812482389d240aa410c5fb2035207e34f9154903b195489148178daa430240ac6d917b9204e0219144901708e46a848038d9a342a400c6cf21e90b2609a82c88fff1b34419455b8a92156a07ac03101e907b601981ec83d700cc0f541e9806607a21c3c035070d0e1601a8384871300d41c4409d805e027204cc02f0131026e017809a813f00bc04f410980860422083c043020d042e021810a820b010c08240f9806203e2053c041014d08160228204840f01141034203808a080a07dc03101f507be01981ee81ef00c407b439b808e0e6a378c6cd0de11eb641587ac8fe720ac3f94737906a1cda008c80b00211e8640587a08ef7202c3bd474190161d023f7c80b10011d36405874c8f7f202c3df4721903e1c823f1c81f0ffd1e0e40f87828ebf207c3af4753903e1d4a1b8c7ef06e11f363f787cc8f8f1fbc3e347b38fde1eca3ebc81521c51f0e40a88128f4720843e147978f2e1e8a3d4c7970fad1e7e3cb87a88f3b1f8c40147878fc61e1a3c2c7e30f091df63f1877c8e3f209438f477f904a1e7a3b4c8250ed11ce6411877e8c8b20743224737902e19121b8c79d06e1017e39c805e8e631cdc02f472f8e62017a391c72f00bd004639180108e4b) (ReplayFast.packedGroup 6 0x4d3604890a6a6970c345b24579809615e298ec04b009a495a980c54f0aa60e4c03380611252243c4c8897d12da108c98052c988524b22642c14f190915e6329865f00ce013c030842308f6140498e8578a663012c0728c8582a2429a60dd331190a0ac460d53498162300a997c3ad265e4ca29a3cc13025231ca04fc3e50176027a9a2c2ad024e03d29a1c11d01ae04129a0c6530cc20bfc89c811301254cfe32986610332064c17f532d84d22ffa994d3291a0e0edc6944c21a65a308464c533d856248ca612c12d024a30922bcc57912d94cee05b93398106026292ac54f0aaa495299bc0c10166300a99ac19b04f54cce1588a4ca6630ab41558c14a65f14bc817532d84460874640532b806a00cc6445329877e0eec67e47d383aa1f4a993c0b7017e2f82992c031006a307a991c2b916c94c86694850b1a6d4c7e022804117f1327e64f8ccb043232c264fc227043a327a97cc3c725f131e698e8c7318f21414638531da63a346c2838d24a63b142c2848d34a63718b48ca531981b232d298bcd1f0c1e331a60ecc1d0876339a98ac0af20f14c4e05b808301321cf639e81c296cb153c2aa8b64a623336c66b83e517ad4c3e2ac8c6ca61b047c083530b808e010c61f53098ca6197c2a88553074a11ea983cc75260b347c2858d30a607153c2aa823703f145562f0838322a94c06206838319f94bfe684843b1a714bf62a78551232a430442252fb8f3a1cc297cc5510aa611841d352f7a23a026297acd391a5a142c63e52f38ca619841a882f8a5df326461582af19c14b9e2a7855116ae2d842c28b5ca523153c2a8806700ca169a8cdc19305f14486670836b1995418e642855919ad40be06684229e47033420d4c498b4618c2608c6530c960f4c89041658ca6192c8cd416182ca058485345798ca6197c2a8804b009e257c23f8579125d2d9611a81f892371bac8a18b64911b31a463182af1825211663e8ce306d6333a358cd131a6a113c62446af8a9e154403c80770b4d15e62758f228aeb0f4c316927e88e719e437442ed89ce137457240e795c613845784005808600146de40578b72170413b4053826e119c08c400581ce19dc0228dd5000a0b9c6f180e7008e37ec83d8dab00a6382481786750d5e37cc83a82ed1c25014e83d8dab008a375400282e71bc6039c02b843b00a637ca02bc0451baa22341578dcd0cea41d2029c0e7008e40bc6fd400581ce011c6fd8005205e37ca002c5791b5615d40238dfb08e6119c704846f1c22111c07380451baa10ec4228053111a015c002855720ea37342ac82af1c261ac46f140578096141c2828dcb1c0604cc068807d20ca08ac6f182af1b99014e21d8e11088e000c0298057054e03e43ac87a9091a140c28385051b96380c44dc0d1083515e607385778cee41ea2bac0471bf611cc2338e0908de384422380e7008a37541cf83c9078a0f0c82c8e131c0637cc6e685050ab2001421d8dab1c1a41ec0bc867d0a8a256a002c00500a6015c24683890f421f52239c0e7008a37540238dfb20c6384c2398e090aee01e403d8119004e03742ba82128aef11cc70480471bf601146ea90631c2615dc97981188aef039c0238dfb0052009c06e83a70aeb36ac0238dfb008a37542bb86470cee40bc33a92e71be6373421d8559123511ce0238dfb008a37548318e1301ce04dc08c80dd0cee40bc35986751b5637cc6f1907505db373415785591135039e0228dd5008e37ec6088c0f01ce04dc23383c705da046401492910af20e9a176c04b05e60bb417386bf0aea45ca073c4731b9601146ea80471bf64bbc97580451baa011c6fd8c11181e4bd4014802701ce084c236807b074d4bd609980451baa011c6fd8c11181e0464236819503be37a4109822d045e37741af8de2a5df01146ea80471bf6304460782f305da1994236837b075601141088dd488e7011c6fd8c11181e4bd423692ef008e37ec02292eb1ba911b623684730cc94bd60228dd525ea011c6fd82ed03be4bac10952f5845a08bc6ee836b1bc54bc63b8875101e94bbe0228dd5008e37ec978906325de4bce09a86c4a5e30bcc17386c0a5df046483180270d8a4bb61178212a5d715d42bc86bca0f704c483d52e983b207d2973c1f920ea08dc2be52e58ad208dc82252e38d4a1ab433252e18c4e187c2e952df809601240de52dda166059c1278326a167198c859424f8ba209341278bdca5b7051496cc42b0959156e1c1855aa38b10a427491c4a5af1a1484c41fd846a07f296ac02703f14b4e2ff85970c614b463a6876ca59f17b490352cd8d0610ac81c463b88564b2a31cc63b0b7218e2419c54b10654b2e36e908120954b263ec904aa58f09fc66750b389960f8c85952c5885a11d2672c68319c912f625e8324a5871a4c90652c187b60fea95fc5830c2146ae7f191ab201d483636c920ca57b1c2c37152bb8686426295cc585256f17cc85650838536420a856c5dd2159164e2c985ff0c614ad63fb87de8ab7156c1f392b38f661fe2821c395079e410a958c4ef0dfd4abe1cc90a309d620ec3dc83faa55b106480052ab8daa1a64954c2930cc94a9e2fa85db081a1842952c65705811fce3f9880ea5470a6407e82c2a5431954361529f8d260c3480f529da13e1bb294dc56d20294a6609e84a0a3f31b648fc52978cd21b725d3c799174d))) (q (q (ReplayFast.packedGroup 6 0x1602a2ac3dd07d550d6a1a8f5aa8a7076417d54518c121c1a896d12d03851cf604180b70e793bb61af836b1dd9513e9108104a89b036407a52f181b204949785073a0e6070aa25c031006a110aa24c5f70c254e1e2a59386a88f0ca453a47258f0a1c9285ac29d21693276014802b1939511620083e6a887092c123802ca883101c9d9543f88864864078809502fd50de38b871121b7436c8459436a87b0e0c336854907ba176c3fb87b10fae408430683e6a40319dc900543b8d4a0af2a1cc20d27e150de38b8b18a4270d44909543586c23b7a873c1b9036e02a48735433a5664862322c43d0f8e1912a18c15509e21312a17c54b0bf61f5aa16c42d0cc950ae2fd8804a8530a7c01654278d3a15faa12d24b03014e1e343881aa503037c080501d8c120d4e1a9901c8acb4a049c38564a8470cac5024d7f9f2e0f946bf54118196028a9d4c5e90fad436e3889410a16717dc86d434d869a4ea2127c24f21664322a10c3270b92174438386550995507e3e18614a83319b41c19419095710a4255541d86960c8a255c3dd0955506e39b87f0a8334ad42af54118e2e50421bac37507254e9e9d390c8a82f1a3c2be54158312032c8b4541383e200b2a08ca23066a503c53a43cfa5ca0f3c1c6540f86960c7aa06c4d30dd1502e09e8100a813013c1d0802ca417171c26547f38bae161495c87f324154a36108928ca80f08ec14452138d3a484a71dcf9b1c7610ec7c85405885212aaa01c04b009206eaa00c0d305114ffe2698472a7fb013488643cfa5ca01ec1e781f50ac94fee0a98322a7f31b3c2148818a7ef031c14452dd82ce13c496e52e58ad24b940fa53f585360d2419353f386864b5a8d3cce50856139c8d38836a54b201440651778c8e4a9253cca7906820cfc54e4a7995c20d0c53c44f389e645da85ac247041a078a2aec5df0cce157214cc663053242d426553f189e2133c9f7d3ed209a1314263843507c600b29f6c43307c2130a9f5c7110d1a1c0287cc60724da08442c190f8a7d3118c93693e787920e8a9f2c4cf23bd4f8e0aa84caa7af1b1429b8638a27b105489e52958b464a528fac6d923e9485636c9214a06b1b3481a51d58bb24752930c12924c1027610b809c840f087410342bd82760af29aec12526b9477627091dca2df1b648b75173809e45ca097c3c1025d117636c845ca6ef036c9bb539781b64e5a176c11f0385039e17680e6a55f17f495744bd895e12f28c4c4292311465e3369196a5af17d496b53c3826e4f5a9b2c3cb2785447e025911ea6c7049c9b1533d82464d92945c21726794a1e091928a8a9b087494343718a9a0dc2234c13708d107e611b81f888cb1474232489b8a6e226a919c21724654a0e09d9282a4df0c3493748338bf620ca2c9c5eb0b254f8611981f6a47b02d491e4dc38182370a409c11d102500160208004871f0f341c747878d2a1e1a08dc5bd023541ae01d906aa06b152c81a86eea3ab475496b53bd85324ef29dcc68d27714f7e0e381c500f94f7627484a8a7b71a742c051078472441a9ecc391004a028a234c46902311e2640c878905b14f5e173845f02314f561de80c10e454f4e1e283a8a7a301ec03a81f70046028a9e7c69b0afd4f3602181230e6547ce0fa91f303ed4f2e03d80750c060a229e4c3c5278f1a3c2bd53c5892a11da927c3cf249d07e62b081f8825f08a40978732a78700f4066807d003e0e429e0c69108fd4efe06680a2a0ab08ec82a53bd852e00b29ddc0c90835447e099911e91a31a5c46853b98e1e43828edc6d923b54ede30483570e014ed60ac815782ae429a9d9c3db07cd207623b8691103a11d26bdc5530aa2197c329847504f30f141d2427184f217241384d599b0e35641348d7aa7630d248f553af8a9617cc40253ad8b2a49b29d5c6730dc94ea6124832288e717bc23953a78b821ba27f5c82f0fee157a702ce051ff20fcc7f553a58992064426153a382961d9c3a753a1831e067426340ed8bd61592075c0ed01d5026e04080af0135463e8c78762a73f0754101539d806a0edc83c40158036005409e83d100f94e6e1e3807ca733142c0e15397810600bc05f811f00861c8c3978767223a0524195933aa72b1aa435980e28e7b1cf404d5393a0f21f542485391a0f24e3e3ba81c2a71b182c20c538b879a0e329c4c79f0735498624792610fa115ce2b98212a5e34bc40e15387879e0e329c2c3cf07214e0e1e483a6a7030204053537f86e60f0c1c6537d879a12829bdc0bb07ca026a9bcc08301354dde08f9129020d4dd611e807ca6e70b9c9b8c22f062d4dbe2cf85eb0c6540c63879030a6db0f1c1d142e585ca0b74332536b8d321c0a938c04724e1117633b829508b90aee00a801b00f9004e009801900f90ace15d82b30cc9226e1e8889a857b040415a82bd0cc9498e0929262811f023404785d288cb0f4409b8465094149961e79264a5d308ac974473580621cd29b4c3d126cf14d4211437786ee0e4a9b2c44f020d1d0e066808f0145027604e874324654d8e06c82af01e9081e02283b50ada1cc43c28206a6c3047c06d91290209414e03a9052a6bf085c0ea81eaa4bf047492f535d838641cc07b51b9878646e282ac0d320a94d6e1e9841ca6b30f2c1c65357810e029a9aac4d103094d4e5f0850b17c54d461b38369196d4d3e1b3835d19a9) (ReplayFast.packedGroup 6 0x40ec3f587e50f7240b41fd86ed072e1a148428a828f7710c42408adb29162b32218cadb0d2251cc58984e32a76239c47487bb0cc610bc216843115ea52043f090d7107a1f9486a86ed067a1a14541811705fe083401680ab02a206cc0df8bb315991eee34887bb2a922bd23ddd4731626138ca9d84fb297e11d45668a83072e0f6c202868507f61eec376554995b61a44a398b1309c654ec1ef94810fbe1f843dc883d0dda1a14541811708f60e5c1fd84051599551e14686711031551626e90b0a3ab2c3c58885d923a9550e2c19020a5771a1495d5541a3aa13d426986910e2e19cc24a919d0a7a1af436083d323294756588849523aa54f63348adaa3ab51cc5898b0f2a7a2a0ca9d834323a954fea768af4aa7b52fc85d8af4aa7751cc2fe8b12aa731a3438347d3842e1f4a93dc75f0f0649eaa9bd3950201117e359845f0cc954d67bb8e3908763d92a99c3631f1954c60658288aa5f40841c19432a92b4ac42689494aa5b04040bf541d8492054ca0e552b88561394825455d8aba1ef48e95529833209d2a8ec0d70e6953d61ee87d6a9bb4254974857ca1531b6485452cd89ba4b32a18c4cf28614f0e34194f4a3ff19b48ff45718d0215c2381c6970e05055e2e68156a04319b481040e981d24f0a266c70d09994ac6268815d2192193ca8e882489df17849d944cd89de1334a9486e129ba191c2e392b0aa5313bc2dc85bf25621954261517f89a60554278917eaa4f0f4420d55258b721b8aa8dc0792a35548e269867aaa4317bca0953b387064ecaa8fc07108354ece20293b2aa3b16fc374551b80e21072a8cc5f70812184292dc08724b5545e1c085832305545608e921eaa2705540da521f81ae487a8bec4f722f942ce2ed90b2aa23134c373550f89a241baa86c1b104e94cd60ce9334aa17102430a5509881a176c30a55078bea1842a82c5db13bd4b062048b409767138c5d946e5880a4b0233dc67b0dc9534614886d109ba10a4a68550389c643528c3d1870de9528ea7b84e92945540602594ff809206d284cc3c10e651e562fe90988f271e5441f87930fc210ac27386f50b6212b2a7ec60304e953ee26e90eaa9f3053c016503b89c640eaa7bc5fd09d21bd28bfc4c5098e19348bf54f58bfa13ac37a54f38b7e171c31954f1857206222bdc0df28150e7e1cf857aa9df16fc26346458a920e0c32254ed899e41baa5dc151015606e286ec14f022a06da34dc69b08f104c609881188cfb52ec86e45658cfa1592a75c69b29bd5376a6e86e0a9cb006ca7254e98b8e09d2865c3230b92432aa73c5d90db953960318100a9c708e483654e1809601240d954dfa08a4dfc8de54dd8c9a130aa6dc3db0c2247041fd54d9a24641fc85154d784e208c48c654d587a6106aa69c5f523a9534687e91f1107216bc40d53a987b64ea2a67c41f19c947e633d91f8a3e31b3c376883923e220daa66d06b05f5409640d87dd0949110622090250949532e052827aa99317ac822542b8cc650a41f084ca82b7056c1f184caa80b152ca1545718bf215c28f0d0b70e4e4784a0254c7851e4e1aa62c23f21f1530e83d817e87af0e4c1eb54c1966a101c5d654b9a97228faa5fc69f085a045c27d8478a8530a74a14506f82aa41ba1bac37506ee132aa5ec0b1038552ee2e394b6a973101c530506f89f641ba71dc03d007238ea2b2d4130ac952de21684f9099552d601d8039058d52ce0818478a06b17e481a54b1a30e1bc2858d0b1203540f61a8903ca95f0e0c52f549d8fc2406a531ca6314660cdc5815243a93a490aa56c4e920ed47c640d90b723e152ae2ee9096a953139c8e8480389ce475c4015443a1da510c26454a782ba4332a52c351203d528e20f904a94c70cb41948a62a153180c85453b182a64ec2a50c3c908ed527e23c8477085e0e92a4ec32d29370cac507549982ba47aaa4bc4fd06a51c0e27f8702a92b057481150dd89f24372a10c4fd069e059ca1050cb8d2e13fc8655443886610d4a2185d2a9270e0c57e54918bca2cbaa0fc4090bee507aa27c0d7023a513aa47d473136152361e68394a917101426d87d92035504e01e803b0ad105662a781588acb504c2b25489869e0c7aa43c1bf02fd05668ed8295085e47d42b2815903e245b2a40c4db20ed51ce34b84ff28cf18241ab8706a32f10a48cb53e58e364f92a1cc06100594fd626784f1098a195433181c928e60d4496f943905ed0d2609d810082c705748fe41578ca60a6c1a493f502c644e40ab5437817a089c9c853e5a86e519c38893e52901521614c94838b9619929f2d4830e22519c4c6899127c9520ea338711168650dca33871129060cdc5395483a8ce1c44a1b8669173e179436e882721ae12ac0a291fd29030cb458b547f8d2219dc14a916f23d90a6614b8298a8cf50dc1969466a8fb055426784f1039206dc83d8182a8f74ef43325479825a4c4a9c3c6690d96109c9c35477820607fc17f54758d2619dc18686c29eab50d47aa5473806e00e40c05471893e125408c546f8cea4b92950c64d2541519ea1b85d90e2219a436e882f0f86519c56989cf04fe42caa36c155098d51ae203946987064ecaa33d4370e22503ca32c33728c70ce44d4546182ce4fd260ecc1d19dd517e1dc9392a8bb28642c28a1ea87f0e0ca1f545b8c9e195c3615459a81e2972a2bc04d009e)) (q (ReplayFast.packedGroup 6 0x4bf6ac486c105ee0bec1ea819525f9565e329864b0d7d565638e9593a7ca2d82ac8c30d14e5563e64985591a0156362a785530725562e1958a20a69b03949a655898ca6153c2a8864b0462561e360958587aa169aac1d3e525cd56069f2871c8b330f44210439f8b320e7aabfc5c10b9218ca884c3d1221155ee2ec90baa0771a04aa850379e0e4004284901296bb3c1c805850b200123965288b5d13e22d843f98b568e2750a481b46e18b46169403e44cd8e2640ec47088e500c2013c0248067092a19cc38b88db0dc255f427584e511ee133446f46e1883a14a437050d39ffe382c1f98fee8e2723c4869871311ed43d687a8e9c8e271c4c47688d311ca01840338407083a55fcabd9004aaff42f446f903b11c22394024804b0a72544a869c8f10e2623b4469903b11c2018403390d3083a101c388957b809e01247f4ce0307f23fa2869c71311da234c81d88e111ca01840338407083a1c448024713a0762384472957b11ee1c4c869557b91a655ec472903b11c255fc275849511b555fe024804f0e3655f68028ff507e63842abdc04911ca40ec470804b0a6a14dc86988f7217a544c46f50d386ae434a81dc8e5090240ec47b93b92afa237c47688d3081a136cabd850ca077140c03180670942234c47284812afe237c26e957b207555fe47293c1809e012c21693c0aafb140c4728061009e019caba93b9086223b421084090d2e236c26f83991fcd1a5e34b842d284155ee1ef804f00961f9c3f290b7205a412c4008823084a236c47b869708fd55e68778430aaef42dc39390eb0c7e448aab9c06700c61282472c8e511e255dc33488d6a55f0f6c95748e591ca55cc47084d700c6019c24084a111ae55e428687e7216e520427d88deaaf31024476871520ad55deab988e109ae120488188d291cb2394ab984d700c6019c24084a111ae13ec46f919711a555d6302869528ad55ce27b84f509e223dc46d904311bd55c62cb93c6aadf55bc27084e7171555be5b784dd16cd31fe342834318fd5086025804f08fd482e0b394210cae198c905556d8892113c74f539b809e4e6a322c66d0c8955ae28184df080a10647fc54cb83fe532a889c3df1002444c8464789851a19c418187888f271a0c3c95569878a1072ab3c3df2a56443c1ff554daa9a20eaab2c3c5074d4236343908ca8f719dc36b85cb07c651eaa5bc179058d520e36b94830995521633b86d7085a13e434b9485296d472e34086f48acb10cc21a85bf0ac916ae21491ca87df045c90943e987de16ac1f447bda3421ef48ff5563868a4b5a150c23703ed0936150824d064d42362fd908ca7bb0f7c9ee5561811600b28ebd1d7095148ae2ef922aa85b1b5ca16555f8cee00ec01c82c4aabb054c8f6513fa28644fa2b2c3e30ac9438638990e08fa701143e946dd8bbe101436e520ba4161c1aaadc3c90749488e2f09223204155662ef8a6caaa7554c8105557865a2b82aaac6310c66034c20d449789ea19343238497022211e2aa9c7bd2341471e86b91c6aaa3520487dc41f21f5553e2038b1aaa9b1fdc81050af8bea42baaa5d26d15494ace1a187fea4474acc9d950338906488a129c5b504a516a681987e10b5151dea3b845aaa9313f4a3355418e2613dc870444388520e0c221522181ae0474910553f89d243521f6c3dd085217841c186cd0a922c1c80d91970fbe1f743fb87b10fae1e8c81083ed07ce17e42218223077e02ec094858ea8670e0ca1991fea143175c1c190a1234153461c18fdea9530cb421848098bae0e0c1ee901b081a2022a20c68529a14b2e34194a8a52f17d43794a6d88524b2a414c409252e20a453650a1a1425102a1fc4f728cd4ffe21484db25954dd6214943ea5f71934a1851d5a92e13f4905517f8bb24a5a840c4ab210246822b8c047008a15c26a6cd4d0e9d43ee2fe84e90dd9410e1ef953c950713dc541481985222062300c6750c013f8e2cf863884a7094c1f64b13880a0f6c8db46018c021a34574458fa5f6163a583d01b256a47fa57fc3c7074d2bd684e85a90de21f8432194fa95d317ac2cf936f22c2158c31890fb0d7d1b7633386dd1052144256dc0cf05112b361e993748f77427ca28443195b62b348ea8aff0f7610c4574871722fe2bd41ee953f27fe2c1c1c18b130f76475457f87170ce610c4574868d208613947f153ff8f7647549ff8afeaa7f475457f843115d213dc589cb132a7b17f48d3517fa3aa2bfc8bf87baaa7713f49dc51458bda1c543399144a3ab2b342188ae923aa2bd48bc90d70fca54ea8eacacd08622ba48ea84fd1626428c41e87292a774dac56d545184fe42ca9b5c40509be29b28eacacd080a10c457484df0a061eec56d84830a1a1f9481690a316261c249dc841920092c4682995269397138434190e48f772c4456d86690f76209c8918acc8f77272c3dd8b12961f10242ec850d10521b724e5cb1126d62c3c9dc91d50bce272a9b5c5d923aa0d5c3469450a3ab10c457484d709fa2bd4215953d259543d62298ff095070d549b548e789ca43d23ddd02d0862428c574443191ce2c1c2188aff0d2212543dd91d511d31c6c8b046e18bda1b82473c7bb08622bfc58885df28e62c4c85d953e8f7719cc3dd843115fe46bc2ea85ed2a811eee218871715fd10c6a9d94731626138c21884810f762bd456683db080a) (ReplayFast.packedGroup 6 0x31f217bc36719c218ac671422bab120bdc132822b0b9a198432582c121064482422ca23108a29d217bc6612b12194c17b819505f144864cc90ed94460cac58c4845865e2c62115c22b00764c7408985c30b76211431a919b24a921162a78555054108ae08988e504562112472c6530c961b0c31486c0908b044c0ab88e50ca6192c42286bf0c5e4482472cc7b108b18b4314884482af044c329864b0b064bf436186bf21da18bc0ab93512b2208ae01d83d1263a194c33080d1028201f411588e505ed4d4632985830c96044c35f862f26a13366650856d19b1055e08986530c96160c97e86bf21da18bcac481130ca6192c2c192fd0d7e43b431781570d860e3c83191e506d6320c2ac8cbaa1db055c08986530c96160c97e86bf0e361b0c2e185bb0c6a0be409b90ed28ca567c1c785c30b76160c0898635263a182c3309587045a0a1c03e955f115e25a443f81e7121a10146475587a0c6160c99482f90596194c33082f7032a561aa32c5510aa6119c1d350ed8ca6160c97e864b0d86170c2dd81130c6a0be40ab90ed0c160b2c1d68499079a0f1ca328265032a567cac39062ab3f15542a793e0ab0f08a499591e5025653e40229587191e323405f856d0b1d561e2ac81d519fa33ec05f8206a9f332042ac8ca4a8cb474c41787fd0ca619842a882f703fe0ce450f908d13f9055e876854f12f6055c1968b0ca61f13ec96252fd861a519487652f3866e29aa92bd3b5219143b64c9899721da466c53a42f98ca6198417c826524ad47969878c62a3370c3432586610a9e155416093e10cc2192c161959523364a8c8d7c17702d6024a876c99302ae53e2472c19505f5204664c825917d508262a7855104111fce2aa855321d90826535858514dd044e8f281130412160c186881111ca4bccaa987f291cb479408988e5041208f4acb86b7061a20449a591af25fa29d2a7cc32916314bf697e8a2290230824089830d0d6e23942a78a6b102246be2dd864b235d442e4f8838313c10826089830d11ca194c325910b04121af438b93e526832d8c979c33714a1082635c82091a9d442e32986610cb2153c2a8864b176e2d5c9f29167093a12548b990f316f52eae147873691cb044c18691e50a9e15445d5811325e61adc35c934b061a47942e185cd0aaa154c472806900c24d0488580c706a209ec17381b302a253e29a0c06100d201d440580d12b3e10343f9c9e10a9e154459f8b390fe6291a885d1e52b0e5694a2e827f2b46319c066850b2b3d23968f2811325e61adc187828906220c342a785510aaa154c86c88e522160aec00995a111e600b4ad28585130d23968f292f302261ae435b958706224d2c186830f0a9e15449a095a528ba09fcad18c670a16331c660817d26ca2394ad3cc19087632eaad2cccb18f60d8c1a88cf4ab4709fc641825d17a94d068f292f30e3a044c35c86b72b0e568c9a055879a6e561c66255a38b76192c0bd86e8ab43153c2a8910b11e64f7c45988810fe6261a479c8f3065621fa9a0c11325e61adc35c830d061e479403795a105ce0b240c5819326815686329865f0a9e1544204959f078a11ec472848313fa2e045bd87f314ad567e6948cc12b0f09fca2e52f38226194c32f86610cb2153c2a8864b25e64a448ca86bb00de0f4cac392f51a7234b42828d4b1a8a05bc0cb819b02f605e48b85587822615442a7830d23ca2eae5d28bab14ca1fcc50852fd851209fc0f38c82a5e7044c8f2854f1a9e0c348b3820914d60cd4a2e4811866e2ef2104d34b193615641c78d088227194c330864b0412044c97e46179936333c12c8bec8987194c32f86610cb2192c0ca818f22e1044e10485510a9e194c33081130b4e08c41a882f682274c7403792f30226429c05592f3022e08241e984c30aa2561c38b95890c2e20443fd86b50b06170c2e6959f18f206bc13b559f96e620cc5d555978a9e154495bc07500e6169a30bc58323ca185c2a7855114324adc5db46178aa2565c2eb959f1756287c206827f0c2d567e2eb85f325721844acec40d1421565e59f92b913c1561e38e90db27ca0ce44f8555b8aa2154caad44c38aa2153c104823b218201d414442098ca6192c35f84c30ca6192c36187170412561c9a850eda09a43b2ac3c6530cc20d4484882f720a608b41444209a3ca194c32586c32b2e130c38b959f071e19842a795870412318c6368559174a0d4417b822d0512034cace8c70ab0f4794acf945d04fe561aa2ec54f0aa25172ac3c5c30b9a561c633559fab3e568463d82090b8617341a882768413194c33080cf05120d4410482f6ab433384acb8c9904420b2c3298661025644841b08cf504ca0bec65881d504061ce43c68309054e41ec977559fab32567c8cdc6530cc206648cd559fa24231eaacec40d1671130e32985cb0cbe192c35f86c32b3a1c74295851f0986567cac18d48ab3f4f945a4cb4909ca2d3aacec6530c96566e35f86c3092a1c72acbc54f0aaa4f84acb55998ca61984134826705ed565e2a7855503ee1984329822b05ee0bec0ca9595a6a25646634836518cd56262e185cd2b0f0d44979819304ed4c5e98b8d40a3cb562c58b958914e65644acc95870b9a19842dd864b2b2a43248f281730dd1561e329854f0aa2192cacb82372b0d5666ac8958914e6198432582c0ab235644ac4c3351441)))) (q (q (q (ReplayFast.packedGroup 6 0x560c3918739040a43cc683856d19f611bc1e386c288df15442a983a728ca111c2378cff1a0a141c9c955838a9e15441d69583280e341aac1c3ad04120ed4a94d46519f5518e1809439296e1e32a1cc6610c960b0c92a478d983e049c10d8c8903aa0abc10187390f1a0c22a06c21b281a32240ea8365197650e4a318c6d0e7252dc10154638f1a518aa5bc2d3059e30f40ca8ce6a8c750e4636940d1912016410d82ab06b20c2467382d3032a30f2a2ec26906b2339aa1cc36101624cb4673540dab3e0d9465d5407847618ac2d35385824a03d29a0c1652336335c982c36b19754c068b98cfaa5ff097491952f38b76192ca0652e7816202f45fd51af807246ba963c5c30b9a4ff28f2cce1059e32c2879c62b21e5466e2a88555045a084a886d235009a170c2e6834b221a48d2048c0390aaa154c04880df0059442e0d580eea1e7565ca0350e98aa215541188212822705f404940a18142153c08990e90036018c72288b30202306a874c11321d222bc4d4832b246a28ea874c335065221fc91a89ce9fd730dc625856d187d34de03281f6822719842e681130aa2192c05082c120b2170cacf959504ea06641394d0d80f201ec18b4c158cce239a5abc6610b76192ca5b82fc8d5f1abc68642bb857631ba357cd290ada32a215dcc650ada31ea050d58d014108ae2ef86671fd6474a104c3bb078233fa0b2c5510aaa4bb20abccfb0ab23232050c1570ca6192c10486bd0d5e4c8c5ab86af02ca1c5415d820901423054317822b21d234dc12d825d190543a62e686610a9e05c4864817d2b1e564260ac54f182a34dc0be81772b1e31d49828ba49a6f153c5e8822b0ab20ce45de4c15812a08ac12e943906722d125abc6af02ca1c546448b5717b609741154b5782fa3402357c1650e2a082405086610a9e192c35782c726822d5c4088c89183e0ac4a318a74902315644084b57a5e62ef2408cc9108763052357c54f0aaa494a17bcbdb17c610ec5e442bb82ca1c6c104815722cd082635c8143014205940ab81130ca6170c2dd85510aaa154c32586310c661b8c8d1823901a6084c15d801312ee00b49cd8987196615b468b40a182ae353c35c815702260bdc0508079041219842a7855503ee326482f822b04ba4bfc5f5422b8456288a17bc1570b86173411c822f19960da41ad8c7b2a5233d2050c20902ae044c357813b062e00e42aa854f03ee028403e822b132d028601c8061246a03f417b80a123351abe0ab85550a9e07dc64c8d371a0e0594615843b16ae24a449389f103ce294418a807d050e2042104c1571a9e1c540b2c5550a9e494c2dd864b02ca1abc87492e72b061c74374945d260208240be90f32b0e3222104c6610c960b1c19a8208a1e7153c01c92352b460e0cac850e982ca055c2a785bb0c96326468390f30dd21ae469b90e902fa2fac12e910b143143ce0ab8d0702ca173433086b91a8234dc874817d02e643248cd50e98cc2192c163922f185610ec528484584725002357c991131a48d4ac58b168abb353c6848559193505962ae85510226155411c821302ae153c2a98d4f1a12326c6598559176e15b468b81650749185e8f28c7a8abb055c2a78d4f1a12326c6678559177609fc50c422b86724bf42e68661045643220abc1130a9e154411e86bb0d6e055c87992910d5e4654acb90e907a60c5c2ae82b90c2e1984325817d20b6151a30bc2891a5a34245f6861707ca27822aec64b0d6e16ec371823d022643cc357854f2522565c87486bb0b06198482f81e5108a2d5c2ae8b62a52b569c6624c61985a4c646305257a632314a91ac5cd0cc2495a879c6b70d7648d4329865f0aa2012c027898708f643cc4a15235a46a153c2aa8551022608f410986b72b4a1aec2a99385108a249c4f886e1066a0c545285235a46a168c11e828720d948d635b81570b8608f42dd8637082e173489d8113246a0c5c9679294a46b154c2d186b702ae170c32f823d0b7618dc20b85cd227641b42a881130aaa084c13982750ca61984325806b22960694055923482af1adc2a881130aaa08f4109815712d225b496395a50dc20c5498d55a58b8617342dd828704ea032431b52c782ae565c11e8baf0d6e284414492c6a637284419a8a649a97153c2a8931a82af1adc35d85510226155411e821302ae352a98dc3d32635352e2e185cd04f609cc329865f0cc2192caad857525ea4cd40c6948308ea352a0abc6b70d7615440898555047a084c32985c30cbe1734330864b2b4a168c0ab862d04ea06c40d581a50d8e56a20abc6b70d76194c32f86610c964bd40ce818f02ae56a2ad2c6b70d7615440898555047a084c32985c30cbe1734330854f0c9646548d192f5266a56940c795a9a906352e89f8d4aab4b1adc35d815725ea0f4c98481af1af5055e329865f033a065423c411382ae044c32587150b761b8aad1c9e12b430cac5695591943256261958b0cab0f09745ed5439991e2f441f28c889023170c2dd86351022332a9a8c25718cd20462a7855500e603340fb8810a5ff05f46a052fd865a0ce44e7519b97d6326412e8a23065a273a422d2ff1859055e86c8157061a211486c8157061a2664511484586722112841c3110d6e4a52671cbcf18ce096463142f78aaa154c03494388457220443f93b482af08acaca822b02ae044c17b8c7b0c56) (ReplayFast.packedGroup 6 0x88606e90a6822734040068c1f022605e46368d090d7211ba089c1131a0a003460f8cff0a0e0b0a089c00d183e044c67f817302f205f462a8c6d17b604b4110409180920242093c5510aa65592089c113001a307c329865f07a204f425094210586003460f817d17b604f41e884a1088e05cc62a80390cc2192c05b9377187a037483d809322120c4c66b82c1025608cc989825b1975044e6828cfd058e2ffc63680bf024e31540898c3d15fe4dda089cbff18da044c1b4835d24a632ea089c00d183e037401c804b024e044a5ffc00d02f2307a163ccfd1a0a003460f8509058705e46364259a23a4ce2110d3130413097412d8c892b3e32ea093c00d02e6307a006c00d058e335c0788225044232eca1c8c88801b08241638cd7024e003461e80d722e603d48c880d7008633f41638cd7024e00c42a885530e9e1d543ad9079075a4ca41d88cfb074e111c08482cb05a643a4652400d841233f41638cd7024e00c4025911f260a1d549c2825917fe0104397877705863224157936301ea315406a800d03d2561ca06c5550aa600dcab042c3858e03c4330864b0586153c2aa81fa84b34c143aa804b058e335c0938259191200ec9a68c5501b20ab407a4259a60a1d54a068cbb041233f49c2911f00960b1c66b812700620abc9b180f518aa000c006934d0e5e00dc3bb8bdb04b207a2a06c2c719ae03c4a1c8c8926c6067c62a5385858e335c06080b5197651745ff5305841246441048cfd223e0b1c66b81270062194c3259079008e33ec98283c707921b0a982c031041233f488f82c719ae049c83c804719f64c062a885530749447e1d683bd076254a467f4209858e335c1048c6d260a082463682c719ae4c0488f8bfea6030d84929c26919cd447e1048c6d223e315406c82c719ae049c8b980f50e9e1d1c3c6c0b126ad082688f8c5501b20b1c66b812722e603d43a787670b86494c1048ca523360be43c6959917fe065c08b8353010e052c8a18d04a4a732ec163836519ad46be04180b9013145ce16382ad19ad447e88f91af18d9447e163846f99ae0d841b58ce7197609941048ca4858f0b1c2378c6d06d232ea683c081013111be8d7846e8f1b14ec68442c7a6020b1a237c2c708de447462a911f17b645cc65d92531a961e346835253a70a31b42378c5501b20b1c3a8925301e91e36237911d18aa447c5ed917319764e1463682c70f1a494e094889b19fd45ce05c917326711e369c28c6d054e2d946449253058e04fc62a911f17b61e34237911d006208e418b940d015e2ffc133933ea81b088c99c81e7108a182c2c85253858e4e1463680d118aa447c5ed846f223a017499c9173197608e4929538598aa447c5ed82c708de447499d917319764c0611c80d324a70a243178d08a23f315488f93848f1b01143c681651949447e9298cbb223e036423787512601447e09f82c7019a00dc23787770252047467f8c3d07a2419488f8ca5046a322412b928aa4a70b1c01b80d908de1d4411c925301ea04a408e8cff187a0f4488f52538aaa153c9f09252a70b315406c846f0ea231b4092930181ea0a9c5b2925385623222163c2c71976494c1b48c6ca4a70b1c65d846f232244749298bdb02f63402929d173267231548d7c16f1a0145ce2a7855504b2494c64442c788de1ddc8b98ca5058e2f6cacf91af19110b1e2aa854f27c23224980823922e611bc3a880f10b861734330864b058e0ac4a08808b18aa036407a811d187a0b2413d532581b24e12980d32526014cb615880f4a64b08e42a7855503ed4c06237877722e63294644924b17b646be12e928aa32333f405a80bb17fe492c5ed5173a65a33f48b980c1016a32ec1338bfea2e745cc0b282e7187a04743c682cb006241e43b09342a2e7153c2aa91731976099c5ff83f327c233ec644955b0446341a8b9c16505c20d6c673446f8eba11bc8c8816488df1d740788031194a01148d79325187a047423793010e5e45cca068cfca2e74c9461e80d722e61d741e883c528c633faa06c6610a9e155406080bf197631b411c93e1027e417a8b9d325187a1d7406b86530cc219642a8864b281a33fc984917328c74cf467d540da64a30f43ae81431026111c57f8d05280f14742505301987a15442a983ad26021aec68383b519f60e9c9b3c44710254c061d686530cc219642a8864b19fe0ecc9849300a65b4d9c67e5325a65a4c9465d5393815e4e02996d32d19ce170c2e6827d035609d29b3c3bd26521aec67f532d867a170c2e68273264b342411c8135235e329402280310d6e560c68383170d72087467f81290e5e4c9467e932b8c5e211213cc5510aa609e2992c6610a9e155432580bf017631b45ed93e120b546be65291af08df08742378d06a35f0b2c3c0934b273e322257fc4470aa2154c226845319fe2bfc67d519185ce0b2c9a18c3c8f1b01140218ca505ce30f2237c6b71a1108262378209025604846368c3d009603740c991ae841350343c682090436567c8c851e9801202628c8c04519124cac0ea91908f1b082410d80450a9e155416982cf187a339ca5b81ab034231b45ff8c5527c204ac3c69357265647a2104c54f0aa20eb46849407075a341c994820901a618bc9b3478d81624cb2237d46318da0c04a1c878d05a630f460f8c8903aa192c093932504360114329940d1a12)) (q (ReplayFast.packedGroup 6 0x30d23c0c04912360f44329864b22321afc31792728e3f11fc250453985f200342a7855117e630345fc8bfd05a6231c55988c50ab244641198bf6891b00342a7855104ce051c606803b0919149e1e884210c5e0e6c607448d92de15645fb439b828208e42dd8049267e441cacf831716ae25da17bc3d105760b1c05c8015015a319c210862f18f90aee163801505760bdc29b852918e90bde05d801518e214e469642bb858e02ec00a86530cbe0aec23d847904f2149c63842bb858e005438f82f707360aec6198531188d0e6e63985311a610aee28180b9015e005402c805d001a153c2a8878117ea319c637891b04ce0dbc22782bb07362c7c5ba87a507061f3c24647818a7614c46a242f7858e02ec00a82f68e3f0b1c05d8015024e0bde0e48c70858f0b1c5ef8015179e0bdc97c819b178e02d45f085cb824e11961e2930885ef0b1c5ef86530cbe15442a982f708f20f1c1d242f78aa2154c1d542c79796194c32f839708ca0b1c26b847f05ee135c1cb8015179e194c2e1865f0cc2192c6368bc703320634383854da9061ac405042f788a62f240068015179e0e041f88be10a6e0bdc92f42c7802a2f3c5f482c703362f1a163c46517960b1c0598bd51792016490f82a7056249545e842c7816a2f845f48015179e1494223844f17c605041634465802a2f3c0bc8be4802b017400680b7016232e400a9327178e246c1338beb17a609e45ef836f0ada11945e5871f179a036c2a685cb07361e7c98645cb84f22f7c2238453089e2fa45f1851d07a24a622a6c015016e11945e5805d264e02c45e38cb904ce2f4c48d8beb04f22f7c2b6854d001a0dbc02480ad0cc215443258bc90b96113c5f183d1220e50e45eb82c505f22f4415782d3144d1c7e006827917be0dbc04881a717922fa422985cba712204a232c0b7002a32e4993891b17d602c45e3826717a609e45ef856d0a9a01249a684648a9b00342a78551007625bc2ac8bd088cb119401c8221002a02dc05880ab178d1196a438015817e005465c8cfb04d20d746754015802a32e448d86530c96307c99586bc802b02c400a82791802003465c891b181a15542a793e117ee156401b80ad0aa20f442328bf3028e2fe42b68971220e0be45fe82d3156511961e8800d0162005413c8c0106de32e448d8c0d0aaa153c9f08bf70ab200dc02e80ad0ca6012c09b807d045a2fe42b6854d1e46107423290e10f4e302c05084eb0735153602e805b0f3a16320a3c04d2336441c17c4015828e00520a7c2b1243d051e02480370112053c8534051801a0e040ab856d29f1005602480370112429c65c8267123615542a793e100a2194c3308551002a09a440a871f04f2051c0d68b9128ce32046468c87014215b4673414781aa00342e5865f0cc2154461880ef186a30dc61f8feb02fa07541b7854d086213240a387809723003438f8559011232e40248037214e099c329865f0cc2153c2a8864b044206b408a948328ce049c0508c511852305c5c88c2298a302243299467014200342ac8049006e429c06a8267056231425c8c4e90ada2e42628c05900b603d43a787550ece1dec9af81eb18a232bc00484e902951c7e65c808904d200540248037214e0354133891b0aaa153c9f0805900b6312c6588c9919ea08846158d4f0c5e1c7c07a874f0e724e7c42291e48e3f30ac2aa854f27c248b20a3c00d006a153c2a881d50ab21c7c0a38b9092370f4c48d4015997202240248037214e197c330810301de09a46a580d51972099c0248059015a4c340828447024e005416b82d319d2335499e823902764424677401581aa328c65382d1267a328465582390029352e65c82690092099c2aa854f27c2016c3b18785231e352c1ae8ca29a9715542a793e1006e016c05682d705a6321c66a81d50472352c09d820500fa33d41e2856d19d1463e3c2835d190e4e7c6514d05a31e041265cc0bd0cbe19849738d050092022401b90a71972040c663817502fa03ba65ccc3906ba06ac65c51ef81b24d728c8c3b120f145ce1da9078a26f0d9c66d511f8a9e155464f93e1184133fe67f8165261543062a7855111ca169a684c5c30b9a15442aa822f0426419417080d3226d088602582209a0b02f405b8bd4988b04b408f8c449a030d440d94cff808e01146534cfda25a4d5a67dc0bf2691339e1a0843099af31ac631826718ca03546098c3305ae4a143a7932c997708f48364ca58aaa154c0248089005a197c3308193031a03ba636cbdf07f22fa262ac5cd04ed307e329864b0d852f6e08e951c9237153c2a8862d218105961738164801b563400645278a4e34b2358c4e3123511263588bdb0892113461f4bdb9a1e114c622476580960394a064209a4ba0262089c1070eca1ea4248400d9a02044c0068c1f02f231b4104812d19fe14ac6844209801a307c0bc8c6d02fa2f6c0b98c5504124cec88e8771016e044c28181c2991302dc9bb4c3d8ca6197c5ffc04b009e11ea237c0db020d044e089846f032e06bc636835d19cd11be61e8bff08de31525ffc113001a307c01c80df02a206a496390a688df003460f846f02f23402237cc6d08de340257fc04923dd11be08f80db001a307c0be8bdb0106082499d873f0e761d7c3bc8767020a0524165832906ce4d0466b8ca5264648cc64442c787a21282161c62f24fd) (ReplayFast.packedGroup 6 0x222c44f88ab8652213a44fc88b112a217c035806d21b20c5c439884b0b0a0c0c7cf4899a042242244ac8790b9717b42e5488b866a222a447c249068e4a32445c85f00d201b419c88ab11160a24452827f110e22943d28069007a01bc1c18f650e2e2254211840d1ebd222e19c88ab110719cc43fc7150bda1b8a42fc85f1132149c45583391091217e19a886b0a4e0cdc43c485b8e2e4602414c5f521590fb633683ec902b010c5ed47cf8d1e165c35e47a590b60cac19a87a48f4f21cc888886e8f4b222c78f88d48f3f0d0ca69475784ee41f4138471f87ba469a321c64321c9156e2a491308077156c346947306ae4edca3384f72a9240c438484d70e3e00ec4a2896112ca0e8e33485d914d900ee01d803d0746253c4c486692ab24ffc4b985d524110e8e20483a312a624f4a4084830fb10e8e33485d914da0e8c495471f92460cb4a0e88d48dff17641d1455b8dfe149c4bd855b115e249c43f81e70e3e21fc034803b00da1c54144898d0eae1e0613f8f128e3f149c4bd88af03ce1c7a3abc98d0a4e25ec034803b007a01bc269890d084625a41c1840d1e411c7e293897b007600f44c0890c8e0f092495846ff8ab622bc19b89928ab719dc01c803b156e23ca1d1c4df10510e6e1cc90868413238c29388ee806f020405782092701005e01b839b00fa1bfc48a84d7073601f400b83510e0e045c1d190850ab60e92383c6ff006e0e6c03e84eb12211bfe01b839b00fa135c80e8926806f0d441cd807d002e135c80e8037022e0e8c37f855b074a4214383896909b6255a383c4e909c6251237fc4d7092a0e8a373c66d22a91abe1d2847e8b971c54373455ba4da084435d82f487471a7c08b8479293e198c9094037873601f401b88fb09ae4074275890c806f0e6c03e80370b9600f426b901d074625042ad85b71271156e293893d0bca17f401d803d080e156a1d1c01707464fa426b901d09d6261426f839912d21abc20e898d080e133c7f246af8bd64beca0945cb89ae40742e5895709d624aa2e5c4e509d2250201bc5cb09ae40741cd807d006e1abc274892a8b97135c80e839b00fa172c01b86cd0d5e24c449a83db0706178442f86ff280a1fc45cb8c2f111d1bfe11f824328c22362357c4d7203a0e6c03e84eb006f00e401b894109ca255c26f89690392133c0aa81808b97005c9f4455ba34220bc33a87c3257e159a2a6c69f0cee0a4ca16453987062e5a293c6792a410e6e02784d7203a0e6c026804900960d440dd908f1286137c0e4896c891b013402586630caa0bfa232c04d009217442e3827a8737012402584d707360d440dd84e309d60724497439b809e013402584d70d3e11fc331835105fd0c9e96a810085770324ab4415782be0a8c8ec414f805e010498a41478bc2156a02cc0591faa0fcc7e7405987f20fdc7e64051802a014402c8c3302f6311a056ccc70166302202cc051002a01640bb817d18e90166028801500b205b40ba8c7480b3055c0288037002a0164056800d0702197c330854f0aaa03bc163814f18262fd406b80b5016631c463383d127c2246c0a38c630c2e319415880f50eae4d7a0a7c65f0cc203bc0ab805100b2153c2aa814102f60aec05a80b31a3e14dc1e884a1088e331c9f08c27029e324a15dc17b058e30220abc051064e0e6c232817b181219840288327073611940bd864b0aaa153c9f0905b016a347c69885550a9e4f8417b81271236309c00683810a9e10ec15d8d15191a055c99942bb81ae0aea232c01500b200346398c1317ea10ec06b80b501ee31c43a782f7024e1d6c99e8c6e87371554028854f27c2005402c865f0cc20b1c077816d04d2335a193c015064e319c6398c130182035c638827918de0aee22782ba864f014432f866102f605b407782c7064e1194603844f0735119622380b5016633046628127089e32f21cdcbfb1802172c99b4327998e02cc5f880d70576301a163c0370aaa154c57f42bb80ba003421d926080a3005402c800d07020b1c05c805105760bdc0938327197a319c61c8cc5089e331c0bc8c19252a035c1c2809713c50c9e19382bb00a2246c9959166864f0aec48d8051183d0bde329865f08ca11ea15dc051058e02e405780bb002a31c46018cc104ce32a468d8c410ca6170c32f85cd0cc2066467582ff0336063416b8d2508f21c1c193844d14f60d04050405180a20b1c05d80b9198202bc60182671952012400a8c7118820aec32985c30cbe19842a8864b05ee01bc1ea83c70d5e0e6c0cc8c8519d60bfc0cd948305ae1ae4692847f0dfe450c554439b858e02ec05c8cc1015e300c1338ca9188200342a7855119b60be41698ab3151a0e0c54c42f784ce15442a983a50ca6170c32f85cd0cc2192c99a9467031a349423f854c80a30aec16380b9015e0f4417b805117f609e40a086530cbe066c38f4051858e02bc05682bb05ee01441e8930080a30f44246805104720e6c026919b04ce051c83682cb17e600ec5f88bf70562513a1cdc91b07a21084317839b0a4d0146246891b05f2466c7f580510f02149e6068c010ada2fe2028d19b0cc2153c01d955f0a4e014466c88990606230a293c6612abe00e401d8cb125de33841698882891b246c1e886610a9e1544246852705f214e43c0803b007225bcaaf88c5113e4bbc3cec00d07021564a7c906305a6))) (q (q (ReplayFast.packedGroup 6 0x341265cc13d26f932be057912d272516ce3428ca70fc213743668429094a16c42d986f52a8e20da653c4dd107a4352652c68f0b2a19d435f4ca3878a4eea3d2c6730b2e3464969945721c61af41e881430f4932662fc91ca991b152415882a92836157a047c08f0145322e1e98422990f17ac2cf8634990b1b3ca7a4c7f8d4630d2636c59f0c6123a6348849511d1319e11a831698cb0d0ca514c518ff21f1c21f4c4189a6172a0e6c68d276d072e0e581cd00f930fe3888a8298731c448be456f8bf20e64275856e986b038ca0542d58f92109c9c382d508b530c63848816985f0cdc1968a2c9847036c0a44bef817208645f791ae981b4a2c158877b0eaa03d2605c687073217ec27283df08561edc1fd4017802e3422603c0171909088600b82209807005c8844c01802e44325fec0172769130e00b84c297f7005c91a47f3802e1fca5fcc01719491b8600b86e097ef005ca424bf5802e51ea5f9c01727bd2fc600b939a8e27005c3894be1802e477a300c0170c012f7e00b9494849f005c1274bdd802e50a25edc01728552f5e00b91f8979b005ca214159802e05625e5c01728fd2f2600b9408978f005c96e4b97802e50525c8c01721cd2d5e00b93ee8533005c14c4b1f802e4fc257fc01722792bd600b93bc95d3005c8834acd802e413255bc01720a92ace00b933082c3005c0b044bd802e12f254cc01723e929b600b9214949b005c8b64a27802e45ba4c9c01722d1263600b91708127005c0494989802e451a4c2c0172231202e00b880a9303005c8114325802e0c924bdc01717b925de00b906492e7005c830402d802e00b203ec01700f925be0a9834f219525a684690ab278525962fe868309be1bb4820936a8f37005c1e8879a92c30484082463b89b218ea22fc69108bd232e02388ca8ddf0ef437745ab8d9e16aa408c8110019255e27295668fa700cc3e949538bc251a24a7c503227d16b6336955884a716b4129494589ba2bd2217c66914d90e3e1c7842e8f57101c3d5494187a64302221c66d088524f62f0952e92731784a1949358cd24782498c5e1283124ae27091c881eb047407a492781b24d12222c23108890e9e1e383a69247085c9cf439f8bfe0e7a48ac34f2415244633b91da921b19dc95149098cee4aaa160c67705811a5e27c869691f71924325864d0c8e0af2479c67720b523be0aa93f491d71b3ca1e48e39dda50d246ec71b27ad23661e993c891ab005c1ea823b223103d606b80f4919702fc8c848c5819a50443a18289011a4b82424c3e510911bbe28286ee918719cc37448b5a3c624a2457c5b7132122ae1c18fd2914b17bc17e489f889e381244cce8907e63a4244ad01b256a4082447d179221e2082445c0170c06416434792e920d619dc57442c58cee0b12443c00d17b20f94675487f8856528a43cc25b235d21ce00b8acc90df114c9bb4725808a1c94102486b816247ba433c0b119f9218e2ac843b14990e261b783af0711217e117813b056a0c5a42dc02f01761cc242ac02f015e1c8a217c13d079a12843549395057a10bc1c6484f861e4942425c6930d850b0e1e882c2813b097404e4849816e4de23dec5f70f861ee420394da8f570f6c2fb83fa8c7f18fc777835f1dcd18fe1b595328ae700cc90d444585e615ca083c123020d10fe222863f087d1e9e00b807d220e08ec35f47a5802e034c82a91070d7d1df62f5859f0ef91bbe094844d0922445c4094467802e012c8a643a788ce014c01483a68a4f0b449a144219f6e36141f28fa8855f361c1f28faa851735f412e8f168413079c798406f89de1eaca40405980b237b46f883f11bd501ae339885a80d344ac0e1403d8bfe55c201dc28d0ab500e641d87c32a0d005e01c80170f4a00ec336866906563c7c104403b8072005c617803b00d20a54035832b116a00f49f9806e807b1e942938017052a238c2a4803b185e22d4342828b107220dc01e93f92a1e2372037c29511d601b633b887e80d70ce46454069802e19dca5a403d8f4a00ec366828b052a206c21388d88073005c01c8879065a3c7c42740398076005c617884b0f4a1b6c293886b0072225443985d727e620ec3d8946b10a900e600b8f1f109e30bc425803d0f4a149c435866d007651042698866802f1e9401d86cd10be1524336888b002e00e4424887900d2212c3428343051a1344431842927f21e2441b81ff27e61bbc3d340699116212486c88aa807b134443140399116223a00bc88b0f4a217c01d806b00d200e401e806d00de1084443885510920e0c3de91a11c86209c157902d1f220c5c00b887d21de21ba447c3371091221e21088870842223c19b88a4911f1e9421090a110bd221e19b88868b4f17d43094421911621242d3888b112a217c3d2803b00d601a4036806f084226242fa888f1196005c9368583113220ec379834121b223ba44cc7f71131223e34786070f4a00ec3428343213620ec41c87f70f1631fc0ff857d2a862422210c4210b06169c44588950f4a217c01d806b00d201b4037828910e6227c00b888f109e0d0494b954d10a9227e44587a500d601b418b884b060638ec35a8fa0884319cc2d3868f1116225442f87a500d601a401e806d00de49b418b91490e2e1084439884b10aa219c1818383081a3e3a2d3c88b112a217c2ab806d00de169c437888b1092) (ReplayFast.packedGroup 6 0x35c08440fb824a41cc07d49858252047472d465d823e04b470d465b80264efa328c3691e151926023917281cb039408c45c58cea41122deca5314ad11a602180310e460e7e3ad93670941042e0858469073e31dc2848d228217042c36b86d50a061ac4234c5031a7e1b5c36984d4873f1b5c369850309a9042e4c285031886042c1cf86d50cba17142de86d30e3a18d435b8be6873f11a432d865128421b5432e85cf0b8a192436980cf032a1c743708a390326045c03d8499073e1b0c82f905904f5042e62184690cb61944a10810b0a06315c0bc8a39093234fc2828d329473033c32e880b00fa08cc1608a3898af315c32d865128421b542e285bd0da61c7431a85a517e5315e36a85c50b7a1b4c62b86350e39310e6a3817908d2196c32894210c92071c621807d18ae126435e4c578cb619441ea83c908e9310e621865d046a417451c4985930a351c328865b08fe11e41e394210cba05e46218a3920ba08d45f94c438cba2f9a4c2c6510cb611fc23c83c7284219744c281791886202c5f34c438a06196c32884790daa17142de86d30e3a1ad431a49858ca2196c23c865d130a1ae45f3d0691471261628181770b7a194432d847f08f20f1ca1086d50b8a1924369871d0d6a4dfc31a90451a062f9c6a1898504662f1c64a4c05863610c2234c65b0ca204cc0a084788217349c26d8d2f19da140c69381951886450422384690596063c62b80db02161d743b48199180a021c0a54d2f9a4e140c8a084690ca2197419e91390cb6173c2e29091022e431c09f847f08f208bc1e38bf1130a031413b446988d206546768d270dae1b5436c84db09c62bec19f8aae88d3196c3288d270a064504a10847f08f20f1c36a86d30b8a16f42818d2f0d6a1c7431a828513090bc61788468856f19dc15b86649fa72fc41ea91bc8e8b10a4253400f80564b92003ccb50876001c00787449bdf0f946f74fcfa002367c1f28fe09f9b37741f98f689f7755f41fb83f11bf5364638486730d1a3eec7d54d719ab60fcc6c8428b9ae20a2a7ddc7090ce60674a92917a8b5f16bc8f84fabaa4a1c0223ec4090bee1764825835b08f93e9e215918b2a553e7e24a90be9807274424189d28c23176c3e187b107ce545c30846018e1e180234ec6770aa21a7495447a58d1e1e9229ec5410a7a07be09f80d110e507b60248c0280b703d43aa87410ef607bc0f6805b23d13e3e06d83bd02253cc606683cb08353c8628594789e3f034c316935a9e33035c9864eed889e035c9304e89828212822b4c34123b907762a7856928de009c0ee92469c4f120c4e584e12091084e0ef821294ab1bac6af8a549ad73eec78c85591f4d295652a89fe9abf357c26e84e113e5357e50384d913f92a8634286810d062a826aecaef09b22bea249c3bd092533de2858e4898a331446af80bf1ab9314605d80b71c4d2cc6025804d05e91f963f2850e93d3161459843cf872e46fa014c029079e0e344f44bdfa0924a5a52ac4e713e9294e52a84dd09c2294a52aca5909ce295252bca6514ba136452b4a6b8cda19c453547978f2e4012514ca37068a28a25e3c25d0ab216aa5d9cbb3241e2c025d9c40708122b2250cc5f50e3d285e52889f1065e2b82509c6911425285628485071ff9284ea5086bc90c70ac44314a09881a2c5a500c5c10b724ff24fbc035006600bc6b542d98d0a0b624f4c1dd0ad12766347859529b9228627192968ae322842b888b0929f14a4a9346b1a2861ac2014c02900560a92358c6b1129e2e3a4e4c38318a126de2ac83bb0b21268e33b8295274d21b641e8729176516ae43689c9069616aa436c86d14123bb450c8e8913d216ac19e89d919b22804a87896513ed21b60358e888b5721b42d589c890db21b474445aba1b216aa436c9d913d216ac7768a19110601ac50a8a090bea176c206886d14021374aa2901b0c821a043ef8c8514261f0ca62486d9dda28644368bdf09a227241a084191f6d24d614b81f68b5716ac50a89a3142e24d478f49a38b56220c50a4935863e27244418e888b5726dc2d58a171dda28643428343213620dc19b89a3065a2724a4c91eb1402051449a89e88b573c847768a19136e1a141a1909b107220ec2fa89d90bb627647768a1906861c5c67b886d0b5627245e38a01190a08fc9fd45ab9dda28641a1871719ee548c4f482911dda286434289a30b5651f45004f21936e3c844f48a0913920cb450b8eed14321a141a18eed1432426c41d87c30bea27642ed840d2a8a1854500950f13ee0da48ee4f2194123bb450c89b70d0a0d0c84d88370e4e3c8450b917f13d13c867768a190bea21b44f48bdf140255144ec4eed839a1c2477689c9142e522478fc33713453bb60e687091d130cb450b478988521e22721c677061a1afa5fac3e117e938ee346954880e301c418b415f8546057c1904df1944256744f04deb88520f741c191ff160e361c3fc85050f660f9a6c3c38322a247fa6c2c07923cd156e2f49096851f0a3c2ad4d4b89c213745b44d25971a43ac59a4d1981060522684c0d726893416057933899fb00bc05c907899f7048c1d9844f0921044e09181128b5f16c42d790248e8b4dec1f2874499d3036c0a54ce78a9e19d433244a7994e13742534cd9994e1374a4e4cd7912a470c8cb4cd585260b0265ec21924f61d2c05380070012)) (q (ReplayFast.packedGroup 6 0x3bca84fc999080a427c1948a44a2131b5c88486250c3a375a65dcfe9226232ea89cc64d0caa1af2898d12b1fd1401e89890070a0e14247fb51319dfa3c0c2828ef6a1c31b8435e4cbb82aa06140c18743019a1324326865521c21af42d18cbaa25b01e4a8f512b8dae05540478184a2331adc30c86210b3e0b042e9911783b60a82887d357221b4b44674510986d248da350c4c90b7e171c1f18bf528221a8431a408f8c36023a119c23323e5441e0198041136f088c4db50079ffe142c80350e79e0e402c2839012a1c334cc31686c49fd350747f4408f8c46033404750cba1724b32861c69305f51f6e1ef87db29ed43062418e04a14f45e43f08ca69fd342ac7f48af915da41c458c90a70e3a2b448bc83dd0fc2469c65385f9224e21f42184fe9a0e242ac8564d4b9a963fa45c350ada15a508a85fc69322c142b68568b8706822d1c66c8b22a15b43b41958341194e1f848bc89de9fd313647f450ab865a0ce44e2832d0672273c19c89c306724b2c4e050a79e0e402c2838501202541c683890a715ca2c145818af125962b62853c32d16e22e345d8842b0d060d043788837216e3492838d0a1065a41c2850c0e71609427e2028ad0a0e7186c83946378b7e171c31b509789d22bc2848c405168516be26e84290b5d42165808341175d41ce31185d28c67180ca6b8632a0db0f541e88634844b089c1128fa29a2b00341dd83af1a29419634f94a492bb2e8c1c18b32923324644ae8383120116a62d48d0b0b6220dc3794441885211027a8cff125363d42830c70921850a1e142828700f9416e7e48eef0a123ef2381c7e129590d3e1a7870298cb1a1463250558b3e458a826c6cd0d0246648775045a9262b22820c31300f940ae214902b290134a608b8d288b670d0c2d94d2986a24a7a62fc5df0b55312e58a834515792fae0068381265231ec6948beb18be4e5c62546af813649749c9457d8afa1aba676c40919d91cb62ec872c84d7098413585d2822b012c08a81ab0125409626d92c8870f16241c3502381b64c325edc15b17b5130e0cc84c2892704b424947a58bda1e92445c04d11152156020885482130474084465d824a1972161c53505852fde34b8bf6922b13f448a50178bc24dd2735c0792a6d2e461a88b90979b1b5c5e64ced880e2cda49acced1f79011e023893488d304742344c959eba39bc1688f588c7f18fc64a4ce9810e33a2167c2d1059e39aa7fecfa11efa0d7c7e24fe99a962e826afd005202e3dfa52aca551abe28427efcfff1b3a0f947ef45a7a136427c2d34ef99f320d9c77c4d6584ae096c6b24fe586820d0c53b4f7b81a24da27b1d29d0c293c4e7b18fe49af33dec7898d789fab0f542504fcb8ce61b8a7ddcfbb1fd255f27cbc0b50182377270fc125023e387a7b1c3f91bf93c4e7898bc71ec53e2e57a905c9f07050c2504f55816202dc6ad4f538c121c0279fcf3f1f01263632586610cbe263279fcf370ada3da2676c60f1f95295e6768a56997b02cc65e41e18d7e038c15e41df83be0a940f082749a672f9c69947a781961e9a79dc23523753ce630493ea9e1740047be860f20293ba616b944e9c5f09fc92c408d8d1a02349db4dd78196023a671c59d00f9238e7178ee08117022c051408d8d46519c28f9053011a0644305927d05121bf435a86b90e12182c829859902aa238a37cc4b309a9023627e851f20a649f4046813d094246c437c860b05121c2435c86b50b321bf447146f98c160a2435586b50a3e166437c86fd0daa05e40cb819b262e3ba463f408d8a3e1c2437c86fd1e1602349258dd6811b147c3848ce30a3e1bf437c87091e16414c305927d051202340c04f0ba0a6182c93e8289033613f426a8187011b028c04682769dd34a7c8c64e87a0b2084c162493580863a1a15fd069126a0afa76fcfb706b23e5a098c0dd0261375e67181809473010c51c4dc5879a473a072c13701c9238e26a88e31b89338e27e84d491c7238c6718f969b8b375c77b4dc39b8a370a175cedf05d50ea61e383a89dcf26649264ee38812230276fc36706ba3e0a671cf550c1e338a128c251006d3b6e2ec85dd2a0936ce0fa926b1b65315616f8c550cc939c611782df042528e60238a389cd3182c20494b899c70d8c1b58f8a85d73ba41ac8ee283bf077c17582a49997185c67185aa990700345ea8ccb178e320a2c0c4610b01396e72d8f831cee0b4c79f4e5b9cb639c41678e689cb70b4416b8f389c870b4416b8f3a993b154c64e4e1b817e010c08f939d271d375e76f860f1e0937161b383691ea5370e76d83651dc533b605e8cec94af33b40608a569b6715543324daf8ab2354e12b85aa93d327a45974a158086354a3cbca150f2d359e2e0824723e5354e0208dae815f02ec0578e029a0f365c6838e029a8f027c04c80811be5350e75a8d7d10923d92009c013014534fe026807c9a673b841b38f5886130b4c1844d2f8cee0c4c3614d279a4e34bc05d80b51aa534be6b380af1b89349e05b80bf0162355a691c6931c85340e02480c300f933b691e8dc31bad196e1e5865a992b3d6477083611eb921ae6ee8ee11c7221ac75a465b819a196a63bc3691df5315e203840913ad310e303945697cf0da41b28ee6930b04944c24a5781663712529c21320b24172249c50b09250b9e09a82e7023128e60208db28213) (q (ReplayFast.packedGroup 6 0x3f6e877879887371a1c1cd47fb8cc610941cc86870f921fec7ed47e5a38e1f92590c4091641422612186d128091e9638a85ff0f4916362ac858ca0e31014960504d87aa3bc2636c5eb18d912162158484a09713a42758b66a08b4f945a74abb8d0e1a2c55d403b8d1600ea007c675001d0ffe1cc87b90ffa0ffca65908c92af139436785fb12ad41060b3824ea07f181c9e34a338d06139c51950338d1e1654a6f50278a96413238cc7192b25403634184e7230d02d612380b4a017449c89a459d8cee402a105c20b0b3a505a805c3930d813cb609a929298030d0c53e49578732152c215904b12ae30043ef80a5047e1ff4796827a9fd31ef43ef4fdba8ee42327c4c3810b8930061ef90892a5509366008157069642a41268f889f370cd44ff4f8987c60f84232802c9f0b19b40a34f738efa16aa3dec5db0f793cb60ff908c9e0b409c01b83ea90371a2c148881a86c70d8c77d4f0183720b240da41618cbe194c0b04e7d9f123c0473e41618cc20584a414f0185a63d1277ec5bf0b8e18c2779c6b120253bc632686550d7d3bae6b69104926b24d47ae4e298cba26147144ee5846a07d26aec6612b3e41724b0d401108a08ec361479792c23bac1ac8ee483bb1e5c778400f801e07723cbc7971ab93bc63cb8f009d9f0cac99c4ecd83b64f8275ec48d13113a9e04180871ab5397675385071d9d37b602180411b6d371e2df85c70c69370e34989a29aef230c38e4d6d8b82172431a4d5d9e12141477d4d4b81b24e8ca264c5f86d20d747ae40e1a87603849714c058c5e1c72601c0d927464c924b0c35d06ce3e12168c2d112c12e8e4eb84071419177e2ef9490971f3f6c80685591e592d4e6028ecc953f402c74e844f1fe1292606d933c807300e494b4a3d8e524daa517cced2121279610882f4934719dc95447f38fe635dc12e8f108fe7096c12b8d6c8dd3033404544c995421bc2151c5e718bd0a3e16091770cc62fd426440b5841e09d204ac09517f602d414780950c9616ec3749070851f02545fd80950c9616ec37480b52156352c2a880a122ae31d4856835d15f22b44a588ade816b1fcc04ac0b5012a0a3c4f28883054611cc5c78baf16a62e9459b8a1107064c6c4d18145095624c43ef87b104a623aa151c9e51106230c2ea85c12aba28bc23986d3147a09fc0a9903f2192060c19e86570cc60a6c15182bd28b6160c2d386830d0a2a7a51ecb8b16662e8c5a8956f242e2c1a4f2c88313ca286458249e5945e0cac5788ae51592428458089e515b128ce2fa90b0945f28344ff89f513ce29544eb89e58bea1a0c85844858bea533c256428f97c2025405a828f02aa230c2df84c709ae11cc26483770caa198c44193550306492c20c8a2f13ca2b9456c8bb3208a3f446f68ef11d7a12144334a2f861a4804835916a93cb04c40d9833d13ca28661958a1093cb0cac3688a0d13ea279c2d589b5252e109c34185490cda0a448cc428f816a025444188c30b7e05542649355030610d41478101203204ec6e187bb065252e23ddca33066a271a04ad41d01290a3e9df902f004228ba04ac0b508e6025414787bb15f635745778b0d15c2120c8cb8ad28f770a3c23980e70f7627944418a1915ce2b5457588091589286650c84831dfa0da41b3835d1ee63e6c3a28313028a54c40c24a1995ba286456149e5851e220c77947bb91061eea147c473051e11644f2832b13f9279626c899d09060cac2d5919713c1267619589f088b30cac503428f868211cc147899d09ba329c3f084590f9a406c4e9c32b13c51f3619589d288b30d0465387cd0f8e1f84153917906561a0c26e85ab1806274422c866d2882513c819499d8682371c72e868309c21bc441c87a3133a46144d2c32b13c9267619589d4851f0d04239899d09ba329c3f0828f147a406c4f1832f14910a3e1a08ca70fc21374341842b22f21bc441c89a5051e3bde195899a933b3974441832906562672779cef30d42270a779c7bb1da60f74a9e4ed3937e0cd451647bb95ee2b8c56387bb138928f61948a3c9cbb0cac4f94dc7865616aa147c6d1051d2696520832f0b5502562398095134a2bbc5708b0d16262b4a4d2c09508e60cac4fe85ab13c22c4c4f84095934a11cc4418dc713862bac5628ae715aa17d420683830ab605549aa880f012a1eb41f44dc7910610645d98dc709063fda6e3c9c115ba2b0c3ddc7bb1395269623988c3110616e42df85d5065616ac4d289f913c6274c20681551b8e13224d2c32b0b56152419483410d9a1a0c27086f110721f244ce89a5084e19b4867881b02060a445d889b9191626b24d2c4e106821a0c378883b0f860cac4f689d102aa4a9c26485850caa1ef44f5499d934a2674645899a9c4f05542644dc788320ddc4554c8b881a389a63bd2b719152ec6149830d24021a4ca664a2f80ea01e408089928d430cd41958a2e816b3fa45f086a1016a1c745d8832d17664ab25d8cb711762428c41d87c3175a2cd420c90b3080e31da65dcced175d2d764f7832b15bd1a8605a871d08322d7205acfe917c2490c7f48be101690e4e18a9040816b3fa405a90072256439a05accbb16ba3fa40aa81850306442477b909f01fa03fc33b8ef71dfa182c36b86a12496198c32a84bb0866371c88c8041016a3c14361947525064a4c3be8ed31cba0e4c0198123136e) (ReplayFast.packedGroup 6 0x5fc9f0905d14c60b1e38a9530844303bc08a85cd0cc2153c2dd855521923f2c5318219a7c241720b2c0d908761cd2077c0ef02fe17340b285c317c503be10c86b70cbe1984077817f058e08dc11081b4846f00341c085bb0aaa08d48f942218cbe1984077817f058e173486482190d6e045432986590aa2192c82e8c8109a21c24280847b03660d441d242198b9a19842dd90c902fe3f2c65441158cc2045410c8221183e250403b82370dd20b0494046e98442045432586530d8214bc10c86e90eca0622374c221183e04544a0864b0ca61b042978231042a140c02882f7186e049c10086e884430454329864b0442246c8b3871b12c1088611082190b9a02442e185510aaa04ec940830d25da09d2374cbd118490886374822103111ba608a86e90431088610c81150ca6153c2a8864b0a2e134c29786bd182208f48ca841704f235ec233844904420f4e006854f11fa244c1c189328443194c32586bd0aaa153c1508bfd1901086608a86530c9608643608c1f12821c5c11b86610582346a10cc115044214bc0c28221022a1c6c38b8219108a17342e185510aaa346c18680fd25da0b1c13a4221822a086409d86530a9e154432586bd182208f48ca841715fe119c11094ff0a2e0612110c6530c961af411e813b1091086608a8219183e0f4c472894100e6107210cc1150ca6170c2e6854f0aa2192c10c8315062608840c0852f0d7a304448d919522762bfa110c221043121260668c11002508863308c5920b908665e8800d022a140c01a86530a9e16ec2a885550c962d9411081810a2e134c29786bd1822246c11e9195082e09e42338cff00a21124780804921064bb410c945f1a71088608a82210a5e060a110c115019a2d9432f85030ca6198432586bd1822246c11e846701de09e41638cff0402088428b81b4844306cc622821905c243a2100cd0f00190456100864b0ca60454360871b183e4a446034201822a307c330854f0aaa080415082c08403045432586530d821c5c68d41158772140c2a88555040204ec99189a7022a037c04881731a4e14fc2a381010d6e0c349768c5518424c7c5e9411584024c8c4d392f30a0615442aa818518661adc28c8d1b061a4bb408a8c3b109104561108131022a52ea424cc210ca6197c2a8855300a211e461b884907561122619c9a725e6080499185030aa215542a28d1b061a4bb462a8811987630dc40880510ca6192c35e83b9001a00d42a8855320f221243ea844727064e446398c3319f631ba68dc5cd0cc232ae8648c60934f08041dc85030aa215540be81710a7e151c35b89a7061a03f497682c7223e4c7c6228c5589ea04c2622c05117a730ec61249a7827641ec0808021134e2ace03880a2934f269c170924b0365269e61d8051223e3112408cc9b042e32ca100c3b90a06194c32f86590a9e15442aa864b17a231544918cab22ce1c5c40882351b664d2c15392ed17a606240bf85191566054c100804f180d080632f865308f2011400680350aa21124924923b1fd6517c10e8201289e30aa408d1670e2e19842a7905d02fe054c4cc89a716ba48bc19a88110b5532ae2818c550d6e307262acbd10772140c2a8855518aa32ac3b280511a364d2c976911f186e05d46124d1b995631548b387171a3532d665a8c269a37022c0308bfb190132ae62a91670e2e173433090c919533164640c66120ba31864cc8ee7134d31662e1865f0b9a19842a785510aaa4d2c9f092ed04ea09cc88582c698ab1adc2a381750a061adc0068c611a7108660068219198a495c60c4c5185c23152424c3b9001a00d44244c45986e309261dcc45190130960068035272231d2398c3b9001a31cc638873118252126a2f884918e50ee600683b70772346a60bcc3b04e52f8e9258274801300341c09329184200245e94bd1984a4d1a491c00d002a31446398c710e63001c5e74009808a003401a872f0e6244743c2820312460024647937b17a12f4e0068bd3195632a40038c169093003401a872f28be447468d8c5910922f8a677c00d1a62347c613800717c930760068d390772003469c8d2d185a001c5f64835801a0e046778c1d19d6221c41a8c6aa15b318c5e78bc718f503e621d80f88a7b14ec35e853d0d8132066398123186530de0228043186d086610f82191901407e033806108453fee2f692bc9877170c2e6950c825704ac6348121186504ae08f812b18753f76301918c93471a7c4d1846b203d18ce02b86329faf1d6c083447188e211ac4884f619f7a142c7df4f5f88e204c236cc6d9049218942e94d0f875e0ee468749738d3e0bea324c21d0c91207640e89730d8939ce7e68f70989b17046264e438c6e5354a7942cf9c860b3c73949859ec2142c7af465d8cba2612323c6470c9a11e2789c00d184e316c98c8d309c532ecc1a08a2e9c2b045c08883169bef3c4c1f883f71bed26164c28e29024638527e8cfdd1fae3fec1dd8fd09fbb0ef41db83bf1fb9338e67194169faf0ee41e08fd68937126c24c807c935316542e2499f9352268426e899ea1570d0c34291332575338e2cd8ce2a1434f94528509f8d0a55427c7c22f20f932ee2858f8e945f28bc65d4c9d877a12421d2cc9d0d8634341d25091a97239a62818e6923f501c60398070a08f1014594424da6d6411c410416782ce0932436c86d2145)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x364426880a100a2130c048899f09ba0cac5184093800e024c06f86b701ce34c46a08c0701de061c991822081df0034330854f0aaa4f840bb88f31926218c61340e78d6e16ec2e18635002a35dc6988d1f262e331c077835b0a0a33c437e8d3c81bf3514049c007012605ec5fd865f0c9605e40b785330d6e194c33086590aa208dc82e8c611b221344050805101be039c23c8475022e0e92073c5bd14aa0cbc07340df801a153c6a48be9178e325a049c0070b76192c371809302de05e40bd805102c21352049c0070a0605e40bd8c1c8123332466f835f19e5014632986590336065c4c640158392001e09382190cc2185c0938219000e15e435a8015009a0be40278d15001a00d401f804b00a204ac397875129ca4c74027804d009619842a7855128720b1460d8885113a228c3ce8feb19c234246154015802a08640484015802a08640b9817d01be2434161809285f30be4114821d19410be6670821b19610b0e093821904d21cc206fc015000e049c10c80df02fa05cc2bc86b524aa41ec1dc82f92336308416188830ab22fac374800d0702153c1b3833520c616aa374c2c706ce39a466d42c3802a05cc68d4015800e15e409382c30432049ca1c8c1b0cc20b1406f86e91106424489b80148dd3049c10c86e88e634d3c635835918d11ba65fd94390cc20b1463040df800e15e410c81270a562e5cacf86610582502c01080df282206122bcc1270432194c32586bf123615e402780491a5a345c1f98c0e8c2f567c1604579824e192c10c85bb0dc61984acf82c108f72fec6304219800e1ae46a28219000e1ae435d932302fa157210cc1270a9e1554330821908f51576006854f1a9e2fb45e38c9a8ab30f44294927e88f7049c00381432326495435c86bb21b216ec32586e3001a0e042a78c2d1936157451a82b114d10bde00683810a9e331c6a08c932b1e354a093c007024e1ae4aca42c7801a153c52594af147d0886006854f1a82324c5e38be4824f088463e4115a4fa0a22077cb51001a153c4ae40158cc20b1400a409d99b632dc3078ce0812331d41b38cdc802f239463b4007800e56540038c1f0c96194c87986c0802b31c44469090800f153c0039323002a005c0b88091022a459a048c015000e04ec00b9281061a15442aa92ed0122170c2e6891b04e9005e00b8185002a001c991800d0702153c07786b726560274631861726a216aa04ec01701de00549958369198d005e003801502fa4c8c00b86b70a9e045200bc007002a05f499185cd0cc2432409d86530b76192c35e8c110dc6246c00b8ccf1966049c04e80fd18c1049e022800d006a012c0278c3b04020da46278bcf1aca2fba08ac3b926561cc204ec8730192024a00ac007264604ec08a800d0a9e15442aa8553002a037c94082a7061a4bb4093930702e22464016807f1a3e324c5f28cad07ca0272093c00702e600561638185058e001c991800d0a9e0bdc35b801508f60ee49908bc7024d005617b86b7058e001c99181150a9e0ee400a87090e2a13442bc8559062603f404993f70e6115662a79323077204ec83d8369190608e48c993f71a0100560039323058e0bdc35b8015077300342a790ac802b0454163800705ee198499186b7001a0ee401a86530cbe153c2a885550aa6192c00a8d1b061a03f497684d512323084a418093005a06b403f8c3b186e1cbc1ae8369223a320c1348ceb26f62f6217bc115058e4bd433085bb0c961b8c00393230ca6003432f854f0aa2155426a89191a36520c18680fd25da024c0d68810858f0bdc1638c7485ef0ee40039323022a003401a854f002a03bc35b82c7260e34c46498d41025a088c2ac895b27210b1e0be8006824f32442858c8e81df001c0be8d44800f0b1c63a82c703120b1c5e8800701de1ba400a86b7001a00d4329865f0cb2153c2a885550c961d9417b812719fe080441a82351b664d2c9f082a725da327c39a48458c5e106241ac0ef058e054c2dd88c319011cd63978751001a34c46139287188d1ba66a282c7858e1ba400386530c9618bc4b042c78dd21adc16380ef02ea00341c0854f046e332a374cc7d058f03bc00381750a9e0b1c35b86e90e2a08dc422873186d2320a374c115000e03bc2aa855309aa2b34170c06700c2106a163c6530c961af4003891b04430da466740ef83060034330854f0b76192c07786e30d6e08dc82e822118e6304c63d886318c5088607785bb0c961b8c35b82370cb2001c329888312c2197c2e1817f24960454817807b1b0a198482f8c5118420f1467f800d07024cbc5e88035002a1cbc3a8836918324a549318c5281df001c08a84d501de246c8b38009180903be330864b0cbe194ca4185cd0cc243242e185510aaa32049a592ed182d00263878418800f04541dc8007260e0024677800d0a9e2464a0680d5196a34c2004cf13000f03bc08a800718f24bd435b800904721be438a828900c2301a004c00d0702153c0ba823719060da4665400781de0ee45e88115001a153c2a885550aa6001c0ba89230e6224641ae8acd183a135435b8715046e357480c919305960024170883519ea221c4f44007877200340ba873106d230646628cc1000e2f52077c0ef0472153c2aa822125ea05fc9f082c70cc241742e68caa88f74d4c5e7422181de08e408a85cd0cc2153c2aa82212192) (ReplayFast.packedGroup 6 0x3fc118941d08521a1489394a2846303fc26784d3283a194a07fc0ff283a4bf207fc333283a0aec07f865f046229e438d86770f9e1cd42a28417082a0d7c274870c846350744cc40ff8576180c38d89990cee1f3c33f833d0cb2151420b84150e2616741c986570d8a1b8431680ff04620b1488b82728cff1c6c33b87cf085219642a28417082a167433f94a2866750742678333140e0cac57d433385761c6c267864b133219dc3e787650f3a151420b841506be0ccc19684eb15c51e763b284d706651d961a08c00866719a4199473589ae13d4386465989ae13d432c47198e3616dc38c83cb082e1c4a398d4c3036d1c66636859f1fc617249e586c52aba01c4389c5b70efa167c1c686c500560e4c77243338666179c2f289d4866747dc86283328e1b4274264465995424742199c68515510aee61c82bb283a0ccc26784d30ca7508c57c4333a83a0aec2698333178a2d7c58a86530682196417f8b828cb310a434194a28ca7134c15d833316be10a4a0e8bc5157a312c34294a28667507415d84cf09a6196438685f505fe0ccc32982ff14662bb41a0911b0ba51c3632c941d0576134c58c90db2406511a32cc4d3283a0aec876865908521c346328a908e1b196426982bb283a43b489384e90ba5196626982bb283a43b48938b1b15362b7c1ee85db0d0a4fcc195883b0f62553c2748f048ca7410c591433396361c7c5a342bb899e196415d8b9f046e133c5a58b292342209c816833321b22aaa199c5fd25750aee32c84cf06661c3415d863505ff13d440f86630d3e045c1a894bb05fd18d6196865329ce209c81690a315c50aee57d8b2d169e411431a8b6b09ea0aec2a246358cd2539c41692030c6a2974a638b9a8e1b4364199c659099e5074371865329ce209c81686e92ac60ccc4d946e9a7e629f2371c32d15f51b661968ac48ccb0cb456a42bb86a2045c15d42ff949a083417f46618cd21e7a32cc659283a09e613c832d159d09e62f2832d04f11966abd86588cbf0cb45614659a83a555c32c832d15a5196633494e7105e1f0c1969451139d0c1e40b851920390b66183821d05b1194e334864b865a2b5a31ad3ad24da2e542c195528ba7174c80d462b8d1e335a30bc59529d5174e3f0883d252d17366448d7c8b87079c00b45bd8da617bc00744718bb617a451042bb88ee0aec0dd4007800e11c22ddc0071345163600386d88afb001c7964579800e375a15bc007056d15760038dc28ab3001c8394555800e4b8a070c00701c1023e003808e84d7001c13541e1800e07822a9c007252515460038c348a9f001c63f454d800e231229ec0070a99130e0038712890b001ca16447d800e39aa22fc00708bd11ee00390a888eb001c488445d800e1172075c00701d50ace00382b285cb001c17242bd800e0af2236c00727291126003846c883f001c90643d3800e24221dcc0072585038e00380e2874b001c2e94385800e19921afc6910b390c264ee93f313590be62749077083e54fa17bc4e921f641da16ac5c10b9218c2163c02500560f844bd42c397b6520a155d07f224509e685d8b16846f0cb457b423184623a1a0efc27706a2077a116c4e709090886111858c84331c3438c420b822e4192050c0790141024e090809280a3126402842018d062aea05ac607016907ee16f885e82cb181c10541618cda405a014c64f0051056633b81588257136c23e41278cde3232077c68b05a901a6096806881cf16fcaaa40df806626da056c66d1bd5028603d8fd2813b13947d3409384360c22048c3b31dd901463238a12802f19b46c340158d0e21fa006c0d307a22ba2003c00d00a201840338015002e001a028c051001a013c0248d1118120fcc68f40518b9a001c00a800d0a5a013403386530b86197c744933528410056006804f0096001c61e83d30892173402685c32669003600680071136005200bc5370835003600a854f0aa202440068017183d00360498091002a211400a8007180e04fc068887300a200342a8855505ee4c8c11a934b030e2fcc9768bf9075a327c98f8d3118b6309c056812902c9024e00a80070ca6192c35e81ef0d8102460288015000e194c32585250a790146048800702f219848348bfb00a200540498c6111063dea049c091000e05e4330906917f616ec0494091800e005406885bb0c9601441e886b907261b8c23d4051800e005429881bf001a170c3258bfb02de05e40bd84c300a209e46bd953902c2080405086b11a6a33cc6148d1318ba0c6c094843b01b2498456c886d0709005606f959f000e005406f88d5013a02442dd88c317f61984160800d0702153c66e8d411926563c1558a3514d1037e04880df013b024400a86b91a8902465fd8007002a194c2e1865f0b9a154c325852d02de05e40bd809111aa130c0288161013a220c56d807b045a49f413d81930af90276003852d09a90246003817b02f200341c085c30cc2153c2dd8555012241a40fd8c1b01ce1ad431a8c8306ca02749888a4281cf001c0bc817b012216ec33090690127192c3718c6081231ae435d82370ab9005632985bb0c96024c3608c1f01222fec06f862b002a35dc68f8c0706ae2ecc62d831b19e1037e66e8365198d02460498c1f0c96194c36090f30cc2024c003817920d205ec32586530d8214cc60f930318360b1c5fd816f18c2)) (q (ReplayFast.packedGroup 6 0x39bc0d08c5e801707247be800b1ee214a47bb85171efe1134770811f0a06027c71c80d71e321d6c3b781c300ba044a04fc17302fa173475a400b80163df40be8d7d0016072477080bf023e3df428181c30ede1dc43ad911d051a4dec7b2937f1ed20c147bf886f013d0c167be81730a2a3ad45248f76851b3df4041809f82e63ad2005c1c91dc202fc7be811f0a0633446668e3901ae0c146be81c326ba1dbc3b887750e8e1d6c88e87510efe1efc986934301ea109c165868b051a551c3388737101e1f049c98ddd009200ec240843d076e0f9470d937b013e104c00585dd070e5122182ce3901ae072477080bf1efa140c6688ccd10c63ddc28a8f7f10e64bc49bb886f26c24d7422884551ed20a3433883c70e6e1f0421e8e1b042a0c147ac81431a06217a439c8731ef9218e0e48ee11efa140c431887382ea3ad2431c4811c72035c05f937726ba111c22788532a69217e1fb8ddc90af05ac71c4853a3723da21cfc39f0edd1e7e3cf8f1690930f949278f64908b09bc79b4835877a0ec41db882d9eee3da47b28461237102be0578d07015e351a413c8991b75207e67b8e4c90330ab4a274811843608747d147e59b4235a42838d9a8ccb19dc5eb8a99067a1992385c5ed0e16481a32fc5eb0efa19d438d811b20aa197c72391ba8d931254348871b0fca1b243268bff0d8a07244088639082a105c4c484f50e25204624a871b0fca1b2433b86c50472385438d87e50d92193424a869109ea11e23f2c4f50f9a168c2d28597092a1c6c0e585451aa22bfa3e6c49509ea1b623d7c0591b5210ec702479fa0b2076483e93c68f3b0c6c61147659d9e34622c0c68d20ae438c11d958504ca160239ace911f320b4c7a547199baa0b4c6de4581a39a18142c047138076150236cc04b22b91a5667386750ace516c1598f3a86bf0d7ca0e8ad88cc351cc046435f8656279a184c69109090bfe85b94ac850309fc14089e105fe05141a689bf06121b6217fc27f05022784a39849706ae182413e82ff137e2454124909313aa029421585f709ca0f7c25687df0f720ffc1fe89db08121a54a1f89d685ff0bfc184c27f05020d8c4f042ff84fe1b62140c27f283a26fc140832913350b6e24a81c905fd0a0633084971a5209fc3058309107a1ca441c878b283a26fc4d682910d0a27441a08661092e214c42b828106d20d9419682db13be543c03589d513ae13743a2835f0a22036c0918fd727a91c362168bf52149198613f84470d061c3433089d50bae277c8e289d08e1b09fc22389bf0bae1b6619689de8cc309fc22385d702c6277c19b899a8baf50742eb866111060cac4ee46618bae1c34330867f86562742330c67f0cc21b6438b95228db30cac4eb4661892e1a0c330909b10721f2433f84e120a20e5c19586d90b06134417e88a50b7216ac9e3858513b51c3624b86830cc2426c41b88390f9220ec3e185d70cfe1b3441489d1084e01ac4eb84e1219e040c38684d1114a2ec42d589ad0a9219b440c470d9052275c36cc4970d0655444ea467f86523bda2ebc5d709a61c5c33d8ed28baf198424b86831592138437888390f922b0c2419087072e220c56785d7073210c22ebc6f110761f0c30391bf278e2b2c2c185d72a3119960a287448cc30d04a0e84970cc201ac5648665275519860358341283a125c56486610ccb1a0c2688ac32aa22b1a330c3410686507453b833d092e198438a8ace8cc311cc5658ac90dd6182c4e585f50bae35dc41d85c10f8643e44df92b90861197e349871b0b6e339c6e291608cb3507436c463583464a7a24bd41d0f9a2b121b1c70903990d7e21484dd0fc90cce85b9480821f0a4c9018d23021e3f52179c409204909e62ec863a846f0bcc7af42318812411a116c11f01bd055e0a2822c81ff03fc15d852b0a2a14a40ab84cf21b212545418351046208dc3718279163a2d24203900484f30d4433494e7105e209c3e190d72a562c9420390b306c63ef211bd57b0c6908c61188b9f16c22e141998b428463412c784835d1f91055e07f82bb0a2a08dc118815728e108de61c84cf01fe0aec24a823704f20d7caab849506be1b8c334832d15a6239c577435f8bea1984325865f0e3e199213cc49504f22a745498aa7155e0cce33488e684f312542fa8279065a29f49658a7a84f32a2454b871f152908de13c823681ff03fc24e8333093e0a1a199c71b01fe14a431c86bb1a650b168e78ce68463054c1a581b682c30e6404e40ff80761c6c90190d9133100ee15d803b0d1a550201dc4d3099e03fc1188ba1057600ec33b8b4516c61c6c3e78161203654ac26b8b87066615120b0cb63168a1f7c3ee87b10f46422c58c815302c21c645de403b89a603fc1188b6314ea19c42678ba108522d148af82bb0e3600ec3d787dd203654ac26b8b870a8a23a42008953177900ee38d8a7515821a245e1859722221a3c3e786c526e2458424b8bbd00762e1a118c0ff09a608c454d84cf05760b1433b8b4d0e361f3c6329245168e13d47cf83338d92105c6a886e0858b03fc26982311536133c52783430d0a2d3463294f7084a491441c8b470f1613d434894b3242108c607f82bb099e134c1188aad0e3613a4a5687df0fc21fdc41e82c50cee1f3c55c8c99067a0c7c89342c5952228ac16289bb0e3214e455a42c5950e0cbc4dd423189a6) (ReplayFast.packedGroup 6 0x29c6be8c890e7a111c1f28cb91ec9029e0528ddd00a6030c5f88214813f031477080a5013e3772052c0c51dc2029475a80e9034239bc0d48f7f01ba02c40058f7d02e605d471c8d7d01020fdc7b883d1014e3e0c2238f192a2a1d7419a92f681d3031462f8ee081bb029475a80c51dc203747bf81a918bd03760628ee11eee04b428380a51d6a3df40ba8caf1af902960a280c51dc202946688ccd0f1a1d2c3a487530ebe1da409781ff01ba39bc0d9811f2046041419e868b01d238e4931944d0f1233a2074c0e9014f029c7ac40e9818a3b843c6874b0ebe037473781050596408c22380db023e04bc3a387490ed244740588041020e219c33b82b91e2e00cc3b280e90d7635f47c081ad04461c8a074c0c51dc23ddc99e8f690a163dc497593d281bb04bc0628ee10f1a1d1c3b78cd30266053c0d78f7f014e3d640fd80dd1eee04b40c540dd81ba23ec07482f10709062e28394bc829f04cc09780c5028a02940dc863f046e037466981fb05ce11ac2bb8384826704bc0628ee10f1a1d2c3a98e39024a513415381330c7e04d49b94133818a3b843c68e39024a1d2c3a9944d054e04bc02982ef05923d649b18f1720ea329482c412f818a3b843c687490ed21d2c3a98087025e38e409280d9289a0ca40a4412f814a09c41a88f37018a3b843c687490ed21d2c3bc80870162029c7ac8107056a0a9c33b82b91e2e48cc0978e6f01b60cac0a4412f818a3b846698131035e111c224845f1efe3da47bb850702270ecc03440a7818a029a083c13b00a60c5a082c11f247d03160628f7f033606741388107088e044c73780c51efe066c6ee800b020a00ac05a83ab1ed2113c7bb81331d110416026805317e6041c0898e6f018a3dfc0c88eb501b6066c6ee819d0086014c1d6814f1eee048c2278f69078a0f241e18f711f023d947cb803526ae1d2c3af812f279a04147ac822305963e3c78b8d6704ed053e0628f7f0336062a099c3d107e63dc2083c1131cde03147bf81911d6a036c0998f77020e1d843a6819b1bba4e4c1714133818a3dfc0ce819b00a605040c5813301a20812099c0c51efe066c0c580530266013c5f94133818a3dfc0cd8e72818b014c0a78f77028204cc6ee80c503da2fc47b8821587e23da2099c0a5029e3ddc099818b87a20f1c739413380a62fcc0278132829f053c75a816b038a062a0a7c1131cde113406d81070eba44743b483051afa020c0a78149033237741958d048317063c0c68ddd022639bc0298e390dde3dc4068818b040b34fc1384053840a044c029409ba2523c62029ce6f01363ad40298301031e05ac64a88191c71026e029809b014f029c770409b80a6044c1468e6f013637740cc8f5d05a21d743a88769029e35f40bb89271c71053e7ae81131cde020c3ce409b80a6044c7378121051a0854039807b00160c146be831b1efe06747ae82d10eba1d8488e814f0836026c2018f708637044c7378f7d02f238e40438121055a54542728d4a85c70c146be40a7837e029a102c053014f0c046994053814e08140298f691ee20fcc02ed24b1bb9014e7ac823d014e06b411a8f17006601cc03d807712ee3cdc022805d1dc208147b880bf042a014c00593910a12142c7bf8f7708c23e0a029c07300ca01ec08f812d024a39bc7bb8e3901ba26240294205814e01ec0058f2282e305c475a41ad9f02002c1df83bb1ee23cc47b240a79eb20174770823d1f0235f405381ad1efe06bc0d48e6f1d6a08141e083bb076a20b2102c21500e601ec005939708363dc20d6cf59047a3e040d683bb076a3d947b4837300f60e320d6c2151eb208f47c0807300f601dc4bb8f37008a08d478b803300ba3b846be80b7035a3ddc053820500161cbc88e8f7d06363ad40d081731cde11a471c42059dc2047c09681251cde3ddc71c81af05c606ac06e8f7f00a604cc6ee41ad825a0f042839390814f3d7402e8ee11afa02dc11a8f17006601cc03d807712ee3cdc0ea8045047a3e0410a800b19a6029c737811f05ae080c39c87850e461d8c1e083bb26863ddc7b2838f1c71029e10a807300f601dc4bb823d046a3c5c79b81d5006601747708d7d1eba029c6ee819f1d6a06b409681251eee38e406e831b0e7e1e0c10182050596014c79f431b9afa0a2c99d41ad842a01cc03d807712ee08f411a8f171e6e0754019805d1dc23d740538ddd035a3dfc05b8f8100160c6c3b981c30a0e14247bb95271ee10c6e02287830e6649c4101820507823da4165856b074e3dda053c0b71e6e01147c08081014e1d2c3c18203040a0b2c16b856b1e7e39bc1d38f77025a426202ec1131cde08d478b807300f601dc4bb8f3700ba38e4606828b060b05ec7be428d822639bc06d80d710ae3ad20c5c3c502670fe47b44113832a064c6ee805d1c7204cc7ae818b032e3ad47bf80d9010e071c18d81490ed61d4c4938f5907ee0fe47b88f69078a25dc138405d82f23df2005cf7d00160724770400b801639bc02e809f8356317a02ec1bf001639bc0258ddd00ba3ad404f81131ee2145c29481b900760b8c699411382fa044c28a83f71efd044e2008d7d037e002c737804b0a063ddc15d812d1e4218e439e88490515027e6ee805d037e140c435809f1ee20fdc7e68f7f26fe1454a9a409f801639bc02585170a523dfc01d953507f2045c429405d8016))) (q (q (ReplayFast.packedGroup 6 0x5e40b981b484ef09dc4b68947278224bc85188370e4e468448042778092012c10d81c9036a054c11bc32d11bd086e024804b0392544a10bc04f00964f120fcc33d0919016638b80590e2a07e210ac04d009215b46e983f31e95081602780491fe6383c1f9900283f3013c026870912da264420481ed130e07e47a58fe7073215b44a190030d6a1b620fcc4df09b6250ca87895883db1a3c621411d92761a5c4a840598e2e1c54027804d003e0124025806703da04740fc93c10d221b64a1084810d6a1ae4212866305f60e3402c91831232081445d8c65122d081610288ff0706252a102d48b18ca22e20fcc049009e012c413806300ce1284702886903f610247f3844f10c104760f68061009e012c0328289023a07e42408477040a09fc4b1420584fe07ee49d8483124107e6030806505121bac0f6811d009e01340248e050d6a55cc13f93cf2782258c4908799207625420f6c4e309d613a449793c1128d04760278049023a3d9a0f5d3e5125106b618690c28323013c02685ff27b5062e2fb950a82e3182c34687091b22053c380808d0b0234ca0a7c68d0e124812099cdf721a504be0c2857b031104766ec83f31ed9044e31283a48213492c0cc81a502fd041e33b8af507090416206855a81d31ee43de8821086103762418ade81af4dac56f40c58bee0f6c20383fc818717942fe84e3224620bc3d887b9205200dc8ad40af985e2912052c42907ba46d204fc4dd0fbe20ec32184a481370aec29f40698d3e2ffc26140539ec23bba018c7df1076208a002c0311b9600140bd8e0c800b00c46e580c51ab601a46f1804f1bf601346ea804b1b7a018c00e8dab00ba373402980051c8a07e482b8e130ada319ca1388a3066e260a002c01f00ce0e446d5804b1b7a0a9c07a87550fde01346ea805d1b9a04740188dcb009e37ec03280050aae1584709821d0ada0ed467e858b0016182c56d4053809636f40268dd51ab601746e680311b96018400e806500a60a9c04d825b03ee002c2db828880a7012c6de804d1baa01746e680531c89026e0278dfb1be60ebc0258dbd023a356c07a87550eb21d043d480af11363824227843b091d017612e8c0c80a7012c6de801d00ca155c029809a80630074032803100ba026e0fa8dcc80bb00c40258dbd023e013c6fd804d1baa018c0328033042e01746f9809b29ca36ac02d87550cb6232c701409b809a3754018804b1b7a356c12e8c0d013d01760268dd5042e00cc0258dbd023e013c6fd8005075e004c6ad8f5504ba1cbc606911d1b56383499d81731b81004e031806100ca019c009403180c6018403280670062004c7aa4031854e012c6de809b1b5603d43aa87a10062047c0348de3009e37ec0268dd5003e192470980a51b9a49946f980c30aae01741c440c3803a34da052c2a7009636f404d8dab01ea1d543bd8031023e013c6fd804d1baa018c0328005042e075497f81eb119641e46ad85571c060ebc9b28df281370a9c0258dbd023e01a46f1804f1bf601346ea801f00ce0ae46e680a50136356c12e87d3075e0e346f940a59eaa026e0be8e0c80d301340258dbd0e32026c05280c300d236aa061c0c3018b05e470640c386ce372a053c3650015026e04d80a5854e53941568daa8137026c052804b1b7a01346ea809b014e1e4404940a7809e37ec70183b1009a012c38c88431b7a114c708844f1c12375410d8121000a232c83c8dcb0a42230420788b8814b380c0278dfb0096013418082f51b7a114c7088dd504360484349809305f61e441498841119606746e5409fa9ca36aa04dc04f1bf6012c6de844f1c12019c031844708a6501c7084069a442042202ec43b0d76382202dc2b101e9014e12e82b100b5002e00580a51bba01a47b88ca300a63ddc04f8e6f014a377404d8eb5034e3dfc22680c51dc2141c02e8d7d016e044c7b4409b814a37740348f71018a3b8402e8d7d00a63ddc04f8e6f0016328c7b4844f01363222034c05d014e44740298f77013e39bc0628ee100d23ad46a18cbb088e113c429406980a63ddc1de80c51dc2142c02e8d7d016e027c73780a51bba069c7bf844d00d10176052805c814f027c73780c51dc21d7405380c31026408c0b88e388187027c737877100a63ddc0628ee1023e02946ee800b089e3da46518f71017e4e62053c0c51dc235f405b877100a63ddc04f8e6f023e02946ee81c30137141c0614053818a3b840528ddd0136014c7b885090185014e06280a51bba014c0f6813d02863d6431f8e39014a377400581b11efe328c04f8e6f1ed2114c15695148137027c73780a51bba014c04d8f7103da04f40a18e391eb2029c29393431eba0b4c42240a7813e39bc71c80d71eb21d743a8934481370314770809f1cde047c05f80a71c72026c04f8e6f014e38e40628ee1017e02946ee80e9034a3d741b08f59028603747bf811f0016114c7b481c3078e0e7a074c0dd1efe027c73780a71c72031477080bf00163ad4978936110de4ddc7b48447078e3e0c1818f5881bb027c73780c51dc202fc08f8043014a3774029800b034e06c441a8eb51eba0bb41b0936126ee1dd47ac82cb05ae111c35d905302863cdc7c08bf10ae61e7a053c0c51dc202946ee80a701873dfc0d88c5e814f02946ee80c51dc2029c75a81a518bd029e09e80c51dc2027c737811f0016) (ReplayFast.packedGroup 6 0x13ec0f681eb126e247c4828b1312e107b64a18929121e2c4c4be41eba1de48ac41e891d120628f4499415792da257c1af85df0cd24312099c01500b200c400d81330db61c740df804f007a135c00f806702ae13ec1c685b703d625b448786dd12f907ae0f5835f122621b447c41eb8cd207ac4af8901055643ba0f5c92b092e1b744994157809e00f426b815703da256449485ad06720cb40f588f683db1a04877832d106e1c9c8e9833903d6237c8e888d683d70074032831f03ea3dca0abc33910e104ce02786db0e3a00f4a70815502a652a40a284d7007e04ae19688f6807f0cb487787ed11bd006e00a84fd0e1e005437b86fd2aea1b54018805909ae018c03284ff02561ae435b815705960c5c099801b12c625fc4a8803f1275006e00d801f00ce17642fb843705660e3434a81eb23a635ac41787c306b618520abc01509ae016401886fd0e1e13fc09586ad0dee0184025806702ae22fc94f8ebd083e224c19888de82af55d4025815712fe24dc4af88c704f24a7c33588a282af012c0ab88bd253e0cdc448415780c2012c033803f11824a7c75e841f112e0cc4470403f87321a1c2fd83df007e444ca95809d0fbe1f8424484870f721ff441883fb1066474c204840b043a211c2c8412baaea013c5988157119222f446388c1117e3b8c1cc842b02563eba0abd575009a012c72d813382ae07b4099893b081224ba0f6c947081225420abc97f0812257a099c1f907321a2c20481fb0139047602680490c0609ea034c019003e12340344031823a04cc384815700b2258c4c8801903da01840248065120e08541448875014600c44a88707065623b2018c5fd0d9a00c468e8dfd1ed6364c12893a8842b241c4c88963003e019c26886df12a224841c6806f2aa225d434089a9174d07b6202890682af016438481ed02ae101c480415792da24041ed80610032019443482890146055a0f6c709081207b2102c80d2a1107b600a80610032019410282150512028c10b83db0bb617dc00a84d7009a0d040ab90d5007220ec3dc86e522b600dc0f68d730ada21c210bc32b10b1085610b83db00c2006403282890146085210bc5d711a613ec86c88f911fe427c45c421582ae507442841578bb61b342fb945104fe055c40742058bee018400c8065121e176c1ed828901462204a28827f101e330c0abccbf1aea09544034133823a016400a898b12ce04ccaba898309fa25540ab84ff127e302c241892482af1034485413380b21c7208ec059002a1c5438780ef924a265c4b384d7009e00f44c190ef10761ec400f806712160e342db84ef12f1016600a80590122135c28f87170e3603bc4c5811d09e2254208ed0ef106e342c49040ef81de135c27889550bf21a0448590b1124903be2ec84d721de20ec3e187fd01de20a441984d710ba2184276815681df135c077813309da04720f5c06300c20194033891d085e252208ec5d9023a055e217833910c904ce19c886081df160c877833710761ee41cc87ab111251d4877883b0ffa42341cc883901de047619c885c81df03bc19c884c81231c440f54059802a07b438b871b130625fc2ec84d7123e10bc278894c802b00543888015009e012c048815700b2137c08e8477026624b208ec15709be4ee4330811c80b30054048805902ae081410a8409042e023434b896f046f08dc4aa4217809e3f9c0248dff0096209c23b8e050246113c496925b02aa3b0210ac063009e012403389510d2e12840fd8e04840b1c3c00a4157928e04ce0aa81568123005404884db09ca51cc4974091802a55d402c804f0092085c0488e05026610247f390250d6a247c10a820482674ee44c586b5124219a421785ad205617547c489748123016400a8277042e013c025848108ee0244387893a8123013c02480590096120423b893f02660054aba8937104e10242ec8fe7085e085404882051b521adc0bc8ef884ef085c024804f0096209c22382770812023444f8fe684ef085c21584472aea54ac3ee87c90e1e25fc1cc868703f6115a10bc967277207e61af83a312c5055e1ab92de802b016413b801502ae07e410b90cb25960d7a10bc4e512da111c031804f0092019c25090c1125107e60ab805904ee00540fc896d1286136c36c8481125219a42d6902b161e25f41c088ae83f3016413b801503f2013cabd893b122600f48e28681126d07e613b8059002a13a4027804d00961b6485c86b50d221ae49e79421084a198c81c82fb0d0a1a04463415780b209dc00a804f0096055c9e28943217a19620abc27703d613941ef80490096428c41b90b703924b6c0da401587be01240258997002a085c49f871b131607240ab81b4802b24944cb8967002a5204aa8893f0d221f843429421194e07e44664015932e13a41ef804f214610ac41b90b7095a051496f833d0e3a005401e898284ef016413b8955009e0124492821b12ce0a34099427784ee0ab49e08916855b09dc156835f0436245a156c50300c6013c024804b00ce24a448984a109c6381441388f9089e45d213bc063009e0124033866904ee140c099828d12b2138c156892d09424302156c04f009a012c36c86910d6a1ae4a1093cf040a1094331894d12e6409c10a88bf1e8e0b347ca428d803e019c1c693c1051a138c26f8942851b019c03185030942013c024804b0f5e)) (q (ReplayFast.packedGroup 6 0x9661948a468383038c075817e8073176c2fa91a709ba103466c8038825b49b435b89e48073329c5ef922500721f843d9812d0782123c0e084a928aa09643e843618e06329a1a4c4fd21ed0c9620285fd00650c76a0e8af68637175c5a1430581c60402178d41d0cfe2b0a177c1550569018633b829500c25572176c03d0d1e165c33b87cf0d7e118493e9053062a2fc2173c3dd081a1842171d41d0c950b86a0e89a515ad0b6e62681ef2afd0b4628c852f0a6614ac04d42cd8a3603fa083c0e30691001600281068137001404d42c7800a1992161c0050e250aee00282da856b001438642ad800a0aea01dc005007503fe00280fe855700141614299800a0b1a006c00500190a3e002859c83df00140f7428d800a338a143c005093509e6002904084ef0014a714255800a4382127c005072502560028094846f0014147421d800a0a1a10dc0050f4d085e0028f8a839700140e54215800a1e6a104c00511a9081e00286e083f700145fa41f9800a2fca0fac0050ac907b60028be083d7001430041d5800a093a0c8c00517b9059e0028bd682b300145e64157800a0562099c005179504ae0028b90823b00145ab40ef800a0a62058c005163d02960028afe81230014574407d800a2ada034c0050979019e0028a9880cb00145364063800a2932030c005144d01660028988809f0014405404b800a2602024c005064900fe002897a805b00140164031800a01f200ecd9f0d5e383200dc0310036545400e4031903e38aa00ece610a163a5200dce4d2a2a3a6200ad179081a1f62009c5f51ec50016009801d007e001400e8013002a013c018893f1226006c024804b09ae149427881b3125a0cf42d4404f8f9a004a018c013003a00140188049009614ec29181b48063013c2f68030809f54440094015800a004c027851d0a46145c00a404f803a012402581b5003613ac00980050a6e14ec027804b009b403cab68ff4807f0724a804033a0921bb2018c06100ce107200ec01d006613c401881530122237a018c005003a00cc28b85230352054c27a801b0062006c1a08fc48067054c0aa801d028a006c019804d046e135c02c88f10e5a1fb401f88ed256610c40c888b680b30d0465387e127b90136470832d12cd00ce0198004803b00740b7804d031e013c0248fc11f620fe46f3404d803605540a9833d009e01341a18341116e237c8478031a086236a00ec01b009e012ca01815502a60cf400e84cd11be11dc46d868310fd0076a018155028a001400e803109a600ce441901e80630cf400d8005009e012c03480a50a5211dc02c8030803b500c19e801b0066007403180a500d1018e00e801b009e012c03493c50f2600c200ec01d000900cea01833d00360014030804d0092012c033809100c60294077803300ca3d3c74d8e0b1e06047c65e8f790c5e108a032c4e9003500ce077801b000a19ec8ce8e450066137419488968067013c0268049009601947a78e9b1c163fbc7818f33023e02c401981d5197a081c7bc90110c5a5002077c01b0d0a0a4418e85b509d2475a052c33d065a259c3a2892481230cac4324069865a2552031c063003613a4809406380360014027804b0a6a11dc02c832b10c10166341880280630cb449f401b80360244009401b802645f4009801b09a6548c8ce88b312fa391444081e718822204030806513220a243c0401b800a004c00d851d0a2e13d400a89428037265c00d892900260124025821b036a25640a29081121d007603080670b96107200dc1c9002500662f080a4802b013c0258a9e80270b84002c0150026006c00e8049000a018400c80650512028c005827f006e013c0248d711b2d0076018898b009e00740248065000a01642699523233a22a443a81f512ea079c79283f31e5101664b1803113161b4c4c8804f009217f42718fbb00b225442808673120e2484858948b19b21a14240833d00d2232202cc963003a0194a8784d10cf64674ab981fb10ea22a40fa820912e900c619c887480370054009801b009e01240028357003d006e19e8061009a0124032828904e1004e0188013002a013c0248005003e1194500847b2062006c441834111e100c60098015006240c40248005009e007c7dd84d700b2072427894e1028a054c08e823f00c6237c47b90bd11a5018e365834112862564440833f07be4b642f388cf0fbe50bc0c8898680b31404025804902aa06cc0df8a0102ce04ac1a088db11c224ac46b403191a20124002804f003e3eec27d8465140211ec09580310682237a018d0bb0bce449200fcfbd07e63ed2009c015009e012400984d71f75006e441899680270d5c009834b11020cac47b4013802a013c0248fbb0dd6006c009888301dd004e364801b009e00f4620915712160cf400a801f00ce00c42678013071a3f3a018c5fd12aa461c492401b867a435441b8727216e00540318061003e0194033801b0062474c1c685b7129252b448e40318d92013c01e833d21aa20dc393801f00ce133c1c685b723a63fc4499839912e1006e00a86eb0db607ac0248005009e13547f883f3200100560318061009e007c0328067002a135c02c80310db6006c38e803d02660cf40f581ed21aa20dc1c687270b6e474c0ab8949128a240a0f6c4d712b222d448741eb867a013c01e801f00ce0e342db815709ae) (ReplayFast.packedGroup 6 0xebe7bc83651f390eae74d8f4f05a63e721d3c2d10e390e861d0800a874705cc04a43a186ca3e921cfc101030d04ee09d928086ff137c26d8b66855b0ab42a3434780222ce2161c3ab07ad08f68f68347232506a602793cb04f5059638d81c906ba105c20a805900760b0c301824f02ca06a411e8239045e55fc13a81b121bd06a68d68183034e06a45cb863282cb093c0b291ad1325007e00f8de886e3310429680ff0a2a4ee429484810e361b241bf84cf06e22e845b18b45170e10a487591970fba2ef43e4859307362f0a1b8c6c90e36120424f849d0a5214b407f837f099e0dc41cf821d1fc50dc624092450d060dc417082f121d61f743e48457072e00f40b08b5a86e34914240821d1fc618e42c185970ade0dc21cfcb69092e2d1c8cb8b7886ff0dfc29680ff0d92133c88d437f8a5a03fc28a93b90d922e1c26784e517410dee77884ca86e32e645da919716790d762a382150a890c1e06080b91b2d0bde4c28ed88447072427a8222859b14a429882ac842b0e7c18382cd05ee134c28c8515073e133c28d82ad240642fc10a42f7859a0bdc1cf84cf09a6436432942f7859a146c28a82ad09a60e7c27a82cb20862d1c17b91570b2e552a19dc43306fd0cde4e491fe851f19dc14743318da2206a16cc34305b10026291800882530c64805412786a2049a042c6c90109017e149805e81f304a407c422187760882056c5e10159012e0258824814301d405042e985d23142197c28710390b9e32a87fa85c71b3c2d740e78b8e039a164c6ab0a9d09460bf86f9031108565de8011174101f603e82150d8909161678f43059e39ec1698f86848311b49414223855a150210cc3d10a6e3a2205ec227017a2052101c3d124d107a618685ba83af0cb406b403389c600cc31e910282930f6c2fb85db0f621ee43e187d707d6456c128818a824f181c108846307de09ec1d080ab0321026e14a82c6812f1a44acd4085892a026a02fc69d24da118c1f7837b27cd015611c82c8805f10d4016401983920b0a008c085283a0154a0e8a1708520044042866f0a921b3c1ee85e107060524281801903ce14e449c8b07002e1fc43fc802f012e135c24083c10f661f1c1f3844306ba100489081e903ae017c09387a9089632720ebc40111ea075c121860d100907a62c481d680335074890941d010a004450b81490cde19cc38b84d3188228840e485850032287c26b862a829305240378a10829317840f380ad065e2c12008c011010a03ce19a89e08023026404280f30021051e101878510b503ce33783dd080e051a05dd41d15c100460088099a83a285a008c01101322d0a02ac05513c102660428883066e2d1202ac32f15a5004621480850cde152436783dd0706178449e889520421b9c0a387f10ff20ef428290d70f8e12ac221835d010603cc02a896b00221f543b6849108962eac0a44055810a40843fc87c7088603cc49e87f121ae12ac0418383085219bc44a86e707ba051c200848109ae17842a486cf00aa02ec19d81d7132a02620ebc219234902ee81087f90f8e110c079893d0fe2435c2558083085219bc1ae86e707ba051c1de80bb005e4ce439f873b0e661d9c4c78883132a0cc40a44055810a40843fc87c7088603cc49e87f121ae12ac0418383085222541ee866f028e02ec01785e10a921b3c02a80110eda075c99c873f07ea0fc40a4880506e2091439041d78d9e152421483dd0706178449e8895010a19bc0a390210fe21fe43e390d70956020c22180f300aa0266008876d21ae12ac1ee86cf03ad004605d802f0e8202641fa83f1100a0dc41208010810b155c2a486cf148e29441ee85e114d60b9c0f48085127a40840a380bb0fe21fe486b87c70956110c1ae808301b251343a787550ece1d0404c81d787ea05241218804810b291c1738a51010a155c535882f0bc246841718a74810b29442f0838307ba1fdc3d891ff07ce486411180bb07460214129926703ad0e8e52883830bc21ec41ee83e703d215241fa8c8486bb10a41c18443025210f20f4c5e114a20e0c1ee88ad1162152480d8895232e2c1c3ef87dd0fc2160c11183c10f621e8c41883e72432110c20080bb02521cbc3bb81d7190a23ac2f88a7303d2474c53a41e9843217b431841d783ae094c0f442e7948e29440378a6485c729441c183dd09a642840e4801909ae406c8cb87df09021ec4a228546803315042a184810802006201cc3dd007103a62fa83dd05ce027a06ec33d094d035e171835d01ae0d8ca398aed01d2037458a808d2ad62bb2074c1cd05c6182c07440d785c6073406b80e98e1e1c2458a40d7839a1bdc26b835d05c618241d184f906c62bb407487eb01ad0e8e0e6870905c62be41d1947315d90e8e1ae85db039a1bf437b84d70c1245e43ef87bd12ae10c21aec2e3187207343848b0285c70734387868d05c6135ca3342e398722ecc171835d28e62baa1aed47305c617dc71d8ae32aee203ca5589c285c70e8c61c81cd0c120d5c3878e3b2a722ecc20c84d70db613547db8edf06ba1ae42888ff70fce120cabb82e2874730e40e6870f16021a342f2860906ae38eca338af109ae255ca958fe908610e7e28d839e851f0a3c03c8254873f145401d43938bf650bc11f83fe87230d041b0438d8bae2cda1c4cc6514fd0e1e027817e86e70d7c5d28931166d)))) (q (q (q (ReplayFast.packedGroup 6 0x17c42f989d9066a287a08ac883058e0aa41c6811500520d8c523801514e5045618d8709058e0aa40148673071a0c6c08a8ffb0906058400a828108c2053c005831304d254c470486af1b35005624184d90029058682b848309b20fa44ee832b04b904567fd8483088e01ac04681150e123644699830d1f0646cc2078a8f16761a2c0b0440f8e12415c24184d907d3465c2d5832b2912113a18dc2a9058e0e34441831b283a0fa218dc029090610ac26c84470a1a1fac3f387c3216e43ac40089e1063616c4a5543e980d637c41958a0915a50e3615482f1283a0e3419580d701750e361b189f084bb5224567402984ba00a412687150e122e7c5038b2d172a10341709185236e1f142d8831d8f8652aa12ec363049a2cb412e831d14b90976014824d172a281c96782e124722e7c24191850706005c20687c50f6209741f4431d849a0b12014c24d00520d8c162c335140d00a6223831d063200a4126870908b100a62f7824d0da6481c52e868d0ac616f440b802905890c76a0e824d15f6035c56342e391060e6c3cc42a985520b1c22385d70cf217bc126888305c60b8420e871e85c7111c2eb8c8b2086220c126831d110609341958a028553507415482c709c21b4c171838d13964acc87784310f4a28dc02f8a84871b111c1268839106e1e8c85b88830bae0a548bc838c85c70aa4163868309c2111c1a086f1106e42dc171842b21d6175a171c68309c20d0437888390f46111c12682e30bda1c5490385d7071a296a171c2e30d0613841a086f110721e8c223824d1726175c1c6d18505c10b8e223824d05c2322c2eb42a9858e0aa4126904305c10a562d58295161103de06c8d4d01ed0aa622385d7084e120c34184e119160e3433883dd05c60aa4220438d849a220c50185c317250b1e1b182c700d60d7c441838d088e01ac532840f0bad0e36035835f1106111c1c68329087a10bca0e8b04887b01aca0e8b00885f09340358a331f35103e126806b14c229645198a64860701ac3dd42c786c601ac1638a11281e0bf61958b04858f01ac223838d06be0b1c519824d13fe0caca078af0858f01ac223838d11060d7c1268b8b175e139c341806b175e09345c594b1067a0c7c842411580d6045212cc3031f310936a87843d081e451412c824d00d6106424b8b210e0e134422482fd114a10bc2df8e2706ee22ac16385aa8893543c2688707228a103c12c8b2100d6125c20c88c308e616fc2178e2706ee22ac35085aa887b1c1c21e840f228a543c575443d8656103c8a2950f13f1103e12684470bae093412c84e10d0610f4872883b0f861ee4204840f19161eac95392af072e160c81f832b13d510f612c8447049a175c207914512ca0cac4f6440f849a111c2eb824d04b24514207870712ca2b72207c24d0bfa1c1c341825909c2111c872883b0f721f0c2eb86e510424a9c1cb84310b0640fa12cd50f09a20934375806b0b9617f412c843d081e0bf41c684d70b7216fc1a08e270de6195441d8449141a27d423492af0f7a282a224c4d10b960cac12c443d89a2172c12c806b06560ca44d0425980d6543c383824d138e2b9458084eb0d06177413f8bb3002509361b1824d0e0e01ac582824d00d6286208ad05302290936a8784d10e0e1124035824d13fa2bbc24b82430bd21b4420283db0b9610645c28d1d0bee112a126d50f09a21c1c224806b08f6121c12685cb083228bc2388259087911c61ed91b708e2348468e8bbb0b562c342fb824308974a941fe424d890e11eca8784d10892172c0358a2f049a0e6e347844a849b0e6c3dc87c309120ff412689e089132d0c4108bc08737120c26f87cb0fd60e6c9b58b3e890f11ec3838449142d11eea8784d10e0e1124452959108f62674570447b962610f423bc32b13c109364f889fd049a287a236c9f113c227f420284df233d11ae7ff86fd1f6d11a65d1840508122772232c4b503f51186384868d1f55117e7df8fc90a0e3bba22ac1370aa50cc6213866d066100ce20285fd00650b1e19c832b066a0a54585940f14d10a56195829521b20b1c035827f0bea2bf4a84880d0f8640b44e58ae72a1e2bcc1ee809e858f0a5486c8aca852b17d41e493f3068620ec41b87c3216e52ac22a829500d617d42068afd06be1c1c5c4900d09562db40a28132852b01ac2eb8acb165e0bc40b18691052a0b1c5934455a7e620ec3e1833500d609fc2fa8a5f2a122902102c5f3275e0812228c83d2af1113e06b8aca82e3464c0b8444b8bde112c9bf89a8889716542bf92e92129112627e815509a20d5c87b444389c6425a21ec5d715a510be4e98ad488471b24111441f9afe3e4220ec5f90bea40cc5ac4415976e0f240938b7a88271a0c2758012881f0bf40aa94ee86bb1c6c1ae440b804e0084075803e88071a1c0b043ff849600b215ac69105690ff62fb94aa87eb2d74196833913810e760fa84c6851b02249df420f8b3601e403a8607207e0a341ce820f0059079e0f380ac87df136c57d43eb87c600b21ebce4309950f262d5832b283a2a02111c49504450f0e30c862107490f0600583690ca23b5c6d78ef4877b0da478a43b78cee480c314884a853f081c31c4127824e0fbc231824704960a7c5e443b5884e20841cc84830f6d0ece38d81650d890e565cf801117750b1616283948763388c758843b1d5d) (ReplayFast.packedGroup 6 0x130425a839e80df001c1248c6080db321c161406b86fa10d41f540678a023bca032c00729350186003942280bf0a74a2940399022089479e82671ead00a638884f2802b001c4dd8029137a017c4dc85d9002a26d401c89b129da42ec4d94039800e26ec01489bd00be26e485188370e4e00e4a73405f935a001c02f89b100c200a44de94d91375018600380391375017e00a86c9136900a600a8c39136900560149473002900a600389bd137600a401cc669135d005601c8015137100e600389b1137607ac15183c90cce18eca9d89b28053001c4dd80c31359005600389bb135e1bfca474013800e0fd2008c00718c1003e09881b2800f0d8c126800700d6004c52a800f13ea27cc00885d7110627e400a89e28027001c12680130052220c50140298022001c1268013283a271417080070682093403589ff13aa176c01c883b0f6200a49d985aa807301ac12688a113fd00a6126806b13fe10342fa83db0c21004e3488011000e01ac014835f0072018403689d7138e0d0427480128073507403589a10652271a014c01100520bc44418007283a27b4003803906822702014c0110052017c86c83610682049c81d843080bf001c02f834100c9017e003805f00cb33644d685b31335017e0038343283a26aa014c0110d22001c04d802906c20d0c1a089aa80531a4404d8065072226fa00ac0e9101216aa009c06b19b2174c50640119106001c00789fd1442004c0088a1e8027001c510854b000e01ac508824d140e27c436794810812136c3ef814913c100460358a110d2227c41268a070c0e520426d87df0f7a2782003c00700220d8c19580ba8023001c0088883283a0cac56e4011800e00442fa824d05c20bc41ee840d063a027a008c00700d60d7a003c883283a001c126801106562bda008c27f000e5074008824d0bee004c1958ac68027093411885dd002a090c06b8afb0316138c407880d00261eb4816868127661ba421893ad15e500561ed824d0bba03740c5880f101a40b41958afb0d9a138c3768641100d0046126806b06562bc2003c01121b2001a008c015085200a402f801119b21374a7d87df0fc21fdc41e834121de10c41cd87a5052a14e404c401b824e10c2008c01b00be0044014801507ba10a4126806714762c344418b17029e1f7c0374067800e006c02f8029002a003c441824300220b2c033856b07361052033c0110852019c19a8a7280cf17a41ee86cf04fe081453784db176e12940a787de80bf0cac02f406386a2431c106806302a202ac81e405f802a001c014801b0da6019c02f843080df0fbc875406780ca019c0368b1680cf09fc079406588521b4c66c84dd29f60d043f0805f08a100a600a80070036003c014832b00d62c141ee8429049a110c09384a5235210c2014c06b00cd006e6188007802a00a403285e900de02b4003801b0d2201b4082832b281e2c5a082c27f01e60184195843081e710342f485f30c2a0ccc407401b8bd20f74367800f1702220c5c2827f040a08fc121955d15dd001e05680650cee00a400a83dd0852003c384868d0e16481c2dc85ef22f6135c2528cd70fbe1f0c0038b7516ee17cc08240078e1201ac90385b922f61a34380870b0832037426b87090cf63644153800f243a11740038173003502b6032940f002a17a4014806500de003c06e80ad06562bba056c0150052019406e87a50bd201bc33b824d015a5624079832b162d03ce404832b07dd02b62f7861680df003c03780f3085253ec3f0883d0fbe1ec426e8cd9015a01b43758fda815b1e9434780ac81e710a4a7d87e1107a137440490d1079102b61ee80ad06862a8a056c33d0dd601ac0b38e2907ce0d041c1829480df10a4a7d87e1107a137437586770bde03a490390ef0e2a40cc3cc40658052005421480650dd61374a7d87e1107a01bc0f385b3079243bc07482e280df00a4032801519b20264037888301d250745144099885253ec3ee87a30fbe1ff43d884dd0dd619b44048383015a512c12983ed114e1e942b8406f86860f22032c0650052005404c80f30e12220c037905714cd03ce4418a728133220c04c40dd8656035a04cc0290ce2019421486cf049a0d8c55f839505c61a243ee948080cb019404c801106565074586409984fe182c384800b203218240b8406580ca17bc3848fca80cb0cd4195941d147500a6014832b283a0c0a014c015001e0d8c014940f00c9019e1958ae480cb01ac214832b071100a60358b7305fa01ac3488883175e04cc0a284ab0fbe1ec40148ba506e623ac1c18252805317bc0ab401580d60054014832b159100a600a833500520cac5164029801e125c6948065005200547f2836080cb1c2400a8335065628b4036920709b641dc56785d50fbe0a04a0f4029ab4200560078497066a00a48308065002a291a032c6910ce610a404d806505363194512406580ce01940a280dc8053003c0358497066a28fc00ac1530265003e4418115054e0b1c154802906c6003c07981611776005404c4161858e0aa401480f322f21f7c1b1811509b21b3c0358549066a28846f8814881e70b1c154811506c6003c15383470051003e079802922f21f743ef83dd0bde0a9c21584d90d9e111c12686d3029e0584241867123120b8c3448381157e1a4c007416180520f748bc87df16c2053e153840d0c22)) (q (ReplayFast.packedGroup 6 0x562010c279022651b471d80030d4a09e408993ed0dae04740118005098207d418a831325120dd42e383d90d5a0c34242857d0d721adc10782c3080214ec20c80d108360f14305955d075a23640c382b902ee004c17e82c7008e35e4182848b092e27dc14e80b91b3a35bc6c5809b04ae10e415180208173096c05c85ab0506161c7c243059fb236648048bc71e550b1e24187f30b56137c5c741878e86061a161c20f0d6e371c0e4826a841f000c352827902264fb436b811d004600140fa86ad062a0c4c9448485004e1ae435b804f058e083c16142c78a760b1a089c0030d4a044c181c4bb03f5044e27884fd04d6066c0ce86d70226441213cc0030d4a1194181827909fa06740cd910505c90ba6151822684f3000c35284650a660ba4352800308ca09e49f143038dae38ec17281138c3a044a174c6d70ab2106213cc003085a14cc35c82e90e1e09e40df830d05fa004c181832d054615a4152430380260c0c152822704e64772181c01324820ce4495846c85fb0bf44e3833903bd0bf6196806485d314cc71d826a815f0c4c0fc4007800e02ba172c007074d025e003809684a3001c12842e3800e560216fc00722410b7600390708253001c09442c7800e3012158c00729810aae0038eda8553001c69242a5800e43b2151c00724510a7600392488537001c8ab4295800e459213bc00722a509ce003912684e3001c88d426b800e1c7212ec0071571094e0038a86849b001c5564249800e2a9211fc007175908c60038b8c844f001c5764225800e2be210fc00716d108160038b9883fb001c53841eb800e2ac20f3c0071751077e0038b028383001c5b841b1800e2cd20d2c00716fd06460038b868317001c58c4171800e2e0a0b3c007157905860038bb882bb001c5a24157800e2f120a8c0071445053e003887a829b001c43b413f800e2c52099c0071741049e0038b9c822b001c5df4107800e1352082c007168103de0038b2a81e7001c54840eb800e2912074c00715a1037600389de81b3001c50240bd800e27ea05dc007141d02b600389cc8133001c50e407f800e2de203cc007161501c60038b5480db001c5af406b800e2d6a02dc007168d01660038a4e80ab001c4f7404b800e2b7a024c0490096010c0348f111e1e142c768404b9cce39942858e5680933b54793850b1e5d01066f28eb924b639da010c49701862bba001ce3b000e1ab435286d7020e000c1d3871d02aa07240c140038d5a000c010843307720042010c0030d7252fc01086250c3a0c4438d870f0dae1a943568041032215541828049074a130425a8095019e028c0c340498006008402086d70322155421a824700590106312861d0dae0f8c12583a48043008400186b902aa016435b8d6d008206740cd910480830c3c0fc94bf0532180c43e806c8043000c35c94bf02aa1ab4387871b00b21adc6b6830f06221a9404a802105563c04925807880431c6c35c94bf0e1e025436b86ad095e155417282df21bd000e02c871b0e1e1ae435b8021009201540ae8dc71ada0c6468680710096075493a8323035e0674301860b0946321c051817d24964f64772807f0cba295c7e8804100b601ac0568099142a000c6f640ad9c32398c72c82b11805026632e80df1cce399472b80991c2d01ae6d68e51220e394a02dc65d0086016c0358ea101be3a8a035c043015a037c755806b1c4102b61b48eae80d7010c21d80df017a3aa202dc0431c66036c0a6876b0eda1ccc2b982271c623c34788843b01ed01067198fd114ae1974020806b015a010c02d40ad9c4a3a947618ebf244e3b2202dc0db029a1dac3b48753225e1ccc3b880ad1c5a016c76a40ad83860ef410f8f751ede120c249406b815a397a020c65d00d60104056ce551d2638747418e97013303649184041808238046df8cbb1c0d010692d83691d65000e02180410006368c6da92311b6101be50a806b20ce163a035cdc91d4a496c72f4069844e163a024cd0d232618742c6804f026a03740ea84b100910156010815d0d6e01646b6802103aa0c8c0ce81d500d21b5c04c40219a1a016436b86a50d5a1adc0378055004201ac6e3840b038207e40ce822f21bd01ae36b8d0d009e0702010c02115650156038806b0046028c02a806b0c0601bc686871b0e1e1b5c35c80ad2326189402780bb026a0e9406ec4b9097e130404a869b0d8d02b63018059190e4a3c13981fd045e084c05640bb9a1a01c413b838680ab343438d870f0dae1a9435c80bb0c4a013c135826500aa44441bc930f012a12e42588a1a817701ac011806f0c0601c402c86b71b8e321c05181fd015a198c0ef81a50362132a056c71b0e1e1b5c35286ad0d72155424281e3045e4dc48d6813f012a12dc0bf406b80de180c68686d7054a1554219806b005a0e9431280ab220209d401e92ec80df02b4123806e815b016435b8d6d232604d4686804f0dae1a9435680eb0ba217041358263036501be36b82a50aaa10cc1ff40598e3601bc02c807108350266070817e80b301bc31786ad00b2032404c830905be0b74138409980de016406880c9019a0c4430d862f0e361c3c36b86ad0d72025403c82e505d209c203cc435096e54b2037c6d7011e01e403d831701321b5c311861b00de0e9204fc4df15dd026e0039153170d026636b807907c20f8c0c88555086a) (ReplayFast.packedGroup 6 0xba06fc26b2009030e9ac8299020d0306278839d286102e633a80350d82167c13540a1820e04ba04dc46b200100c6a0e8030812b16841c585c481271a3c2cd80a10d79021e29e810e8063021c1968339139e004c0499241137e179404a89c729da00c204ac013010e0cb419c89cf137e19a40614093865a0ce404389cf0cd253644df4087865a075c01c406f8a920cc2034c675023616dc3be859f22c20f3435f865f239e0aca02bc60521fe1adca0b403981d20ce44df40358d86000435e4031a1762712015c1330dc60b14a2c401d8cea167c4254009801207448294009839200c493e8009003a40c4144401d80123a241ea816b006232e400e802b006a06f4098907b05264944900810f03b209ac3128232806b00740048e8924fa086465c850102f207b40b582890dae0f5409c85b7006a00e40ac80570d46187431283030749015e7788efd274900e611b8010806b0f540718ecd046d00ae00e80091d120f1c1ea8179197205dc10c816b00621204078819b032600ac13585b7007a098c133832300ae1b5c08e82c903a608dc0f2803508420bd412283c9066e29e201ac2f5092e00d41228a9309c22a2a01ac2f5006a0d647a28fc71cfa3ecc2b68a8c806b3e4c75b8fa31cea3e546c08f3d007200d404180db06de15b439240578d6202547e0402b9d120f1c10c8fcf092e43d4809401d80123a241ea8179197205dc10c927d02d61ae41448efd003a066c2638ef2803b3f3c00e40099d120f5409c8179197205dc10c8031037e0024015819b00ae01a435c829f1f9e125c1788b43166624ac08240578c1609ac02b800a80d301a41358ffc80d30f54775402b806204e40048e8907aa05e465c8177043205ac015806900de371c26380b880df09ac03783a11f9e55bc5a140699d120f5410c860b04d63c2a015ccb90d720a7c005802b00af0d6c49a402b9f9e01a4599810b048100260b58179011a40c41a480870012026c3824009801203f40af80108013065c0158179197205dc10c816b06923a248d8868d2062023436a83d524fa04e408086772402159c02b82bd070a024c10982cf0011015e09c8101011a32e410c866305821ae4034402ba0620234346817902d60d240438cb91d121b541ea927d0272090406080fd056e10dc01583af03ee066c02b85c481831a3436a8551020219d496a409586b23e72049cfb71f5239ec7ad8f871e3a3f0c06080430242183c06f4031997205e40bb8031012a08240708181054e086474483ad078e099413e818f033206740ca833d04c2061c25193a1023a3bf410781d303c6051c0f786af2726107c3a587490e8e1e3c3b481f50242024c674885504523ab20fac3f71d1d07be1fb83f91b19051e0a38d5507e2355a0a3ca391b72051c24b8def1bf9051e2298ddf1bf237d46e781210452051a0f1ca391fbe078c6f08d591b76374c6ff81211022051e169814683c71abc6ca83f31b1d061e3588d9d1c163f7c3574181869600420acc5b7064d038e1e885cf05920b52070c031033a4ee204ac031033a4ee409c8179006202540ce80b98d62086414f809b8d720eba04ad3a10b7e171c8368e88806305e40cc819d00624fb420c936d06ae09ac7dd403182ee05e40ce8195197200c413586b90df602341a98599010e3f7c1d78a8f04ca0eaa043c37f171613945b740318332067409c927d00622fc41e88fba80df13148268e8880d33f3c14589dc80bb32e41d140498d8207bc35e4041827e0a440b3403f89060bca010c23f024e04140b8888f022900265558a8f07922a8c60a81668003008436b804100ba12cc25780e102fe0004004808f05c9000602e84fd00421b5c020805d095e038435c86ad0d4a000c18680490cba12cc0bf924b0aaa11d401f86b705ca025404d82fd0002004a024c6d709f615f2000c60b0c06295c14b86d705660c4c18682a709461d5c13a81af1ce213ec2b5903f237238cc7e8804900d200041b483b080d3285403784831dba01a477f40019fa2295c04380b9289a352c3aa800106d215cc6ed40b99b4a142c6d34087a6ae021c3a58d4b06d21f8c71b822105ed026e30e86250af102562e085c90af235b202ec6ad0d4a000c18686d702aa03bc242857d0042017492581b480bb000c35686a5061a1b5c0aa80ef090a15f414c8021036e06d40bf82b904da09bc05581e3005d010601f80210d4a1ab435c86b700821c3c04a805d02aa047401184c703021d0ca088dc6812b1b5c07182bd085a025202ec6b9004200fc020870f09f60252020c03f04d61a94aa4403f8042000c18686b9007613c401f853f00464efc0aa8184805f1b5c0178004807f13c408e4021813600842e8800302aa05e402080ef20ba076c125803e80831ab43528003061a1b5c0aa82b50afa026c0bd8179004214cc2e481bf09461ae435b84d709fa12bc0ce819b05ca11d4159877d017235b412f941700820c3415382fd00260174241811385464904113405d8a1e1fa43d187c90226056402e8e411ac238d45e38e4a82b3358c7338e81178e3a5a089c38126fe10fc02e8e851d1a0fcc6db405daa2a513c213820105ae115c7a483f31ba1010600982fd008238f47a08f1b1cf201746c140418916120c24b8405008102e600184fd05ca066c0ce830d062607e401085c90c5e23648c6409b804217442e485c102aa))) (q (q (ReplayFast.packedGroup 6 0xa0d1c60b0559067e1ae8002833b0f5c0014199853e000a0cbc3b30005063e7ee800280af015c001418d86e2000a04bc60b012d061e16a80028303182c166417b851e000a0bbc60b05c505d630582d082e70bb400141718d92000a0b6c60b2a3505ae77e800282cf1f3c00141618c6e000a0afc2550005056630582b0811f023c0014157843a000a0a3c60b27ed05064458002827f53cc00141398efa000a073c0e7000503b607680028267081c001403d807a000a097d4c9000502960528002825b4dbc00141279892000a092c5b70005048e81880028237046c00141158b3e000a082c60b04d503f62cb800281f71c3c00140f58e36000a06fc629000503463138002819f187c00140c78c06000a060c5eb000502de2d28002815f168c00140a7882e000a04ec2850005021e31c800280df054c1a6405d82d60172036c4e90fb5015e18683b680830f8419d40199e720d5438884f7003100a634f8b7c80430d4404394a70021000e0188021067a015c11f8003024e02740ab806d19b20412010c041027e015c11f80290006049c010832903fa02740ab826b06823f2467c81e900de059a04ed4730041010601090d902ce015c11f8003024e010427f815700df1a14aa8806c8083008402b804128e609aa020c02121b2059c014834f0082055a02bc06f027e008402b871102ae0b4401484f521b20d2c0b383431f8101be01080570e22055c1a080290006049c15d81670ffe20dc85b806e80c713d40e4835100c501be082901b00d9015e111802080830d0c1a58fc88053000c093802109d2136c0ab8029047d000e010842d09f6015c020823f02aa041420c840500de2fdc33e91d503fa000c12c816680df008427d8057008208fc08284050832037a02bc02128e6055c02084e3047d0106a7680218082059c86c8021028a05c409f8057024e13941ef92d90fba1f8441e806f02ae027419481fc813b01040b38355004205c41e982e7022a18d43c3406f8d0617f41a086f480af0554010c04102ce01bc0ab8021187e08fa010c021022a01b40b884df0d0e0ed408240218042049c020816700de055c3029496804301040b3806f02ae1a649db8503094601bc0ab804102ce0d5404e802105ba1064108805705d5027603781570082059c80e850309460d540cb812d004101be05381710d0617f427586f5015e20e43e480b7027e01bc04e40b7808243340b340a780820d0405340af83fe05c4020816712d2084408a409d8082059c0b8832903fa0a4c036842708b6040c0d6406f8082059c0b883970732118c08a4041a83a05c40208157020a01bc11f84e1013a20ec3dc85fd05ba0f6c41083fb00da46dc057409d82ae08fc27090fd027d01be082804102e2055c275813f068a1a2c19481fd00de049ca58806c80df0d142678155018201b40b093c300de20e2020cc39047e05c4020848300d90106020823f027e05c409383df0d1601b44008403013a1f7408a839700de46fc0b0404182e208fc26f813f0da20b2c020868b02aa13f40368299020a0b7420c8427090619141da8ff902c204549b691be815f05841e78114801f05cc00740ab827a2fc2053c167219a04fa031c2930416045c34f90c700c608bc18581bb08fe11e40548bf0812302440b98fc48123029c0558eef06ce3e3405782a71c7e04947e281751b1202dc04880c71cfe03d43a787510e8e1dc40e193931bd2069c22f800d20b5031e77780b70346067c7e48de907ee3ef41e883cb1f7e117c7d6843b01f5024605380ab1dde0d9c7c68239012239fc0d1819f08ce3f246f480d307ee3ef2048c0ab1dde3f140ba8d89016e38fc09283671f1a02bc15380a701ea1d3c3a887470ee2070c04893931bd102460d380c70122117a057c153002102ae0b78fc4814f002c0558d8904b6029c62f8eef000a3efc0678fc9015e064c0c68e7f1d7611340918879222a11ba067cd89033602be01b8de88157317c777817b1f89029e0538f8c812718c41e59554801304440db40058392001406885990d7200141e880d1028225dc00682db01f900160028499015e042a002c005092e04cc0978141037e49f4178813900720024018856902b9002601881b0800b04bc0a0927d02721ae409980050282414c74483cd025e033c055927d17e21aa435980090d760b7c153830d0126294c0a387f508aa28bc7248e951dd23d320a3c17b02da3d445a940cf800a1ae4097814124fa3a241e680cf02730c7c86c8316819f02ac0188341027e077c1138c8b009502ae7d68fc51f7a05ec1f28d88800b050409786bb0d7218e40ac8133037e001424b803905e2004418680ab08ee0bc41a291dd05f902ae5498569151500160188141025e1aec35c863902b204cc1528141025e1aec35c8639019e024409c85b902b21acc1e694c904722fc401e8efd05aa046c3548009028e0794008830d0472033c0488a5320ba06a433180ab229e00120acd0d9063e464a0a3c01104720c34139815904ee051a0acc42127a23c720a3c17b14a64cd41578fb882731aec35c8639019e02443018c4882671ae43548f53025f1ae40858199038e067412783d1078e3eea090c0610449042ea0e801081fb437c0cc94fc800f001c194803881d300c400a832b04a5038e2e894e881c31c6c7d0800b06d63c1c0e781d1040e2372017c2470496) (ReplayFast.packedGroup 6 0xe6354800902860f342508069291900de00486bb010e001c7e780cb0115006e1ab8122803307440594015815e12740cb400980320164018801b02ee041401381c90012021401b80150656436400c8059003605dc0188105004e072400480850131005600c801b020a07240048085004e01640bb8031002a20ec3e185f52956101c00340158bea4fcc01f40098032006c082802700b205dc2fa81a90062100429180152956203481693f3001200e401fc24d19ca092201cc031003201640bb85f5020a009c20094ab101a40b419590d9044a33941134009880217d4a55880d205a4fcc195800906960d4412940098392437415d825302a600e400481b90202509200ac01b00320414013805902ee00c406c84e9007e02f401380d90bea00548588006802b1a1415d8014807f009c04680d8806f01b406c401b806e00fc18c801100c20c6400d82fd0632108c048406186320164018809700c6009c0188060812f006c17e406380c60cac036403f8062006c00c8059007e00440ef8097004e018c04cc225044e02365198006806f00c400c8037031600fe01c810a806f00c418c8036803700c400d8319007e00da037d48101b100fe00d83410da20064281810509c6435441d84e30812140c003938d1a56052200dc0190a06041402c8031283a062c00d806f000e4e34206900109c612c4802401b803200c4a0e818b00b208942149551007e319434082270036094a037c155214a001c6458226803300c40378018805709c40c884e500550166018808d00b25074194804a811b00e4009403b9cba3b2a01cc03b063d00de152801980720064a398355203a135c27e8295006e08c40e0842b000e0f6c34c8609011a1f7c154408d8bb60e4c3de81e6806f001ca3980190072036c80e84fd07b6135c06b8037000e176ca8c858324da13f406d83fd01b202f44478098806f176c407880d216e1eb43da87ab018a0e5c231808d034a087c8448036811b45e44108204807338ec00c8039046251cc10f84df000e1034126808d044900e600c94730072139426d81c0807351cc01c82270492006400381c1081a023619f809a8073001c1ee80190bb600e40f591790c121f7c346835712ae02ec12e4039800e035c00c833f01b6026a00cd473011a0062003c0070062057401c9473092d00e601880390362001c0ae80dd01d613f407b803f05e103ae01880390362001c0ae80dd09be4e3406d8447011a3fe424182f081bb00c4003815d01f600c400381cd02b900e6018800718720572003c03101ba04d4003803901e60d0c09581b102c647f407b81450e8a0bc2003d41d000d00e686c8039028e0ca4075414781ba4ec409ac32b007104ae09a8497004e03dc215812b00721a0c1a094a2825704ac86c80f2826b04ac15d80f28257009c07b83430d0a53dc41b82ff05e1047ea0e804a81db19dc0f880ec821b1b040d386c2820702a40da409f89c6027a06dc40902b102c60b5837a80fb464c03e404d83760134745844d1fd9009e27881c929da06fc36b80b1099e0554a18864d0cc6195406d80270a7e040c22a40278162009c081811902da03d2081c00111dd036e2a1854107a211541a8812b041a213a04dc107271a026a05dc4090bee1ee43e183fb2382546203cc03900f20e0c02540b5880a1cd2059c1cf0266065a056c7a3087d01160aa8106808701140218e6c8123004401d8c390062025c04881291f7a004401d8097025206047e24091839210040d18c39012e004401d812919f23bbc33b8c5f06ce02447c683130d5215f40a381b2812f062c05682530bea4aec41d87c3012e52aa042c4f50109025e2038038807700c41a5803b06ae025c056833d06a2094c96b883b0f8609fc1a590b30071025e1a5818a80770d5c19e803100760d4404b80b3065602ec20680dc816704342fa832b002a4b5c41d87c30556185204bc35700760414018833d012e128c0aa938d02063b14059924b03560c1c6cb8e9501b638ba059c35700760414018833d012e05549c681031d8a128c05a81951c063a54059910e82070cac62b40b580760d5c0188105067a025c0aa938d0bee128c05a84d7035e038c3078c5719da42bc37940e39df6380c74a8ec5221a1e3205ac03b06ae00c419e809702aa0ad41ab803b020a0cf4018809702aa06d414c8351271a1b5c13e86770262040c32a93e302b6038c05a8119004e11146af8277021b0cac0a840b580ee043409a8e87016a00b2081d14b0aa5025e13f81510176015406c8cd901b900ee195803106ae054401d809701b253b405e82ab01ba101c2094097837a0cf4281803106ae05440a6814f00760a4496b883f0e5601542fa8097060242ac1b6811f01b9025e0a892d710761f0c2fa80970b060aac309409782a219dc04b806d817a28cc06e403b80aa0cf40a88351002a4b5c41b90b7052209f42fa836506d207248558103037e0184214806d028a070c0ba818100762f9c35d88e280db1a1403641c3830a0a049258d3b203506fe0e4815509e206d492584cf030906f61a8801483770e5cab69277009900de01b9454835b090c2f19034823f176c3428343213620e43c5883b0f8617d41b4811f0c2a169c1df841105b24e42001d4fd0005024e049800281c30384001401d803a000a034c069000506a630582e4834f0f0c001416582ca)) (q (ReplayFast.packedGroup 6 0x1c2e8830308ca13048f6802529a2008200bc00f0026001c00b84d7095e07b40118021804200e2011c017095e004c1bb8039000e101445540218042120c03f832d15cd008601583c90d0a00761928038802f002400784330caa198c21280390026001c33b800300021b5c017810d0582120422a81e520d6009400b80b50791003e00480030caa007c33184250072004c003867700021b5c015800f058211940f281f703b6043424080170066259403f400f803a003c001865500020084835805f24de06540d08184804342d400ec00300020074900401f801202dc93e8d2e803b0a840fb927d2541003e00480030caa198c00086d7011e3354007906b24de0bec0ca801d035e047200ec6550cc600e401180a320a645ac80340138012004c0018125070204540768001005600e400e86570caa007c4869069005a03c40ad816909ae00c407480212566120c0568838804b00ac2718038803f002409c81f3018202540fc80090072007432a8003024a1a3c1f086a300260e04000802b003e03c402e84cb09ae00c40108483087e1e5c3e0833d205a1322010c16305d1007e00e80030cae0004834401d8012000c092800100c6414c1e68cb91d12473c0fd938b004a028c12893e280270024001812500021b5c2ae801d08664e2a007c17d20d1000e01880028017008411283610095000e08580030016503c010812105f2004a005c009281e0cf40028037021d000ea0e80110012000c27d8039004205cc14d800b067a1e5441d87b1018e001c00780c1024a0454049400f87b6008401f802880170024010800309f605cc14d8039021e00143ca883d0e52003c240800b07523e341b384d70a263bbc200819b003d003e00184fb021e00140aa8ebb054e128c007803a807f2594277807e801f00e403a81c71dde014c0648f231f8a3a9c0078c031c7d00ee004800309f600e40878005004205cc33b8007080a0f6c7de841b29aa0f2c0978fad005201e44b282a2805700c40104029809601ac02a81ad00e10086023832b283a0122002c27300c20122001c009007200a4002803f03ba000c3488043022e044401081570836010403980a901fa063c0d0810710564b12010c69100ea01ec8d1832e8007507401c8005007e0774001805902aa008401580cd020604c40bf402b807200fc002800300ca0164010802b08be00a40aa81dd018644b402794d5083644e436280411a1a056c50d9411054e04c408c80d5035600ec3f2808302961dac3b687530e9a4e4c6f98e0901f236aa015c341067e137c02640038072001401f81dd0052002408d8003013a01442a687e5008a0d4401540458072001401f8e1103ba00a404093930e9244b43b48107008a128ca89811901aa052c72e8ec680a300fc01c800503ba0024001857501a2031c0148269051a117c049802b008a286c09891ab00a100ae01c81dd0012015c02287308037006c01540658036027a031c01b0171017600d805c80c3006c094405980361ac2028c01b14f1013e00d9142809b006c55340498036062a023c01b02a1000e0148039000a00fc0ee80090082031c096912d29aa02a4023804902820a8412380028093002408d80110cee041c022951301de154c35382c0808f00240ee805700210106004803f005204fc89c8040807f011c0aa803f056a0754008403f80122c440aa800d016200148298133026e544c0db813d0211001601f8029001207140e38133000a05ac020d3e3020d00fe01f8009038a071c0998005005205bc44d80410642106c1e2904f0092043c0084049801207140e38133000a00a40bc889b007e05bc0208321020e4f8c2e8819d019e106c1e2904f007a01ec03e8a5304f6064c0268112807f006c00481c5038e04cc002804727c616fc2e3802901ce05ac04983c5129e0654028816f03aa05e401c803f013e0134151403f809a00fc74f4047820e00a2021c0510c8e059c36340418c9e195c0af40298012046c01c80410052010c791841b038e034c8738189014234cc35d94f1071e04e41e040438036002405783c507a244e482780668053006c0208009007240dc0e281c7033204cc002804320261b14358804f0d2200a40bd8d0c808700e481b8009038a071c0cc80410086027414340438036019a002cef1000a44e2020c009007205548379279098e193432a85bf0b8e0104093903702c205ac11d81f8808300e4588804921cd00fe72791ab24bd00e6018941d00ca077a01bc1171a4604545d8401b8012006a006c6b9001700dc0048143000a1aec35486b3023600e4092800b030e021c11c800d031a414c7c18bf1007e002401b86bb0016021c006818d020e00240c68f8302361acc35480050d7605fc23e81e1061a12bc2be8a1a807f041c003817d27a200fc11e8322807f01042518011061a085c2be808905fa1014071400d80121aec0058087047200e4092811b0d661aa401b8143000a001c7e780cb04364f445f8818308fa0c342be9001202a3f847838f351d3a011c05f822c801700e4004811b0d661aa40a180050d760f44101800d0942002c28180a5061e0c4c1178235202a3f84783857d0aa200fa01bc0090286001435d8039006e0f44101800d0942002c28180a5061e0c4c1178235202a3f8478380e5027600fe0218e330776387ca1b40378072002401b818d0089) (q (ReplayFast.packedGroup 3 0x44000869105de000c0008d290021000e01c80050016000c01c80050056002ca818837216e0cac03740018062001c000802b0072003c10f805b19b20d04a0e8226801f001c000802b0072003c17090a70682047a007c02b0072259400340018062042c0b180010096000e19580548003042c0b180390056138c0048003002619dc000800f007a1a3c07e801f006a414c05582be801f1b5c007855d0026001c33b802b1542008433685e10706005c0f28023004a00d4240801c804b00e400385832445008e001800122ed005e115855f000a43c43ca400f8012000c000800f002e037c58892a0801f003c00983770caa) (ReplayFast.packedGroup 2 0x9000205c4000800900060054002800d031a055c0704005801200040cb8005014e04ca002c001001200640cf40038002127c0048001039e01dc07a8171033e05940cb8007004e3c7c10a80030009001e0008009033e05940cb8f1f01c1001600d9158800700240008015039603fa000d41d0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30614 : (runProg 6 (evenMask 217) (s30614,get4 s30614 0) p30614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h64 h78 h79 h86 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30614 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3797,(R (R Z7839 u46 46) u64 64),(R u1 Z8 1)⟩,⟨Z926,(R Z5166 u86 86),Z926,Z926⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z7025,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4188 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),Z5425,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7267,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4488 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1394,Z5568,Z1394,Z1394⟩,⟨(R Z2448 u103 103),(R Z6614 u46 46),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3259,(R Z7482 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z700 78),Z4702,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1712,Z5810,Z1712,Z1712⟩,⟨Z2665,Z6836,Z2665,Z2665⟩,⟨Z3500,(R Z7687 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5189 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2081 u103 103),Z6140,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2896,Z7054,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z256 78),Z4295,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 Z1279 121),Z5476,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u106 106),Z6406,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3083 124),Z7293,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4576 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u94 94),(R Z5676 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2487,(R Z6659 u46 46),Z2487,Z2487⟩,⟨Z3321,Z7540,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),(R Z5081 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1805,Z5837,Z1805,Z1805⟩,⟨(R u124 Z2706 124),(R Z6882 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3637,(R (R Z7729 u46 46) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3910,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5357 u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2159 u46 46),Z6210,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2920 57),Z7147,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4344,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1336 u94 94),Z5508,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2339,Z6470,Z2339,Z2339⟩,⟨(R u124 Z3101 124),Z7385,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4618,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1557 32),(R Z5703 u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2503,(R Z6694 u46 46),Z2503,Z2503⟩,⟨Z3376,Z7600,Z3376,Z3376⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5105 u86 86) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1838 4),Z5865,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6931 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3707,(R Z7791 u46 46),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4156 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1157 87),Z5399,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2220,(R Z6290 u64 64),Z2220,Z2220⟩,⟨(R u121 Z2943 121),(R Z7201 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4396,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5550 u106 106),Z1372,Z1372⟩,⟨Z2407,Z6526,Z2407,Z2407⟩,⟨Z3205,(R Z7433 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z638 79),Z4658,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1612 32),(R Z5785 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,Z6743,Z2602,Z2602⟩,⟨Z3427,Z7662,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5137 u86 86) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z6006,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z6989,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3739,(R (R Z7814 u46 46) u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7844 u46 46),(R u1 Z13 1)⟩,⟨(R u87 Z948 87),(R Z5172 u86 86),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u39 Z2038 39),(R Z6086 u46 46),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7030 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4268 u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5444 u102 102) u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2249,Z6370,Z2249,Z2249⟩,⟨(R u57 Z3014 57),Z7275,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,(R Z4506 u102 102),Z517,Z517⟩,⟨(R Z1418 u60 60),Z5573,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2463,(R Z6626 u64 64),Z2463,Z2463⟩,⟨(R u124 Z3291 124),(R Z7487 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4714,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1736,Z5817,Z1736,Z1736⟩,⟨Z2679,(R Z6855 u64 64),Z2679,Z2679⟩,⟨Z3574,Z7702,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z5323,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2089 57),Z6158,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2902,Z7077,Z2902,Z2902⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4300,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u30 Z1294 30),Z5483,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2319 u46 46),Z6426,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3088 124),Z7308,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4588 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5683 u102 102),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2491,Z6666,Z2491,Z2491⟩,⟨Z3337,(R Z7556 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z747 79),(R Z5087 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1816 u103 103),Z5845,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),Z6898,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3651,(R Z7772 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4126 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5373 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2194,Z6222,Z2194,Z2194⟩,⟨(R u121 Z2931 121),(R Z7162 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4356,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1340 u94 94),(R Z5525 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2346,Z6482,Z2346,Z2346⟩,⟨Z3105,Z7390,Z3105,Z3105⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4626,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u79 Z1591 79),(R Z5760 u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6702,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,Z7618,Z3384,Z3384⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5109 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u68 Z1854 68),Z5958,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z6944,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3719,(R Z7795 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4164 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1163 87),Z5406,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2225,Z6306,Z2225,Z2225⟩,⟨(R u57 Z2952 57),Z7221,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4404,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z5554,Z1376,Z1376⟩,⟨(R u39 Z2415 39),Z6574,(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨(R Z3209 u94 94),Z7455,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z645,Z4670,Z645,Z645⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5794,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2611,(R Z6792 u64 64),Z2611,Z2611⟩,⟨Z3443,(R Z7672 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z885,(R (R Z5151 u86 86) u106 106),Z885,Z885⟩,⟨(R Z1946 u46 46),Z6018,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2763 53),(R Z7008 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3760,(R Z7822 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R Z7849 u46 46),(R u1 Z18 1)⟩,⟨(R u87 Z961 87),(R Z5177 u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2046,(R Z6100 u64 64),Z2046,Z2046⟩,⟨(R Z2880 u64 64),(R Z7035 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4280,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R Z5452 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u60 60),Z6382,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7280,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4554 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u124 Z1430 124),Z5579,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6638 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u124 Z3296 124),Z7507,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z735 79),Z4720,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1762 u106 106),Z5823,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2692 u60 60),(R Z6868 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3585,(R Z7708 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3878,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5332,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2125 121),Z6170,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2906,Z7083,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z339 4),Z4311,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u30 Z1305 30),Z5492,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2323,Z6442,Z2323,Z2323⟩,⟨(R u124 Z3093 124),Z7338,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4598,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1507 30),(R Z5688 u102 102),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2495,(R Z6674 u46 46),Z2495,Z2495⟩,⟨Z3352,(R Z7560 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),(R Z5093 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1825 4),Z5852,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z6909,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3675,(R Z7778 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4136 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1079,(R Z5381 u106 106),Z1079,Z1079⟩,⟨Z2202,Z6242,Z2202,Z2202⟩,⟨(R u121 Z2935 121),Z7174,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4374 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,(R Z5530 u102 102),Z1347,Z1347⟩,⟨(R u78 Z2384 78),(R Z6491 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7399,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4636,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5770 u106 106),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6712 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,(R (R Z7629 u46 46) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5128 u86 86) u102 102) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z6966,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3726,Z7803,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4172 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1176 87),Z5413,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2234,Z6326,Z2234,Z2234⟩,⟨(R u57 Z2956 57),Z7242,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,Z4416,Z440,Z440⟩,⟨Z1386,Z5559,Z1386,Z1386⟩,⟨(R u79 Z2431 79),(R Z6586 u46 46),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3234 u64 64),Z7462,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4676,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1680,Z5800,Z1680,Z1680⟩,⟨Z2639,(R Z6805 u64 64),Z2639,Z2639⟩,⟨Z3470,(R Z7677 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z899,(R (R Z5156 u86 86) u106 106),Z899,Z899⟩,⟨(R u39 Z1982 39),Z6030,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2806,Z7013,Z2806,Z2806⟩,⟨Z3775,(R (R Z7829 u46 46) u64 64),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5182 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6122,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2890,Z7045,Z2890,Z2890⟩⟩,⟨⟨(R Z249 u14 14),Z4290,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5468 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2276 124),Z6394,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3038 121),(R Z7286 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z543,(R Z4564 u106 106),Z543,Z543⟩,⟨Z1447,Z5586,Z1447,Z1447⟩,⟨Z2483,(R Z6652 u64 64),Z2483,Z2483⟩,⟨Z3304,Z7533,Z3304,Z3304⟩⟩,⟨⟨(R u79 Z739 79),(R Z5074 u86 86),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u39 Z1782 39),Z5830,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2698,(R Z6874 u46 46),Z2698,Z2698⟩,⟨Z3619,Z7720,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z5338,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2150,Z6186,Z2150,Z2150⟩,⟨Z2910,(R Z7117 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z346 4),(R Z4324 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,Z5501,Z1328,Z1328⟩,⟨Z2330,Z6458,Z2330,Z2330⟩,⟨(R u124 Z3097 124),Z7364,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4606,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5697 u102 102),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2499,(R Z6686 u64 64),Z2499,Z2499⟩,⟨Z3359,Z7582,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),(R Z5098 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1833 4),Z5858,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6913 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3684,Z7784,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4144 u86 86) u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5390,Z1088,Z1088⟩,⟨Z2212,Z6274,Z2212,Z2212⟩,⟨(R u121 Z2939 121),Z7194,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4386,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R Z5544 u106 106),Z1363,Z1363⟩,⟨Z2402,Z6506,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7426,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4648,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5779 u106 106),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2576,Z6728,Z2576,Z2576⟩,⟨Z3420,(R Z7642 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5132 u86 86) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z6979,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3733,(R Z7808 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4182 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1180 87),(R Z5421 u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2238,Z6338,Z2238,Z2238⟩,⟨(R u121 Z2977 121),Z7260,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z464,(R (R Z4476 u102 102) u106 106),Z464,Z464⟩,⟨Z1390,Z5564,Z1390,Z1390⟩,⟨Z2439,(R Z6600 u64 64),Z2439,Z2439⟩,⟨Z3245,Z7476,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z691 78),Z4688,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1698 65),Z5805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6825 u46 46),Z2659,Z2659⟩,⟨Z3491,(R Z7682 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z914,(R Z5161 u86 86),Z914,Z914⟩,⟨(R u39 Z1995 39),Z6050,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u53 Z2817 53),Z7020,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3782,Z7834,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,Z7840,(R u1 Z9 1)⟩,⟨(R Z938 u23 23),(R Z5168 u86 86),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u39 Z2031 39),Z6078,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7026 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4254,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1205 u23 23),Z5426,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,⟨(R u57 Z3011 57),Z7270,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R Z4492 u102 102),Z493,Z493⟩,⟨(R u32 Z1395 32),Z5570,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2454,(R Z6616 u46 46),Z2454,Z2454⟩,⟨Z3260,(R Z7483 u46 46),Z3260,Z3260⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4704,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1729,Z5812,Z1729,Z1729⟩,⟨Z2666,Z6851,Z2666,Z2666⟩,⟨Z3501,Z7699,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z5192 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2082 u102 102),Z6142,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2899,Z7056,Z2899,Z2899⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z4296,(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R u121 Z1280 121),Z5477,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨(R u124 Z3084 124),Z7299,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4582 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u94 94),(R Z5678 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2488,(R Z6660 u46 46),Z2488,Z2488⟩,⟨Z3323,(R Z7545 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),(R Z5082 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u103 103),Z5839,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2709 124),Z6884,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3641,Z7730,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3914,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5359 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2161 u46 46),Z6212,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),(R Z7148 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4346,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1337 u94 94),(R (R Z5522 u102 102) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2342,Z6471,Z2342,Z2342⟩,⟨(R u124 Z3102 124),Z7386,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4620,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1560 32),(R Z5704 u102 102),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2504,(R Z6696 u46 46),Z2504,Z2504⟩,⟨Z3378,(R Z7601 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5106 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1848 68),Z5868,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6934,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3710,(R Z7792 u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4158 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1158 87),Z5401,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2221,Z6294,Z2221,Z2221⟩,⟨(R u121 Z2944 121),Z7207,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4398,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5551,Z1373,Z1373⟩,⟨(R u39 Z2409 39),(R Z6530 u64 64),(R u39 Z2409 39),(R u39 Z2409 39)⟩,⟨(R Z3206 u94 94),Z7438,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u79 Z639 79),Z4660,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1614 32),(R Z5788 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2607,Z6759,Z2607,Z2607⟩,⟨Z3428,(R Z7663 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z859,(R (R Z5148 u86 86) u106 106),Z859,Z859⟩,⟨(R u117 Z1917 117),Z6010,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R Z6991 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3756,(R Z7816 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R (R Z7845 u46 46) u64 64),(R u1 Z14 1)⟩,⟨(R u87 Z950 87),(R Z5173 u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u39 Z2039 39),Z6090,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2859,(R Z7031 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z206 65),(R Z4274 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R Z5447 u102 102),Z1235,Z1235⟩,⟨Z2255,Z6372,Z2255,Z2255⟩,⟨(R u57 Z3015 57),(R Z7277 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4508 u102 102),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1423,Z5575,Z1423,Z1423⟩,⟨Z2472,(R Z6628 u64 64),Z2472,Z2472⟩,⟨Z3292,(R Z7488 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u79 Z732 79),Z4716,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1741,Z5819,Z1741,Z1741⟩,⟨Z2689,(R Z6859 u46 46),Z2689,Z2689⟩,⟨Z3575,Z7703,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z5325,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2095 57),Z6162,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2903,Z7079,Z2903,Z2903⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4306,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u30 Z1299 30),Z5484,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2320 u46 46),Z6430,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3090 124),Z7315,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4590,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5685 u102 102),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2492,(R Z6669 u64 64),Z2492,Z2492⟩,⟨Z3339,(R Z7557 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z748 79),(R Z5088 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u103 103),Z5846,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2724 53),(R Z6900 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,Z7773,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4130 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5375 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2195,Z6226,Z2195,Z2195⟩,⟨(R u121 Z2932 121),Z7165,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4362,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1341,(R Z5526 u102 102),Z1341,Z1341⟩,⟨Z2347,Z6486,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7391 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4628,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5764 u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6706 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,Z7620,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z791 79),(R Z5110 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1857 68),Z5962,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z6945 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3721,(R Z7796 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4166 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1164 87),Z5407,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2228,Z6314,Z2228,Z2228⟩,⟨(R u57 Z2953 57),(R Z7223 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4406,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5555,Z1378,Z1378⟩,⟨(R u39 Z2418 39),Z6578,(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨Z3211,Z7456,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z679 78),Z4671,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1623 32),Z5795,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2613,Z6798,Z2613,Z2613⟩,⟨Z3445,(R Z7674 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z888,(R (R Z5152 u86 86) u106 106),Z888,Z888⟩,⟨(R Z1948 u46 46),Z6022,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2780 117),Z7009,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3761,Z7824,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R (R Z7850 u46 46) u64 64),(R u65 Z20 65)⟩,⟨Z967,(R Z5178 u86 86),Z967,Z967⟩,⟨Z2056,Z6110,Z2056,Z2056⟩,⟨(R Z2881 u64 64),(R Z7036 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z225,Z4284,Z225,Z225⟩,⟨(R u121 Z1265 121),(R Z5453 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2268 u60 60),(R Z6386 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7281,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4556 u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u124 Z1435 124),Z5580,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2479 u64 64),Z6642,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3298,(R Z7508 u46 46),Z3298,Z3298⟩⟩,⟨⟨(R u79 Z736 79),Z4730,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5824,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2693,(R Z6870 u46 46),Z2693,Z2693⟩,⟨Z3595,Z7709,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z5333,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2126 121),Z6174,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2907,Z7087,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z340 4),Z4312,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,Z5494,Z1316,Z1316⟩,⟨Z2325,(R Z6446 u64 64),Z2325,Z2325⟩,⟨(R u124 Z3094 124),Z7341,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4600,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1509 30),(R Z5689 u102 102),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2496,(R Z6676 u46 46),Z2496,Z2496⟩,⟨Z3353,(R Z7561 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z752 79),(R Z5094 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1827 4),Z5853,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6910,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3677,Z7779,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4141 u86 86) u102 102),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1082,Z5382,Z1082,Z1082⟩,⟨Z2207,Z6246,Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z7180,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4376 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,(R Z5531 u102 102),Z1349,Z1349⟩,⟨(R u78 Z2390 78),(R Z6492 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7407 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4642,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u87 Z1597 87),(R Z5773 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6716,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,Z7637,Z3415,Z3415⟩⟩,⟨⟨Z811,(R (R Z5129 u86 86) u102 102),Z811,Z811⟩,⟨(R u68 Z1863 68),Z5978,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z6968,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3727,(R Z7804 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4174 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1177 87),Z5414,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2235,Z6330,Z2235,Z2235⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7244 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z450,Z4418,Z450,Z450⟩,⟨Z1387,Z5560,Z1387,Z1387⟩,⟨Z2433,Z6590,Z2433,Z2433⟩,⟨(R Z3235 u64 64),(R Z7464 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4678,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),Z5801,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6812,Z2648,Z2648⟩,⟨Z3471,(R Z7678 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z905,(R Z5157 u86 86),Z905,Z905⟩,⟨(R u39 Z1984 39),Z6034,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u53 Z2807 53),(R Z7015 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3776,Z7830,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5183 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6126,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2893,Z7048,Z2893,Z2893⟩⟩,⟨⟨(R Z250 u14 14),Z4291,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1274 121),(R Z5471 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2278 124),(R Z6398 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3039 121),(R Z7287 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,(R Z4567 u106 106),Z546,Z546⟩,⟨(R u30 Z1450 30),(R (R Z5670 u102 102) u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2484,Z6654,Z2484,Z2484⟩,⟨(R u124 Z3307 124),Z7534,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z5076 u86 86) u102 102),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1789,Z5831,Z1789,Z1789⟩,⟨(R u124 Z2700 124),(R Z6877 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3620,(R Z7723 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z5339,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨Z2911,(R Z7124 u46 46),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z347 4),(R Z4332 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1329,Z5502,Z1329,Z1329⟩,⟨Z2332,Z6462,Z2332,Z2332⟩,⟨(R u124 Z3098 124),(R Z7369 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4608,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1518 30),(R Z5698 u102 102),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2500,(R Z6688 u64 64),Z2500,Z2500⟩,⟨Z3372,(R Z7584 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z756 79),(R Z5100 u86 86),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1834 4),Z5859,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6914,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3686,Z7785,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4150 u86 86) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u30 Z1090 30),Z5391,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2215,(R Z6278 u46 46),Z2215,Z2215⟩,⟨(R u121 Z2940 121),Z7197,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4388,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R Z5546 u106 106),Z1364,Z1364⟩,⟨(R u39 Z2403 39),Z6510,(R u39 Z2403 39),(R u39 Z2403 39)⟩,⟨Z3158,Z7428,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z634 78),Z4651,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5781 u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2581,(R Z6730 u64 64),Z2581,Z2581⟩,⟨Z3422,(R Z7656 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5133 u86 86) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 (R u39 Z1874 39) 53),Z5998,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u53 Z2756 53),Z6980,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3735,Z7809,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4183 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1181 87),Z5422,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2239,Z6342,Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R Z7261 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4478 u102 102),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1391,Z5565,Z1391,Z1391⟩,⟨(R u79 Z2440 79),Z6602,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3246,(R Z7478 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z693 78),Z4690,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1700 65),Z5806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6826,Z2660,Z2660⟩,⟨Z3493,(R Z7683 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R Z915 u86 86),(R Z5163 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u39 Z1998 39),Z6054,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u53 (R u39 Z2818 39) 53),(R Z7021 u64 64),(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩,⟨Z3787,Z7835,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3801,(R Z7841 u64 64),(R u1 Z11 1)⟩,⟨(R Z940 u23 23),(R Z5170 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u39 Z2032 39),Z6080,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u117 Z2843 117),Z7028,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4256,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1215 87),Z5427,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2246,Z6358,Z2246,Z2246⟩,⟨(R u57 Z3012 57),Z7273,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4496 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1396,Z5571,Z1396,Z1396⟩,⟨Z2459,Z6618,Z2459,Z2459⟩,⟨Z3261,(R Z7484 u46 46),Z3261,Z3261⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4706,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1734,Z5813,Z1734,Z1734⟩,⟨Z2667,(R Z6852 u46 46),Z2667,Z2667⟩,⟨Z3505,Z7700,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z5315 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨Z2900,Z7066,Z2900,Z2900⟩⟩,⟨⟨Z281,Z4298,Z281,Z281⟩,⟨Z1282,Z5479,Z1282,Z1282⟩,⟨(R Z2316 u46 46),Z6418,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3085 124),Z7305,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4584 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1498 u94 94),(R Z5679 u102 102),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2489,Z6662,Z2489,Z2489⟩,⟨Z3325,(R Z7551 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),(R Z5084 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1814 u103 103),Z5842,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2710 124),Z6895,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3642,(R Z7731 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3935 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5361 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2162 u46 46),Z6214,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2929 57),Z7155,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4350,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,(R Z5523 u102 102),Z1338,Z1338⟩,⟨Z2344,Z6474,Z2344,Z2344⟩,⟨(R u124 Z3103 124),(R Z7387 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z599,Z4622,Z599,Z599⟩,⟨Z1566,(R Z5707 u102 102),Z1566,Z1566⟩,⟨Z2505,(R (R Z6698 u46 46) u64 64),Z2505,Z2505⟩,⟨Z3380,Z7602,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5107 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1851 68),Z5871,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z6940,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3712,(R (R Z7793 u46 46) u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4160 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1160 87),Z5402,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2222,Z6298,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z7209,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4400,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,Z5552,Z1374,Z1374⟩,⟨(R u39 Z2412 39),(R Z6532 u64 64),(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨(R Z3207 u94 94),Z7439,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u79 Z640 79),Z4666,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5789,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2608,Z6779,Z2608,Z2608⟩,⟨Z3430,(R Z7666 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z864,(R (R Z5149 u86 86) u106 106),Z864,Z864⟩,⟨Z1937,(R Z6014 u46 46),Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z7003,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3758,(R Z7819 u46 46),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,Z7846,(R u1 Z15 1)⟩,⟨(R u87 Z954 87),(R Z5174 u86 86),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2044,Z6094,Z2044,Z2044⟩,⟨Z2865,(R (R Z7033 u46 46) u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z207 65),(R Z4275 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R Z5449 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,Z6374,Z2264,Z2264⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7278,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4510 u102 102),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u124 Z1424 124),Z5576,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6630,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3293,Z7504,Z3293,Z3293⟩⟩,⟨⟨(R u79 Z733 79),Z4718,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5821,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2690 u60 60),Z6863,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3581,(R Z7704 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5328 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2121 121),(R Z6166 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2904,Z7080,Z2904,Z2904⟩⟩,⟨⟨Z334,Z4309,Z334,Z334⟩,⟨(R u30 Z1300 30),Z5486,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2321,(R Z6434 u46 46),Z2321,Z2321⟩,⟨(R u124 Z3091 124),Z7330,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4592,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5686 u102 102),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2493,(R Z6670 u64 64),Z2493,Z2493⟩,⟨Z3341,Z7558,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5090 u86 86) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z5848,Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z6901,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3672,(R Z7775 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4132 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5376 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2196,(R Z6232 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2933 121),(R Z7166 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4364,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1343,(R Z5527 u102 102),Z1343,Z1343⟩,⟨Z2377,(R Z6489 u64 64),Z2377,Z2377⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7394 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4632,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u87 Z1594 87),(R Z5766 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6708 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,(R Z7622 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z793 79),(R Z5113 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1859 68),Z5966,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z6958 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3722,Z7797,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4168 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1169 87),Z5408,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2230,Z6318,Z2230,Z2230⟩,⟨(R u57 Z2954 57),(R Z7226 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z5557,Z1381,Z1381⟩,⟨Z2428,Z6580,Z2428,Z2428⟩,⟨(R Z3232 u64 64),(R Z7457 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4672,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5796,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2623,Z6801,Z2623,Z2623⟩,⟨Z3446,Z7675,Z3446,Z3446⟩⟩,⟨⟨Z889,(R (R Z5153 u86 86) u106 106),Z889,Z889⟩,⟨(R Z1949 u46 46),(R Z6026 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2781 117),Z7010,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3762,(R Z7826 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R (R Z7851 u46 46) u64 64),(R u65 Z21 65)⟩,⟨Z970,(R Z5179 u86 86),Z970,Z970⟩,⟨Z2073,Z6114,Z2073,Z2073⟩,⟨(R Z2883 u64 64),Z7038,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z228,Z4286,Z228,Z228⟩,⟨(R u121 Z1268 121),(R Z5464 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2274 124),(R Z6388 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3036 121),(R Z7282 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4558 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u124 Z1436 124),Z5582,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2481,Z6646,Z2481,Z2481⟩,⟨(R u124 Z3301 124),Z7510,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4731,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5827,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u124 Z2694 124),Z6871,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3596,Z7715,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z5334,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,Z7090,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z341 4),Z4314,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,Z5497,Z1317,Z1317⟩,⟨Z2326,(R Z6448 u64 64),Z2326,Z2326⟩,⟨(R u124 Z3095 124),(R Z7342 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4602,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5691 u102 102),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2497,Z6678,Z2497,Z2497⟩,⟨Z3355,(R (R Z7563 u46 46) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z753 79),(R Z5095 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1828 4),Z5855,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6911,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3680,(R Z7781 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4142 u86 86) u102 102),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u30 Z1084 30),Z5383,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2208,Z6262,Z2208,Z2208⟩,⟨(R u121 Z2937 121),Z7186,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,(R Z4382 u106 106),Z387,Z387⟩,⟨Z1355,(R Z5542 u106 106),Z1355,Z1355⟩,⟨(R (R Z2395 u102 102) u106 106),Z6498,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7409,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4644,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u79 Z1598 79),(R Z5777 u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6724,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R Z7639 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5130 u86 86) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),Z5982,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z6970 u64 64),Z2753,Z2753⟩,⟨Z3729,Z7805,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4176 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1178 87),Z5417,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2236,(R Z6334 u46 46),Z2236,Z2236⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7245,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4419,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1388,Z5561,Z1388,Z1388⟩,⟨(R u79 Z2434 79),Z6594,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3237,(R Z7467 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z687 78),Z4680,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),Z5802,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6823,Z2649,Z2649⟩,⟨Z3472,Z7680,Z3472,Z3472⟩⟩,⟨⟨(R Z911 u86 86),(R Z5158 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u39 Z1985 39),Z6042,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u53 Z2808 53),Z7016,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3778,(R Z7831 u64 64),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5185 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6134,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2894,Z7051,Z2894,Z2894⟩⟩,⟨⟨(R Z253 u14 14),Z4292,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5472 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2285 124),(R Z6400 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3040 121),(R (R Z7289 u46 46) u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4568 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,(R (R Z5671 u102 102) u106 106),Z1473,Z1473⟩,⟨Z2485,(R Z6657 u46 46),Z2485,Z2485⟩,⟨(R Z3314 u96 96),(R Z7535 u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z5078 u86 86) u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1794,Z5833,Z1794,Z1794⟩,⟨(R u124 Z2701 124),(R Z6878 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3629,(R Z7727 u46 46),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5354 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2157 u46 46),Z6202,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2914 57),Z7140,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4336,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,Z5504,Z1330,Z1330⟩,⟨Z2334,Z6466,Z2334,Z2334⟩,⟨(R u124 Z3099 124),Z7371,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4614,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R Z5700 u102 102),Z1553,Z1553⟩,⟨Z2501,(R Z6690 u46 46),Z2501,Z2501⟩,⟨Z3373,Z7585,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),(R Z5101 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1836 4),Z5862,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z6916 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3691,(R Z7786 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4152 u86 86) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1093 30),Z5396,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2216,Z6282,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z7198 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4390,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R Z5547 u106 106),Z1368,Z1368⟩,⟨Z2404,(R Z6518 u46 46),Z2404,Z2404⟩,⟨(R (R Z3179 u46 46) u64 64),Z7429,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4652,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5782 u106 106),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2582,Z6733,Z2582,Z2582⟩,⟨Z3424,(R Z7659 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5134 u86 86) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),Z6000,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),(R Z6981 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3737,Z7810,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4184 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z5423,Z1182,Z1182⟩,⟨Z2240,(R Z6346 u64 64),Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z7262,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4480 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1392,Z5566,Z1392,Z1392⟩,⟨(R u79 Z2443 79),Z6606,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3247,(R Z7479 u46 46),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z696 78),Z4692,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1703 65),Z5807,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,(R Z6828 u64 64),Z2661,Z2661⟩,⟨Z3495,(R (R Z7684 u46 46) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z916 u86 86),(R Z5164 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u39 Z2001 39),Z6058,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u53 (R u39 Z2820 39) 53),(R Z7023 u46 46),(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩,⟨Z3789,(R Z7836 u64 64),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R Z7843 u46 46),(R u1 Z12 1)⟩,⟨Z941,(R Z5171 u86 86),Z941,Z941⟩,⟨(R u39 Z2033 39),Z6082,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7029,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4266 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1218 87),Z5429,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2247,Z6366,Z2247,Z2247⟩,⟨(R u57 Z3013 57),(R Z7274 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4500 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1399 32),Z5572,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2461,Z6622,Z2461,Z2461⟩,⟨Z3263,(R (R Z7485 u46 46) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4708,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,⟨Z2670,Z6853,Z2670,Z2670⟩,⟨Z3550,(R Z7701 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z5322,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2086 57),(R Z6154 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2901,Z7076,Z2901,Z2901⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4299,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1288,Z5480,Z1288,Z1288⟩,⟨(R Z2318 u46 46),Z6422,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 Z3087 124),(R Z7306 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4586 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,(R Z5681 u102 102),Z1499,Z1499⟩,⟨Z2490,Z6664,Z2490,Z2490⟩,⟨Z3331,Z7555,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z746 79),(R Z5086 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z5843,Z1815,Z1815⟩,⟨Z2715,Z6896,Z2715,Z2715⟩,⟨Z3649,Z7770,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3958,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5362 u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2189,(R Z6218 u46 46),Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z7160,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4352,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1339 u94 94),(R Z5524 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2345,(R Z6478 u46 46),Z2345,Z2345⟩,⟨(R u124 Z3104 124),Z7389,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z619,Z4624,Z619,Z619⟩,⟨(R u87 Z1590 87),(R Z5759 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2506,(R (R Z6700 u46 46) u64 64),Z2506,Z2506⟩,⟨Z3382,Z7615,Z3382,Z3382⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5108 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1853 68),Z5954,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R Z6942 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3713,Z7794,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4162 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1161 87),Z5404,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2224,Z6302,Z2224,Z2224⟩,⟨(R u57 Z2951 57),Z7210,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5553,Z1375,Z1375⟩,⟨Z2413,Z6570,Z2413,Z2413⟩,⟨(R Z3208 u94 94),(R Z7443 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u79 Z641 79),Z4668,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5792,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2610,Z6787,Z2610,Z2610⟩,⟨Z3441,Z7670,Z3441,Z3441⟩⟩,⟨⟨Z882,(R (R Z5150 u86 86) u106 106),Z882,Z882⟩,⟨(R Z1945 u46 46),(R Z6016 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),(R Z7005 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3759,Z7820,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R Z7847 u64 64),(R u1 Z16 1)⟩,⟨(R u87 Z956 87),(R Z5176 u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2045,(R Z6098 u64 64),Z2045,Z2045⟩,⟨Z2878,Z7034,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z208 65),Z4278,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R Z5450 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u60 60),Z6378,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7279 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4512 u102 102),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u124 Z1429 124),Z5577,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6634,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R u124 Z3295 124),Z7506,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4719,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1761 u102 102),Z5822,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2691 u60 60),Z6866,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3583,Z7706,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3877,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z5331,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2123 121),(R Z6168 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2905,(R Z7081 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z335 4),Z4310,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,Z5487,Z1302,Z1302⟩,⟨Z2322,Z6438,Z2322,Z2322⟩,⟨(R u124 Z3092 124),Z7335,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4596,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1505 30),(R Z5687 u102 102),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2494,(R Z6672 u64 64),Z2494,Z2494⟩,⟨Z3351,Z7559,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5092 u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1822 4),Z5849,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6902,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3674,Z7776,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4134 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5380 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2198,Z6234,Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R Z7171 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4368,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R Z5528 u102 102),Z1346,Z1346⟩,⟨(R u78 Z2378 78),(R Z6490 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7396 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4634,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1595 79),(R Z5767 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,(R Z7627 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z797 78),(R Z5114 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1860 68),Z5970,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6964,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3725,Z7800,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4170 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1172 87),Z5411,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2233,Z6322,Z2233,Z2233⟩,⟨(R u57 Z2955 57),(R Z7237 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,Z4414,Z436,Z436⟩,⟨Z1384,Z5558,Z1384,Z1384⟩,⟨Z2430,Z6582,Z2430,Z2430⟩,⟨(R Z3233 u64 64),(R Z7460 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4674,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u1 Z1663 1),Z5798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z6802 u46 46),Z2634,Z2634⟩,⟨Z3469,Z7676,Z3469,Z3469⟩⟩,⟨⟨Z890,(R (R Z5155 u86 86) u106 106),Z890,Z890⟩,⟨(R Z1950 u46 46),(R Z6028 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2784 117),(R Z7012 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3763,(R Z7827 u46 46),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z7852 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5181 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2076,Z6118,Z2076,Z2076⟩,⟨(R Z2885 u64 64),Z7039,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z244,Z4288,Z244,Z244⟩,⟨(R u121 Z1270 121),(R Z5465 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2275,Z6390,Z2275,Z2275⟩,⟨(R u121 Z3037 121),Z7285,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4560 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1441 u96 96),Z5583,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2482,(R Z6650 u64 64),Z2482,Z2482⟩,⟨(R u124 Z3302 124),(R Z7511 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z738 79),Z4732,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨(R u124 Z2697 124),(R Z6873 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3613,(R Z7719 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z5336,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2131 u106 106),Z6182,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2909,Z7116,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z345 4),Z4316,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,Z5499,Z1322,Z1322⟩,⟨Z2328,Z6450,Z2328,Z2328⟩,⟨(R u124 Z3096 124),Z7350,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5692 u102 102),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2498,Z6682,Z2498,Z2498⟩,⟨Z3357,(R Z7577 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R Z5096 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1831 4),Z5856,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6912,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3683,(R Z7783 u46 46),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4143 u86 86) u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u30 Z1087 30),Z5389,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2210,Z6272,Z2210,Z2210⟩,⟨(R u121 Z2938 121),Z7188,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4384 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5543 u106 106),Z1358,Z1358⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7410 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4646,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5778 u106 106),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,⟨Z3418,Z7640,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5131 u86 86) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1865,Z5986,Z1865,Z1865⟩,⟨(R u53 Z2754 53),Z6976,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3732,Z7806,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4181 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1179 87),(R Z5419 u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2237,(R Z6336 u46 46),Z2237,Z2237⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7259,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4420,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1389,Z5562,Z1389,Z1389⟩,⟨(R u79 Z2437 79),(R Z6597 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3243,(R Z7475 u46 46),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z689 78),Z4686,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1694 65),Z5803,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6824,Z2658,Z2658⟩,⟨Z3489,(R Z7681 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z913 u86 86),(R Z5159 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u39 Z1986 39),Z6046,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u53 (R u39 Z2809 39) 53),(R Z7018 u46 46),(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩,⟨Z3780,(R Z7833 u46 46),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5186 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6138,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2895,(R Z7052 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R Z254 u14 14),Z4294,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1277 121),Z5474,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2287 124),Z6402,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3041 121),(R Z7291 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4572 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u94 94),(R Z5675 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2486,(R Z6658 u46 46),Z2486,Z2486⟩,⟨Z3319,(R Z7538 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z5080 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,Z5834,Z1799,Z1799⟩,⟨(R u124 Z2703 124),(R (R Z6880 u46 46) u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3633,(R Z7728 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1023,(R Z5356 u102 102),Z1023,Z1023⟩,⟨(R Z2158 u46 46),Z6206,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7144 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4340,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1335 u94 94),Z5505,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2336,Z6469,Z2336,Z2336⟩,⟨(R u124 Z3100 124),Z7375,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4616,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1554 32),(R Z5701 u102 102),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2502,(R Z6692 u46 46),Z2502,Z2502⟩,⟨Z3375,Z7599,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z5103 u86 86) u102 102),Z758,Z758⟩,⟨(R u4 Z1837 4),Z5864,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6930,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3692,(R Z7790 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4154 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1156 87),Z5397,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2219,Z6286,Z2219,Z2219⟩,⟨(R u121 Z2942 121),Z7200,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4392,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5549 u106 106),Z1369,Z1369⟩,⟨(R u39 Z2406 39),Z6522,(R u39 Z2406 39),(R u39 Z2406 39)⟩,⟨Z3198,(R Z7430 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z637 79),Z4656,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1611 32),(R Z5784 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,Z6742,Z2585,Z2585⟩,⟨Z3425,Z7661,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5136 u86 86) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z6002,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u53 Z2758 53),Z6985,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3738,(R Z7812 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z175,(R Z4186 u86 86),Z175,Z175⟩,⟨(R u32 Z1197 32),Z5424,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2241,(R Z6348 u64 64),Z2241,Z2241⟩,⟨Z2999,(R Z7264 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z478 78),(R Z4484 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1393,Z5567,Z1393,Z1393⟩,⟨(R u79 Z2446 79),Z6610,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3258,Z7481,Z3258,Z3258⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4696,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1706,Z5809,Z1706,Z1706⟩,⟨Z2663,(R Z6835 u46 46),Z2663,Z2663⟩,⟨Z3498,(R Z7686 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z917,(R Z5165 u86 86),Z917,Z917⟩,⟨(R u39 Z2003 39),Z6070,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u117 Z2833 117),Z7024,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3795,(R Z7837 u46 46),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30614 ok30614)
