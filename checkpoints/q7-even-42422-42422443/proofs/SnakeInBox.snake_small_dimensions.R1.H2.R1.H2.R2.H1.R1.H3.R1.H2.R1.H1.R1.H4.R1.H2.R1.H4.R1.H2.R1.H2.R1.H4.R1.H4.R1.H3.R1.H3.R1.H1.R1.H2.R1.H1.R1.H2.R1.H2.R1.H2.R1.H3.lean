import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s28253 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 1135033558861054054) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 1117015860944044076) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 1130485979371716622) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 86870479028254) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 112156226453532) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 102260621656118) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 91268860657676) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 8926216246) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 783713202621235230) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305311) (lf 1116994970223018042) (lf 6510305311) (lf 6510305311)) (node (lf 3326217) (lf 90170020102166) (lf 3326217) (lf 3326217))) (node (node (lf 2080595983) (lf 1135020364855738446) (lf 2080595983) (lf 2080595983)) (node (lf 1630279) (lf 8486511167091189219358) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 9150666037728258162766) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309887) (lf 990893084902883376) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 86867458637852) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300615) (lf 1080959575597170734) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 16845668388) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 112159112134700) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685090965) (lf 136347495596060) (lf 12685090965) (lf 12685090965)) (node (lf 135804250415303) (lf 1026933971449659446) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 118756651761676) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 927843786880041018) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 1080950779504148510) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 9150593969139103825978) (lf 15101305049) (lf 15101305049)) (node (lf 3211543) (lf 118757322850326) (lf 3211543) (lf 3211543))) (node (node (lf 15100797081) (lf 136347495596037) (lf 15100797081) (lf 15100797081)) (node (lf 1646665) (lf 1008901980485435436) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1135032458745249876) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260753) (lf 103366441533496) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 2953019397) (lf 188423) (lf 188423)) (node (lf 34637904994319) (lf 136347495268380) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418185) (lf 8412643134799017001006) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085497268139327664) (lf 972881979761164350) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 113811198828687) (lf 136347495268357) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772698647) (lf 1080987063388209180) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 123151745499190) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121531563521933496) (lf 7010555459613533536270) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563877013) (lf 1116994971095728186) (lf 14563877013) (lf 14563877013)) (node (lf 1564861) (lf 7896125284738862252062) (lf 1564861) (lf 1564861)) (node (lf 128108474179749) (lf 963882476483821644) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326245) (lf 107762474844186) (lf 3326245) (lf 3326245))) (node (node (lf 55528357437477) (lf 1135024762768031830) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270277) (lf 1035930175722176556) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 9298276023513268551766) (lf 1941731) (lf 1941731)) (node (lf 3490139) (lf 1044956072446328892) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187975) (lf 136348368306204) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 125351036895260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579145) (lf 1026916379263713326) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 16846225512) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 1026916381478387758) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 918821190502809630) (lf 16711622825) (lf 16711622825)) (node (lf 9150593986187843141784) (lf 7600977394952135344186) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548160517701820) (lf 82473304375316) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 102265185853578) (lf 1117004865827602437) (lf 102265185853578) (lf 102265185853578)) (node (lf 8338874188302428700867) (lf 1035914782559600670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1135020364117213262) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 14765293604) (lf 3309873) (lf 3309873))) (node (node (lf 1035923583015338118) (lf 1080987063388209157) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 131948912214060) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 8855464099248444571744) (lf 8389533805) (lf 8389533805)) (node (lf 3309929) (lf 14765719640) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 1135039056419192944) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 1117024657037197356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 16845488142) (lf 909415) (lf 909415))) (node (node (lf 11476770955) (lf 1080950780913909790) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 113255335444508) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1116994970222805046) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2040053) (lf 101164465455116) (lf 2040053) (lf 2040053))) (node (node (lf 10182728842672787832836) (lf 125353251864630) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150619963546) (lf 8855220868584682405918) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794655) (lf 8855401027962940342330) (lf 794655) (lf 794655)) (node (lf 3162383) (lf 91269531746326) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 123154228576340) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 8486529181489698734110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404873) (lf 1135024762163740756) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 103365904662576) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 1080950779503951900) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967695) (lf 837765194242801710) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992432) (lf 1130512369932877872) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112159649513604) (lf 5637505031) (lf 112159649513604) (lf 112159649513604)) (node (lf 12684927125) (lf 1026938369496236060) (lf 12684927125) (lf 12684927125)) (node (lf 135804116066455) (lf 123151745450038) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 7010429358823966933006) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 102263507599418) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 7600896314765679738910) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 9150666026733141884986) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 990883187821690906) (lf 3326231) (lf 3326231))) (node (node (lf 1843353) (lf 138547525812308) (lf 1843353) (lf 1843353)) (node (lf 7047028807) (lf 1135002771930857516) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 1135043453861691476) (lf 909421) (lf 909421)) (node (lf 3424597) (lf 14765457464) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 102263507337244) (lf 1237127) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 963865983540641820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 1008901980485746734) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 16845930564) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 138547525812268) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 1080989262411497500) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297584074776) (lf 136347495645238) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121530463204868280) (lf 990895281644470286) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269787) (lf 1135009369739460666) (lf 1269787) (lf 1269787)) (node (lf 12685090993) (lf 9298077834343338311710) (lf 12685090993) (lf 12685090993)) (node (lf 9003056068993060733092) (lf 1026932871938129996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326247) (lf 990910675612794906) (lf 3326247) (lf 3326247))) (node (node (lf 1026913085091496068) (lf 126450683035653) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638143177) (lf 112155823800364) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 1135030259721961562) (lf 1958115) (lf 1958115)) (node (lf 3514795) (lf 108864402407486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 783713199668314119) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 138546787041308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353681) (lf 1135002771931217966) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 78074720927756) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1116988373152940039) (lf 14027202705) (lf 14027202705)) (node (lf 34638710399027) (lf 86867458752542) (lf 34638710399027) (lf 34638710399027)) (node (lf 50033349713947) (lf 8412634134196832010298) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 96766955749396) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 113258623828046) (lf 33537051025421) (lf 33537051025421)) (node (lf 55531042054213) (lf 8265105202209998159902) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 8486466157483194499150) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 6936804525309719674918) (lf 3178809) (lf 3178809))) (node (node (lf 3825541159) (lf 1035953265466703877) (lf 3825541159) (lf 3825541159)) (node (lf 12248998395249496195084) (lf 1008923970718318636) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693645) (lf 9298194964217533874272) (lf 7315693645) (lf 7315693645)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 86864371630108) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 918829986595913774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909359) (lf 1022425977131155478) (lf 909359) (lf 909359))) (node (node (lf 13624270987) (lf 1134993976576671774) (lf 13624270987) (lf 13624270987)) (node (lf 1532083) (lf 1080977167783411740) (lf 1532083) (lf 1532083)) (node (lf 5973401683) (lf 112156226453558) (lf 5973401683) (lf 5973401683)) (node (lf 991351) (lf 103363488743436) (lf 991351) (lf 991351))) (node (node (lf 47832447049751) (lf 136348368306230) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064438813) (lf 918821190502891550) (lf 33539064438813) (lf 33539064438813)) (node (lf 745503) (lf 1026922976333479994) (lf 745503) (lf 745503)) (node (lf 3326223) (lf 101165136543766) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 125353251864660) (lf 12819095707) (lf 12819095707)) (node (lf 118211393151171) (lf 9298194927933650157598) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789388489) (lf 131948912263252) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227975) (lf 108863462883376) (lf 3227975) (lf 3227975)))) (node (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 102258474057756) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656526) (lf 9150422825756193669166) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057856721) (lf 16845766704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81605370651179753903570950) (lf 9060433964) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1098981675520901268) (lf 123151745499164) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076770979996205891734) (lf 138546787287094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 6493947546356924235790) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893717) (lf 1008908580172857402) (lf 5972893717) (lf 5972893717)) (node (lf 4228243487) (lf 8264979101420431556638) (lf 4228243487) (lf 4228243487)) (node (lf 1859779) (lf 9150512914241415659596) (lf 1859779) (lf 1859779)) (node (lf 3277083) (lf 96767358402586) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 117656804606038) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 123151745204268) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 1117010363385856086) (lf 909411) (lf 909411)) (node (lf 3211609) (lf 104466221613116) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598023) (lf 8926167068) (lf 598023) (lf 598023)) (node (lf 97318524477583) (lf 1116988373152940060) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573325) (lf 1135002771931168814) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 15235416144) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 918829990421299246) (lf 3288473613) (lf 3288473613)) (node (lf 1405154423445192728) (lf 1117019159478976540) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 136903762043081) (lf 1080987063388209206) (lf 136903762043081) (lf 136903762043081)) (node (lf 208915598835820) (lf 107761669537806) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 50031738740763) (lf 112156226453509) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466222612656) (lf 8265069173412979130398) (lf 104466222612656) (lf 104466222612656)) (node (lf 108203214782563847118798918) (lf 8855446073854818779212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 990888686051000356) (lf 3522861) (lf 3522861))) (node (node (lf 88859811084653856798556166) (lf 136348368306266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 1026932871938015276) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 1135032458745249882) (lf 1859787) (lf 1859787)) (node (lf 3457381) (lf 14765506622) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253521) (lf 927828389891653637) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 102260621656092) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609906966672) (lf 9298167915131978907694) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859763) (lf 82472767504396) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 112159112134710) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 1116979577059901470) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034196172) (lf 8265069188806141919290) (lf 15034196172) (lf 15034196172)) (node (lf 3482023) (lf 104463537258516) (lf 3482023) (lf 3482023))) (node (node (lf 1279055281468424204) (lf 113258758094926) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 112713432342723) (lf 9298122870339612098590) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500754985) (lf 1026933971449757774) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309881) (lf 990895283255083046) (lf 3309881) (lf 3309881))) (node (node (lf 7046766629) (lf 1080989263820882020) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 1135024762163740716) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 9298194966416557129828) (lf 7315497005) (lf 7315497005)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 918821190502694940) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 95663551856686) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 16845553686) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 8925921324) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 123151745450012) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 113255335444534) (lf 5839052823) (lf 5839052823)) (node (lf 974951) (lf 990900779068473356) (lf 974951) (lf 974951))) (node (node (lf 84023517546408279848181766) (lf 138547525812278) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548475) (lf 86867458834462) (lf 1548475) (lf 1548475)) (node (lf 1843297) (lf 1135009369000984634) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 104463671476246) (lf 3277077) (lf 3277077))) (node (node (lf 87421577519247) (lf 126452763508820) (lf 87421577519247) (lf 87421577519247)) (node (lf 7896134315035445444742) (lf 95661135872044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 1080987063388209236) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457357) (lf 14765391920) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1220741) (lf 136348368306183) (lf 1220741) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 123151745122332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 8412634127599762243630) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919587504) (lf 15235219512) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 113810124972175) (lf 125353251864620) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638441930803) (lf 136347495645212) (lf 34638441930803) (lf 34638441930803)) (node (lf 53332287348821) (lf 1035945568885194806) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641238745) (lf 6936723447322287325198) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416393367) (lf 1035930177802911802) (lf 12416393367) (lf 12416393367)) (node (lf 12819226783) (lf 9150422816960100646942) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 1035940071327039564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522845) (lf 990895282449776666) (lf 3522845) (lf 3522845))) (node (node (lf 12013854883) (lf 1035945571099918422) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 963872580610506796) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 9298167937122211463254) (lf 811051) (lf 811051)) (node (lf 3359067) (lf 108864268189756) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 123154362794012) (lf 598033) (lf 598033)) (node (lf 105015105904783) (lf 5637586972) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353743) (lf 8855401021365870575662) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023669) (lf 1802339) (lf 2023669) (lf 2023669))) (node (node (lf 1187983) (lf 95663551791109) (lf 1187983) (lf 1187983)) (node (lf 1405189058262794264) (lf 1135043453861691420) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117015867454570696) (lf 1117018059967332406) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711436585663037500) (lf 114358739402766) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 102815008776331) (lf 1026932871938015237) (lf 102815008776331) (lf 102815008776331)) (node (lf 13624713411) (lf 9298086841542593069086) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 9298276018015710412876) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522863) (lf 7231970443788607258660) (lf 3522863) (lf 3522863))) (node (node (lf 783718705347707014) (lf 138547525812314) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980291) (lf 1117005965339246636) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 1117024657037197402) (lf 1663147) (lf 1663147)) (node (lf 3408231) (lf 990906280519008326) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646745) (lf 963857190602063902) (lf 1646745) (lf 1646745)) (node (lf 11215841098488869093392) (lf 1116994970222805020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 9298276001523035996206) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 84671790792716) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 9060384822) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455803985946) (lf 7527055295275178770462) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 138553499295948) (lf 9298086856935755857978) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 118757188632596) (lf 3178761) (lf 3178761))) (node (node (lf 17044242358287) (lf 1080977169192976462) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412634141899923931268) (lf 1080950779504443422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 8412724217184495861838) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473723) (lf 104464745218086) (lf 3473723) (lf 3473723))) (node (node (lf 11342766245) (lf 1135032458745249797) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 136347495645228) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 9298276037806919712880) (lf 16980484325) (lf 16980484325)) (lf 3506545))))) (node (node (node (node (node (lf 548871) (lf 3506547) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 1135033558995271782) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 1135030259721961516) (lf 121509793800333) (lf 121509793800333)) (node (lf 925807) (lf 1130494775464869902) (lf 925807) (lf 925807))) (node (node (lf 1812062219) (lf 1008893186875850782) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 1008918473160097820) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369429) (lf 1008908577555300406) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564565) (lf 990888684440387596) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 9060433974) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 8264925058224903012382) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510272591) (lf 1135009369000935482) (lf 6510272591) (lf 6510272591)) (node (lf 3195149) (lf 6936723451720333836310) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 117653516222471) (lf 4228112411) (lf 4228112411)) (node (lf 56630687948871) (lf 8855446048566051340318) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 9298276019115222040654) (lf 136904835916005) (lf 136904835916005)) (node (lf 3350935) (lf 101166881374256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1008893184392282140) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300559) (lf 1116988373153005614) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 1130512369261789222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017446539126980612) (lf 113258623778860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416491669) (lf 138546787287068) (lf 12416491669) (lf 12416491669)) (node (lf 119311441649815) (lf 1117005965339246646) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 1044956069225103372) (lf 16712130791) (lf 16712130791))) (node (node (lf 7895918115861830975622) (lf 102263507550266) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576148527) (lf 1116979577059983390) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305041) (lf 9298167921729048674362) (lf 15101305041) (lf 15101305041)) (node (lf 3227927) (lf 14765178902) (lf 3227927) (lf 3227927))) (node (node (lf 1302673) (lf 136348368306260) (lf 1302673) (lf 1302673)) (node (lf 4899528773) (lf 1026916379263352876) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 1135033558256894036) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293521) (lf 104465953177656) (lf 3293521) (lf 3293521)))) (node (node (node (lf 319495) (lf 95666571690012) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 138546786959388) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 9150512897748741242926) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 1130522266477199422) (lf 974965) (lf 974965))) (node (node (lf 6420178585566483398790) (lf 136348368306220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638307680295) (lf 1117015860944044060) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 125351037190198) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121531563521802424) (lf 990888684574605326) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1515673) (lf 1116994970222804999) (lf 1515673) (lf 1515673)) (node (lf 12819308721) (lf 918821191442595870) (lf 12819308721) (lf 12819308721)) (node (lf 130307497435301) (lf 8265105227498765598796) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162407) (lf 108861986488346) (lf 3162407) (lf 3162407))) (node (node (lf 10773096719422698307588) (lf 1135024762902249558) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012101) (lf 1080966172666970156) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 1026943867054456922) (lf 2056429) (lf 2056429)) (node (lf 3539291) (lf 14765490236) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253511) (lf 136348502523932) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 126450682740764) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353741) (lf 1035923578652672046) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056439) (lf 6124958620587021942796) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 1080959577006932014) (lf 14026940557) (lf 14026940557)) (node (lf 16711622825) (lf 927828389891768350) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 918836584202731578) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9335178535360133824700) (lf 84672327663636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 102264984453258) (lf 1117004866700378188) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 1080950779504394270) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 963883575995449422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408183) (lf 6936768496512700645414) (lf 3408183) (lf 3408183))) (node (node (lf 1384489) (lf 1080987063388209159) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 136347495596076) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 9298185957018279116896) (lf 7584194637) (lf 7584194637)) (node (lf 3359083) (lf 15571058792) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 1135043453861691397) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 1135039055815114796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 15234924564) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 1116979577059786757) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 113255738097692) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 1135009369000722486) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549861) (lf 7231970430594467725324) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980732527781374738436) (lf 125353386082358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224218816401005428890) (lf 9150368773764572102686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 745559) (lf 9150548933142830039098) (lf 745559) (lf 745559)) (node (lf 3211535) (lf 96767089967126) (lf 3211535) (lf 3211535))) (node (node (lf 4228112399) (lf 123151745449991) (lf 4228112399) (lf 4228112399)) (node (lf 118210990497987) (lf 9150611968144450551838) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404841) (lf 123151745499220) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 990896383437815856) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1116979577059786780) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656582) (lf 8264979110216524578862) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510795824) (lf 124809335144496) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112159850864772) (lf 117656804573228) (lf 112159850864772) (lf 112159850864772)) (node (lf 16443023509) (lf 1080981565829988380) (lf 16443023509) (lf 16443023509)) (node (lf 1108004270019068102) (lf 125351037141046) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528305946681) (lf 990873291411587086) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3825410071) (lf 102263641817146) (lf 3825410071) (lf 3825410071)) (node (lf 4228341791) (lf 837756397747126302) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 9298239979323086733370) (lf 843875) (lf 843875)) (node (lf 3162395) (lf 91269800181786) (lf 3162395) (lf 3162395))) (node (node (lf 1843345) (lf 117653784674309) (lf 1843345) (lf 1843345)) (node (lf 5436416069) (lf 102258474139692) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 1008923970718351446) (lf 893027) (lf 893027)) (node (lf 3490133) (lf 7231979464182001549372) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 102263641554972) (lf 1368199) (lf 1368199)) (node (lf 97318524510375) (lf 95663551791132) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461298454544) (lf 1026916379263664174) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 1022435875957178438) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 95666437537838) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 1117018059967332380) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 138546787336246) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 103363622961166) (lf 2072827) (lf 2072827))) (node (node (lf 32437673631771) (lf 927853682350473292) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 927828390294700062) (lf 1548473) (lf 1548473)) (node (lf 9003074083391570215076) (lf 1080976068271882316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 118757591285786) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 131948912263173) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 963882476215304236) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 1035953265466703962) (lf 2056431) (lf 2056431)) (node (lf 3375461) (lf 990906279982137406) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253509) (lf 86865042718725) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 918836583665713180) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966728) (lf 8486511175887282241582) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056403) (lf 7231790286609372577804) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1135002772535476270) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 1008893184392396830) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558295504352788506) (lf 8855355991966666555450) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 963883579015348302) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042086981) (lf 8412679154799943008286) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 8855401038958056620110) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211577) (lf 990893084231794726) (lf 3211577) (lf 3211577))) (node (node (lf 7046766631) (lf 1035953267547095140) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 1026938369496236076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 9150666047623862812768) (lf 7315693613) (lf 7315693613)) (lf 3539307)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 783713199668314140) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 927837185984872494) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1130512368188047382) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 95666437472300) (lf 11476885643) (lf 11476885643)) (node (lf 1466531) (lf 1117005965339246620) (lf 1466531) (lf 1466531)) (node (lf 5973401671) (lf 1008918473160097846) (lf 5973401671) (lf 5973401671)) (node (lf 8121147495) (lf 990896381021896716) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 136347495350279) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723570860077) (lf 927828389891850270) (lf 68723570860077) (lf 68723570860077)) (node (lf 712783) (lf 1035930175722438714) (lf 712783) (lf 712783)) (node (lf 3178773) (lf 7010609507207108591638) (lf 3178773) (lf 3178773))) (node (node (lf 10671546511) (lf 125351037140999) (lf 10671546511) (lf 10671546511)) (node (lf 127007486173379) (lf 9150666011339979096094) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789388457) (lf 136347495645268) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260743) (lf 990906279042613296) (lf 3260743) (lf 3260743)))) (node (node (node (lf 303109) (lf 8925708295) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 5637505052) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416623758) (lf 9297996778346138517550) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507057660081) (lf 1130507972423172152) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81605370723245044590043142) (lf 123154228576300) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1098979476094877844) (lf 125351037190172) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1108004270018969750) (lf 117653784674358) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543863466033208) (lf 990876589946519566) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5973155865) (lf 1026922976333217797) (lf 5973155865) (lf 5973155865)) (node (lf 11732412989545260630046) (lf 8412553054010376405022) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859747) (lf 963882476215369804) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 990893083426488346) (lf 3375389) (lf 3375389))) (node (node (lf 2885984291) (lf 1008923973201428566) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 125351036895276) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 1135024762163773526) (lf 909387) (lf 909387)) (node (lf 3227993) (lf 8560172059089269456956) (lf 3227993) (lf 3227993)))) (node (node (node (lf 139269) (lf 117656804573212) (lf 139269) (lf 139269)) (node (lf 131403519221927) (lf 102258474139676) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595533) (lf 963865983809404974) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 16846028880) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 927837189810274350) (lf 5435957261) (lf 5435957261)) (node (lf 1405189058262908952) (lf 1135033558256893980) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 136903762043033) (lf 1117015860944044086) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436585663037500) (lf 990900779202691086) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 85231410240267290920763402) (lf 112159112249420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 8412643126002923978782) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 9150593979034708475980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 96768029491236) (lf 3408175) (lf 3408175))) (node (node (lf 88859811120685952419553286) (lf 136347495645191) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996939) (lf 1117004865827602476) (lf 5167996939) (lf 5167996939)) (node (lf 1859755) (lf 1080990361923141722) (lf 1859755) (lf 1859755)) (node (lf 3506533) (lf 127556100358206) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384593) (lf 927828393717252126) (lf 1384593) (lf 1384593)) (node (lf 62125695688745) (lf 1008908577555300380) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906933904) (lf 8855464071760653877294) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1728691) (lf 6125012663782550487052) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 113258623778870) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1134993975837818910) (lf 34638576050203) (lf 34638576050203)) (node (lf 16913268957) (lf 8412643141396086767674) (lf 16913268957) (lf 16913268957)) (node (lf 3514795) (lf 107762072190996) (lf 3514795) (lf 3514795))) (node (node (lf 10478020865789331144716) (lf 1008919575154917454) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840311491) (lf 1008893184392773662) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 1080977167783510094) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 103365233573926) (lf 3359035) (lf 3359035))) (node (node (lf 3825606697) (lf 1117018059967332357) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 123151745499180) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177957) (lf 9298276031209849946212) (lf 16175177957) (lf 16175177957)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 927828389891653660) (lf 11745452171) (lf 11745452171)) (node (lf 5436465167) (lf 1008901980485500974) (lf 5436465167) (lf 5436465167)) (node (lf 16040911055) (lf 1130507970409906202) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932939) (lf 102258474057733) (lf 42333143932939) (lf 42333143932939)) (node (lf 12685090995) (lf 125351037141020) (lf 12685090995) (lf 12685090995)) (node (lf 103367511405016791359471638) (lf 963883575726948406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974935) (lf 990906276626694156) (lf 974935) (lf 974935))) (node (node (lf 84023517546408279781031942) (lf 918836587491065914) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091067) (lf 1008893184392478750) (lf 16980091067) (lf 16980091067)) (node (lf 6510288977) (lf 8412724206189379584058) (lf 6510288977) (lf 6510288977)) (node (lf 3293461) (lf 990900779739562006) (lf 3293461) (lf 3293461))) (node (node (lf 105014032031887) (lf 126452897726548) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486430125394151096454) (lf 837765192095219756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 1117015860944044116) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490125) (lf 127555160834096) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1351813) (lf 138547525812229) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 125351036813340) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 9298077843139431333934) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 16845832248) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 113811198713999) (lf 126450682658821) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339772796967) (lf 138546787336220) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1080981565829988406) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641107641) (lf 990883187016384526) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877015) (lf 1080966174076698682) (lf 14563877015) (lf 14563877015)) (node (lf 105015911243935) (lf 9297996769550045495326) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598382910851810972958756) (lf 1080976068271833164) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178789) (lf 103364428267546) (lf 3178789) (lf 3178789))) (node (node (lf 8338730055520019054755) (lf 1080981567239487574) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 102260621656108) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 9298194958719975735382) (lf 614443) (lf 614443)) (node (lf 3391835) (lf 114361826410556) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598057) (lf 125351036682245) (lf 598057) (lf 598057)) (node (lf 105015105872015) (lf 117653515976732) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573265) (lf 9150548926545760272430) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056437) (lf 1859804) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 95666437832750) (lf 11879456911) (lf 11879456911)) (node (lf 1515689) (lf 783713199668428830) (lf 1515689) (lf 1515689)) (node (lf 1008925627905540248) (lf 1117019159478976566) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703836) (lf 118756785979406) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 837756402512576650) (lf 1026932874152804428) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161584323) (lf 963857187447930910) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 963883575726997582) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178801) (lf 103365099356196) (lf 3178801) (lf 3178801))) (node (node (lf 8486285992611741450374) (lf 1026943869269082208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 6040485932) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 1135039055815114842) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424615) (lf 114362497499206) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646761) (lf 963857190736281630) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 1135009369000722460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933395) (lf 918836583665713206) (lf 5704933395) (lf 5704933395)) (node (lf 8121131109) (lf 90169349013516) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 117656670355510) (lf 10403111059) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 7600842271570151194654) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510305367) (lf 102260621869114) (lf 6510305367) (lf 6510305367)) (node (lf 3227913) (lf 14765162516) (lf 3227913) (lf 3227913))) (node (node (lf 34636696870935) (lf 1117005965339246599) (lf 34636696870935) (lf 34636696870935)) (node (lf 1026930679425286276) (lf 1116979577060278302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 8855446074954330406990) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506491) (lf 7969930279830390702118) (lf 3506491) (lf 3506491))) (node (node (lf 11879653543) (lf 1135032459349426276) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 138546787336236) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 138003474382860) (lf 15906676941) (lf 15906676941)) (lf 3359091))))) (node (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 1117024657909678192) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 1035953265466703916) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 1130512367651176462) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 1026907583170199557) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 1035940071326973980) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 1026922976333217846) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980582645) (lf 96766418878476) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 123154228576310) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 8412499010814847860766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794711) (lf 963872580879171642) (lf 794711) (lf 794711)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301))) (node (node (lf 34636696838159) (lf 6040485893) (lf 34636696838159) (lf 34636696838159)) (node (lf 98530627489893313900199942) (lf 9150593953745941037086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 117653784674388) (lf 128108608659657) (lf 128108608659657)) (node (lf 3547567) (lf 7231970450385677025328) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 1026907583170199580) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 1135002771930923054) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 15235072038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174300680324) (lf 5637505029) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443187365) (lf 117653784674332) (lf 16443187365) (lf 16443187365)) (node (lf 135804250415255) (lf 117653516222518) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 14765096972) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 963872583764852794) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576148511) (lf 1134993975837900830) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272273) (lf 8486529196882861523002) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 127553416003606) (lf 3277079) (lf 3277079))) (node (node (lf 15100797073) (lf 136347495596039) (lf 15100797073) (lf 15100797073)) (node (lf 5436416071) (lf 1080959575597105196) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579047833768) (lf 1117024657037197396) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342673) (lf 990906279579484216) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 8925921308) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 927837185984806940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 9298086850338686091310) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 16845881406) (lf 958563) (lf 958563))) (node (node (lf 7600770206283894702214) (lf 138546786959365) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307581975) (lf 1135030259721961500) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 126450683035702) (lf 66526963769417) (lf 66526963769417)) (node (lf 9187586568371679461560) (lf 96766553096206) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1777817) (lf 1135009369000722437) (lf 1777817) (lf 1777817)) (node (lf 1564857) (lf 8265060166213724373022) (lf 1564857) (lf 1564857)) (node (lf 9003074085041039229124) (lf 9298122895628379537484) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 990906277566218266) (lf 3227943) (lf 3227943))) (node (node (lf 15369281699) (lf 123154228576346) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 1116994970222805036) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1080987063388209242) (lf 1941707) (lf 1941707)) (node (lf 3318163) (lf 127555966140476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 86870344433694) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 131948911968284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579089) (lf 1080959575597465646) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 7010402336126691033100) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 1116988373152940037) (lf 1450129) (lf 1450129)) (node (lf 16711622809) (lf 86867056099358) (lf 16711622809) (lf 16711622809)) (node (lf 6107586587) (lf 918836584605384762) (lf 6107586587) (lf 6107586587)) (node (lf 909375) (lf 7010510426915794632724) (lf 909375) (lf 909375))) (node (node (lf 15944730714125) (lf 1135019265209892940) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 1134993975838146590) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 8265105228598277226574) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424567) (lf 990888686185218086) (lf 3424567) (lf 3424567))) (node (node (lf 2751782949) (lf 1117015860944044039) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 138546787287084) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 8855473106447699329120) (lf 7584194605) (lf 7584194605)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 1135043454465704056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132620) (lf 1135043453861691436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 1130494776001740822) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 1116979577932939294) (lf 10403045515) (lf 10403045515)) (node (lf 3959840803) (lf 1008919572671741980) (lf 3959840803) (lf 3959840803)) (node (lf 12544308434414017740820) (lf 112155823800374) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072821) (lf 990895281510252556) (lf 2072821) (lf 2072821))) (node (node (lf 10182981044251920580612) (lf 126452763508790) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 9297942726354516951070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107619359) (lf 9298122885732774887482) (lf 6107619359) (lf 6107619359)) (node (lf 3244303) (lf 6936804516513626652694) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 123154362794068) (lf 10671579287) (lf 10671579287)) (node (lf 118211393167559) (lf 9298185920734395400222) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915945) (lf 125351037190228) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 104465416306736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 1134993975837704220) (lf 33538393350157) (lf 33538393350157)) (node (lf 936862535504150670) (lf 8412553062806469427246) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192074449) (lf 138003474677808) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 6040158213) (lf 1171471) (lf 1171471)) (node (lf 846777896962130068) (lf 1117010363385823260) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 972895731106496662) (lf 131948912214070) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66527500640313) (lf 81373390077966) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893719) (lf 1008908577555300357) (lf 5972893719) (lf 5972893719)) (node (lf 4228309039) (lf 7896044219945569435678) (lf 4228309039) (lf 4228309039)) (node (lf 1876195) (lf 9298276008120105762874) (lf 1876195) (lf 1876195)) (node (lf 3195163) (lf 7969786158045244817434) (lf 3195163) (lf 3195163))) (node (node (lf 123155906756752) (lf 117656670388310) (lf 123155906756752) (lf 123155906756752)) (node (lf 5973286981) (lf 5637586988) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 1026938369496268886) (lf 893003) (lf 893003)) (node (lf 3424599) (lf 7674701321951836094524) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 113258757996572) (lf 1630343) (lf 1630343)) (node (lf 97318524510351) (lf 1008901980485435420) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461164236816) (lf 1080959575597416494) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 15235334214) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 95666571755566) (lf 3288473615) (lf 3288473615)) (node (lf 66524279136297) (lf 1135032458745249820) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930391) (lf 1026943867054456886) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056379) (lf 990896381156114446) (lf 2056379) (lf 2056379))) (node (node (lf 50029859676187) (lf 112155823800325) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 7896134291938117009438) (lf 1548465) (lf 1548465)) (node (lf 1892455) (lf 1117004865827717196) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 14765211674) (lf 3440941) (lf 3440941))) (node (node (lf 56628540203047) (lf 131950321729626) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 112156226453548) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1080989262411497562) (lf 1958091) (lf 1958091)) (node (lf 3391845) (lf 990910678028714046) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384581) (lf 86870344515614) (lf 1384581) (lf 1384581)) (node (lf 26941189365801) (lf 102260219002908) (lf 26941189365801) (lf 26941189365801)) (node (lf 8265082710607389065360) (lf 8855446057362144362542) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056371) (lf 6124994649384040972300) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1135002772669693998) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487963) (lf 1026907583170314270) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103322218701) (lf 9298077849736501100602) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 103364025614356) (lf 3416479) (lf 3416479))) (node (node (lf 1279038238836817932) (lf 113255738097669) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 8855401012569777553438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 9298122896727891165262) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 101166210285606) (lf 3227961) (lf 3227961))) (node (node (lf 3288670245) (lf 1035953267681312868) (lf 3288670245) (lf 3288670245)) (node (lf 12249124496039062568972) (lf 1080981565829988396) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 9298240000213807661152) (lf 8389501005) (lf 8389501005)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 86865042718748) (lf 3959808043) (lf 3959808043)) (node (lf 5436465227) (lf 95663149203502) (lf 5436465227) (lf 5436465227)) (node (lf 16175194343) (lf 1022435872735952918) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 95666571690028) (lf 13624369291) (lf 13624369291)) (node (lf 1466515) (lf 1135020364117164060) (lf 1466515) (lf 1466515)) (node (lf 5973401623) (lf 1117004865827602486) (lf 5973401623) (lf 5973401623)) (node (lf 8121147479) (lf 104463000387596) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 138546787041285) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860061) (lf 86867056181278) (lf 68723570860061) (lf 68723570860061)) (node (lf 712735) (lf 1080966172667232314) (lf 712735) (lf 712735)) (node (lf 3195157) (lf 990895282181341206) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 125353386082388) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 9298239963929923944478) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 138546787336276) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342663) (lf 114361021104176) (lf 3342663) (lf 3342663)))) (node (node (node (lf 565253) (lf 8925921287) (lf 565253) (lf 565253)) (node (lf 90673421184014633310388236) (lf 117653515894812) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071970524325265550) (lf 918829987132964910) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132506789224625) (lf 1130512370469748792) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96216999387275) (lf 123154362794028) (lf 96216999387275) (lf 96216999387275)) (node (lf 1098981675118133396) (lf 126450683035676) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1108003719927611542) (lf 1008923970718318646) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775456473) (lf 84671925010446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268893333) (lf 1026922978548154426) (lf 10268893333) (lf 10268893333)) (node (lf 12819325103) (lf 8486340030305348829214) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 112156226519116) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440925) (lf 101165404979226) (lf 3440925) (lf 3440925))) (node (node (lf 11208532131) (lf 1008923970718318599) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 138546787041324) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 8855446079352376918102) (lf 909355) (lf 909355)) (node (lf 3277145) (lf 107764756545596) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204817) (lf 6040027141) (lf 204817) (lf 204817)) (node (lf 131403519221903) (lf 112155286749212) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858316945) (lf 8265105211006091182126) (lf 114912858316945) (lf 114912858316945)) (node (lf 679987) (lf 15235481688) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 95666437783598) (lf 5436219409) (lf 5436219409)) (node (lf 11511308765289750265880) (lf 1117024657037197340) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930377) (lf 1135030259721961526) (lf 136904298930377) (lf 136904298930377)) (node (lf 208915598835772) (lf 108861181181966) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 85232590831888008332066826) (lf 1008918475643289676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 8855364983772758523934) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 9298167931624653324364) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 990893084097576996) (lf 3440943) (lf 3440943))) (node (node (lf 127005338443943) (lf 138546787336197) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 963883575726948396) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 1117019159478976602) (lf 2056395) (lf 2056395)) (node (lf 3539301) (lf 990900782826569796) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1646737) (lf 86870344761374) (lf 1646737) (lf 1646737)) (node (lf 62125695688721) (lf 1026922976333217820) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609772716176) (lf 9150611976940543574062) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9224480056518695862450) (lf 6493947545257412608012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 113258757996598) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 783713200205316126) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 138553499295948) (lf 8855364999165921312826) (lf 138553499295948) (lf 138553499295948)) (node (lf 3547567) (lf 990906277163565076) (lf 3547567) (lf 3547567))) (node (node (lf 1279055281468375052) (lf 1008919575289135182) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 125907840344261) (lf 1026907583170691102) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 1117005965339344974) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 7969849215037097885734) (lf 3391803) (lf 3391803))) (node (node (lf 7046832169) (lf 1117018060839911524) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 125351037190188) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 9150666050922397696102) (lf 16980517101) (lf 16980517101)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 86867055984668) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 1026916379263418414) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 16845586458) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 102263507337260) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416606357) (lf 126450682986524) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748167) (lf 113255738097718) (lf 119311441748167) (lf 119311441748167)) (node (lf 974903) (lf 114358605185036) (lf 974903) (lf 974903))) (node (node (lf 118208171548823) (lf 918836587625283642) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 1026907583170396190) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769360) (lf 8486511182484352008250) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326229) (lf 990906277297782806) (lf 3326229) (lf 3326229))) (node (node (lf 855771350710796430) (lf 131948912214021) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 95663149137964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 1135030259721961556) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178833) (lf 7010609525898806263864) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1613957) (lf 86863432089607) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 126450682658844) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 7896134300734210031662) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919390896) (lf 138003474776124) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 113810124955787) (lf 126452763508780) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930791) (lf 1026943867054456860) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 1117010363385823286) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 91268994875406) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1253525) (lf 1080966174210916410) (lf 1253525) (lf 1253525)) (node (lf 105015844126878) (lf 7600977379558972555294) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076771388835266596) (lf 1117004865827668044) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 990896381961420826) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 1117010363385823239) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1008908577555300396) (lf 15638012103) (lf 15638012103)) (node (lf 13355938164704931299370) (lf 9150666042126304673878) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3440987) (lf 990910677894496316) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605869320014184452) (lf 126450682527749) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403384938639) (lf 6040240156) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595473) (lf 9298122879135705120814) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007267) (lf 2056412) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 95666572050478) (lf 14026940559) (lf 14026940559)) (node (lf 1515673) (lf 86865042833438) (lf 1515673) (lf 1515673)) (node (lf 1117015867454570648) (lf 1117024657037197366) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1139548161054703804) (lf 14765113358) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86871821664394) (lf 1035940073407561804) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624729795) (lf 86867459080222) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 113255738146894) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 104464611000356) (lf 3211569) (lf 3211569))) (node (node (lf 1035920284480454790) (lf 1026943869403299936) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893198019) (lf 123151745450028) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 1135043453861691482) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 14765572166) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7379454317793767374980) (lf 86867458637829) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702697) (lf 927853678659469340) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 102260219002934) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 7010510422517748121612) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013723795) (lf 117656804573238) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 783713202218582046) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510305359) (lf 1008908577555513402) (lf 6510305359) (lf 6510305359)) (node (lf 3260681) (lf 990876590483390486) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1117005966346223694) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 1134993975838195742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642281) (lf 9150593980134220103758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 990906278371524646) (lf 3522875) (lf 3522875))) (node (node (lf 12416524455) (lf 1135032459483644004) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1026943867054456876) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 15234859020) (lf 16980484301) (lf 16980484301)) (lf 3391859))))) (node (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 1117024658043895920) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 1080989262411497516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 15234875406) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 1035914782559158277) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026295952) (lf 1117004865827602460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308436063486623812) (lf 1080966172666970166) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712114405) (lf 990893082486964236) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 123154362794038) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 8486285987109820284958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794703) (lf 8265105217603160948794) (lf 794703) (lf 794703)) (node (lf 3260685) (lf 990883187553255446) (lf 3260685) (lf 3260685))) (node (node (lf 2080563215) (lf 8926216276) (lf 2080563215) (lf 2080563215)) (node (lf 98531217821732469624815622) (lf 9298167906335885885470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 1008923970718318676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195205) (lf 990895283926171696) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 1035914782559158300) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858267791) (lf 837765193840148526) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 16845684774) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 8926167084) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443187349) (lf 1008923970718318620) (lf 16443187349) (lf 16443187349)) (node (lf 118211661586583) (lf 6040485942) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 127552744914956) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191877664902) (lf 102260621656069) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228341815) (lf 7527109338470707314718) (lf 4228341815) (lf 4228341815)) (node (lf 123709823844560) (lf 9150611983537613340730) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293463) (lf 90170288537626) (lf 3293463) (lf 3293463))) (node (node (lf 1843359) (lf 138547391594580) (lf 1843359) (lf 1843359)) (node (lf 5973286983) (lf 1116988373152940076) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052578913616040) (lf 1135039055815114836) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375445) (lf 118759604551736) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 9060139036) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 95663149137948) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 95663552102446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 15235317828) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581174406) (lf 138547391594540) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104730989123407855654) (lf 1035953265466703900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 131948912263222) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531562716496056) (lf 101164599672846) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139161) (lf 1135009369605242938) (lf 14564139161) (lf 14564139161)) (node (lf 1564849) (lf 9150503881753393463326) (lf 1564849) (lf 1564849)) (node (lf 9003074085041039229092) (lf 1008918473160212556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 114359544709146) (lf 3260711) (lf 3260711))) (node (node (lf 15369314469) (lf 125351037190149) (lf 15369314469) (lf 15369314469)) (node (lf 15638077641) (lf 1135009369000722476) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1117015860944044122) (lf 1941675) (lf 1941675)) (node (lf 3490145) (lf 990899682912272446) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646727) (lf 783713199668314117) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 136347495350300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353737) (lf 1116988373153300526) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 990869992742436876) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 1116988374025961518) (lf 1712273) (lf 1712273)) (node (lf 1531963) (lf 963857187447603230) (lf 1531963) (lf 1531963)) (node (lf 6107521051) (lf 8265060181606887161914) (lf 6107521051) (lf 6107521051)) (node (lf 210014640652350) (lf 91269397528596) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537051025429) (lf 1135019265344110668) (lf 33537051025429) (lf 33537051025429)) (node (lf 55530505183301) (lf 963857187716382750) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 8412679181188222074958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522871) (lf 96768163708966) (lf 3522871) (lf 3522871))) (node (node (lf 3288670247) (lf 1135030260326170720) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386436) (lf 117653784674348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 9150621011627589025888) (lf 8389501029) (lf 8389501029)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1135043454599921784) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 837765192095285294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909391) (lf 1130500273559961622) (lf 909391) (lf 909391))) (node (node (lf 11476787339) (lf 1134993975837704197) (lf 11476787339) (lf 11476787339)) (node (lf 3959840787) (lf 1035941170838618140) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 963882476215304246) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 8560136003903971360780) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 131950321729590) (lf 83572884127876) (lf 83572884127876)) (node (lf 1548349) (lf 837756396002263070) (lf 1548349) (lf 1548349)) (node (lf 745551) (lf 1008908577555562554) (lf 745551) (lf 745551)) (node (lf 3260687) (lf 990893083158052886) (lf 3260687) (lf 3260687))) (node (node (lf 10671579279) (lf 125351037140997) (lf 10671579279) (lf 10671579279)) (node (lf 127008023060679) (lf 9150620975343705309214) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 126450683035732) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211591) (lf 107763951239216) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106501) (lf 3506559) (lf 106501) (lf 106501)) (node (lf 59927477755949) (lf 3624239132) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781587041621250719886) (lf 8855274920576303972398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191877809) (lf 15235153968) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81604190059559036492267526) (lf 8926216236) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098981675520901284) (lf 1135024762163740700) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1108004270019068054) (lf 136347495596086) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164312) (lf 82472901722126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410069) (lf 1008908580038639674) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 837756398149779486) (lf 4228309023) (lf 4228309023)) (node (lf 1892579) (lf 927853679062138956) (lf 1892579) (lf 1892579)) (node (lf 3244315) (lf 990888685379911706) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 117653784674311) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 6040240172) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1080981565830021206) (lf 892971) (lf 892971)) (node (lf 3178841) (lf 990896384243122236) (lf 3178841) (lf 3178841)))) (node (node (node (lf 204807) (lf 5637373957) (lf 204807) (lf 204807)) (node (lf 105015240155303) (lf 1026916379263352860) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858317001) (lf 1116988373153251374) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 16845946950) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 837765197128482862) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136281) (lf 1080990361923141660) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509721) (lf 1035951066443415606) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 104463134605326) (lf 2072701) (lf 2072701))) (node (node (lf 50031738724379) (lf 112159112200268) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 927828390697353246) (lf 1515697) (lf 1515697)) (node (lf 57731273252903) (lf 1135019264605634636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 127553684439066) (lf 3457325) (lf 3457325))) (node (node (lf 88858040197222780681601030) (lf 136347495645189) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167996995) (lf 1008918473160097836) (lf 5167996995) (lf 5167996995)) (node (lf 1958059) (lf 1117018059967332442) (lf 1958059) (lf 1958059)) (node (lf 3424613) (lf 118760007204926) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646725) (lf 86870478733342) (lf 1646725) (lf 1646725)) (node (lf 26941189365777) (lf 963872580610506780) (lf 26941189365777) (lf 26941189365777)) (node (lf 8855378520966094717072) (lf 9150593962542034059310) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859795) (lf 990874390789013516) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 102263507337270) (lf 1812111379) (lf 1812111379)) (node (lf 33539064422427) (lf 1080950779504066590) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553499295948) (lf 927843783860142138) (lf 138553499295948) (lf 138553499295948)) (node (lf 3449251) (lf 990896381558767636) (lf 3449251) (lf 3449251))) (node (node (lf 1279055281468424212) (lf 113258623877198) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 97926681115941660810297348) (lf 9150548917749667250206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 1008919572671840334) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 7010609516003201613862) (lf 3277113) (lf 3277113))) (node (node (lf 3825541157) (lf 1080989262411497477) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531337228) (lf 1117010363385823276) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389500973) (lf 9298276029010826690656) (lf 8389500973) (lf 8389500973)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 837756396002066460) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 963865983540707374) (lf 5436465223) (lf 5436465223)) (node (lf 16175194319) (lf 138003474464790) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 3624239109) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 6040485916) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1135019264605519926) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 8560172032700990390284) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 138547391594550) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570745373) (lf 963857187447685150) (lf 68723570745373) (lf 68723570745373)) (node (lf 647199) (lf 1116994970223067194) (lf 647199) (lf 647199)) (node (lf 3227925) (lf 103364159832086) (lf 3227925) (lf 3227925))) (node (node (lf 12819095695) (lf 126450682986501) (lf 12819095695) (lf 12819095695)) (node (lf 127008023109831) (lf 9298275992726942973982) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 1026943867054456916) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440973) (lf 118759067680816) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1155205) (lf 9060433925) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 6040158236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 7896125293534955274286) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 138003474743352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96217938927759) (lf 125351036813317) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520786580) (lf 131948912263196) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1777753) (lf 1026938369496236086) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 90169483231246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1253527) (lf 1026922978682372154) (lf 1253527) (lf 1253527)) (node (lf 12819325087) (lf 8855274911780210950174) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 1026932871938080844) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 7969840201240773361690) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 1026938371845161046) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 927843783054671916) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 9150593984532266614870) (lf 811083) (lf 811083)) (node (lf 3342681) (lf 990900782289698876) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335889) (lf 9060433948) (lf 335889) (lf 335889)) (node (lf 105015105904807) (lf 113254932594716) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085573321) (lf 8412679163596036030510) (lf 123709085573321) (lf 123709085573321)) (node (lf 13651122103079349665842) (lf 16846094424) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9731956877) (lf 963865986829303854) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 1135039055815114780) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930329) (lf 1035953265466703926) (lf 136904298930329) (lf 136904298930329)) (node (lf 208915598770236) (lf 990906276760911886) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 102815008776339) (lf 1008918475777507404) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 9150512888952648220702) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 9150666036628746534988) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 101166076067876) (lf 3457327) (lf 3457327))) (node (node (lf 127005338427555) (lf 138547391594586) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 1026933971449659436) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 1135033558256894042) (lf 2056363) (lf 2056363)) (node (lf 3359079) (lf 14765555780) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384601) (lf 963857187447488517) (lf 1384601) (lf 1384601)) (node (lf 62125695672337) (lf 1080966172666970140) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 9298194936729743179822) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7969687071156861091852) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 8926167094) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 6862972508620426952734) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16913244364) (lf 9150512904345811009594) (lf 16913244364) (lf 16913244364)) (node (lf 3383707) (lf 990910675210141716) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 1026933973798649934) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 1035914782559649822) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227497) (lf 1135020364117262414) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440955) (lf 990896382766727206) (lf 3440955) (lf 3440955))) (node (node (lf 7046897705) (lf 1117018059967332359) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 131948912263212) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 9298276032309361573990) (lf 16175177933) (lf 16175177933)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 963857187447488540) (lf 12550758539) (lf 12550758539)) (node (lf 5302181903) (lf 1035923578652377134) (lf 5302181903) (lf 5302181903)) (node (lf 16040714415) (lf 15235055652) (lf 16040714415) (lf 16040714415))) (node (node (lf 80999653353768227677749252) (lf 112155286667269) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685041829) (lf 131948912214044) (lf 12685041829) (lf 12685041829)) (node (lf 119311441748119) (lf 1008919572671742006) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 990910674673270796) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532435) (lf 927843786745823290) (lf 118208171532435) (lf 118208171532435)) (node (lf 2072765) (lf 1035914782559354910) (lf 2072765) (lf 2072765)) (node (lf 123709890961617) (lf 8855446063959214129210) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162391) (lf 114359276273686) (lf 3162391) (lf 3162391))) (node (node (lf 1302681) (lf 131950321729620) (lf 1302681) (lf 1302681)) (node (lf 8486466157489704943750) (lf 95663551791148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 1117018059967332436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244369) (lf 990895284463042616) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 86870478536732) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 131948911886364) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 927837186790375470) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367650955440) (lf 16845865020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 113811198697611) (lf 131950321729580) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638441930775) (lf 1035951066443415580) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 1135024762163740726) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933528) (lf 6936768483318561112078) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416393365) (lf 1116994970222804997) (lf 12416393365) (lf 12416393365)) (node (lf 12819341489) (lf 918821191039942686) (lf 12819341489) (lf 12819341489)) (node (lf 130307766132933) (lf 1135019264605585484) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260709) (lf 104463939911706) (lf 3260709) (lf 3260709))) (node (node (lf 55528357404707) (lf 1135024762163740677) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027399365) (lf 1026922976333217836) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 9298239994716249522262) (lf 1958125) (lf 1958125)) (node (lf 3473755) (lf 118759872987196) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1106053) (lf 136347495137285) (lf 1106053) (lf 1106053)) (node (lf 7010555477762724118670) (lf 123151745204252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 1008901980485795886) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 15571116136) (lf 2007251) (lf 2007251))) (node (node (lf 1187981) (lf 1008901983103090734) (lf 1187981) (lf 1187981)) (node (lf 2039993) (lf 837756396002181150) (lf 2039993) (lf 2039993)) (node (lf 1117012018962432152) (lf 1135043453861691446) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139548161054572732) (lf 127552879132686) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 102265185853586) (lf 1080976068271767557) (lf 102265185853586) (lf 102265185853586)) (node (lf 14161600707) (lf 1008893184392724510) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1008919572671791182) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 114360215797796) (lf 3260721) (lf 3260721))) (node (node (lf 1035923583082487942) (lf 1035951068658057312) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893197963) (lf 125351037141036) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 8486529217773582450784) (lf 7584194661) (lf 7584194661)) (node (lf 3539303) (lf 14765654096) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1006739467) (lf 86870344810526) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 112155823800348) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 963872580610506806) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 990883186882166796) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 6040240133) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 7895990176750040891422) (lf 105016045559963) (lf 105016045559963)) (node (lf 794715) (lf 1026922976333430842) (lf 794715) (lf 794715)) (node (lf 3293449) (lf 84672461881366) (lf 3293449) (lf 3293449))) (node (node (lf 34636696870927) (lf 1135020364721520718) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026932878649892996) (lf 8412724190796216795166) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751488355205487591464) (lf 9298167932724164952142) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277119) (lf 14765309990) (lf 3277119) (lf 3277119))) (node (node (lf 15637749927) (lf 1135033558256893957) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1080987063388209196) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 16845471756) (lf 1957999) (lf 1957999)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p28253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x201c37d805c926f112c47ace4900b911a632d8663126e25dc2cd85cb08d218f447a89fc9c1b1b4c702c7cf101e2072700c13900f927f685289030d851ebe3d7871f90261c7a26bc4d700f9240e0a189fc91eb172c2ea8047009a10bc47a86bd1206381470047fd90361ff432b4e059ca6393c20c8e089c0319ac024804d0cc612c44b58e57092e393a481c0491c3123d62ea80470b960134217804911ea386448182c11c75240e0258e2691eb240c28788f488d325dc49b84690cc6196c70086c30c6a0b8c72b8e310cd6198c2eb85cb0092011c025804d1c32382471382631c9e12c411f849711ad380e3d88715902a1c52700ce0108d311a423290ae9c031af431a859b0bae172c85d84d708b21334859902b0092011c02582631c0638147078e011c2608fc20f88d29c0b011c7118e0d1c09388e7018e231c1b12647064e238096172c2eb804704c638a485f8e349c1b25ac28789b09c07012c02380491c0638347118499083e25aa85dd0af08a642ec2e580470bae012c13180491c7638c470c8e091c4e42fe160823f119942f60768114a17701f426990b9a17213fc285850f1ac942e685c8d6f0a2636aa85cc5050a0e358a85bc13b024142d68548dc8a167135c858c46900f942b6193832d186526de4db8c8a8ecb203c3b247ff901e1ffc32b47b3900e1eca384c8130e11428685690a11b6542b628585131aed42ae84b87788e07205438150a98a1636e2852c14513fb039403e49ed864e26de1948c2492ef196c331895a8707198c32d83830b1e256e16f86c0926f198c2e5865b0b3218dc1e286be87070b7c1c1451f81ce01f21c1c51f0706198c32d86c10b36166471f895b0b961b3449b8935215225dc03e495b8cda172c32d82b10072256c4fe807d213e25de073863c92b70c4c18a8a3a8a3f0e0c33686630cb60b94361814105610e0e32d866305be1b042c385990b361b0c85285cb215a147c31e8383099a42aa1c1c95b0baa172c858807d2056011c4f689b71c9e10bc1c18976a163394c2ea85cb01b63824218841b13ba35c228fce5d0a3e13ca856c65b0cc60b7c85686c2a15f13bc72e50ad89ae42ae2798e5c93bb142c2878d6693b7276c4ee807ca15324dc49a909e8ec73fcc3b1455980ba15643da4e499c921bea853c7b31c93201c3cf495b9ca6175401e8037081639246ff83e512b51cf638688070e79429633185cb0cb6163c31c83490d81428e06e807c82c3051c03e415f82c2007c0af50a18a1e35b284fc285050601f284ec61904c91eb640787aca137051c10380e900f9408e0a79022a1331e143be50978fee1f72827c327209d0c96145832505e9425641287730dce193c17a5093a022205a848c67f0bce423e1909074a11b02340ae46dd8bea1b72845c3171f5d4226229842ea10f0f0c03e472b90261caa842c55900b91db6403876c8ee31f143b850838aba168a40cc6190c791fa63f485bc8ddb1bb440c50818d9a086419a8308a0ff08642ed507d818210c23dcc8270f711f1e03a807903591bce37987c689bb17bc7f444d989b201e426e44b3815a10c2256c4b30cce12b283dc6110d3a0cb43735079839a3dda83bc3df07ba00aa83ac6d120e71bc4838c6990c121b9a2aac52b0aa941be297861b072e1a9c2b3506d83fe07e42a3506b8db21f8e2de8817104e1f8a3e0c6f30f811eee40d87baa0d30f6c1ec802aa0cf009c0ae50658ad6154a831d05510554186298853300551e663fb8798a0bf13b42fe86e08def1bdc41286e6a0bb19fc369505b8c52206440d87f0a0b3167c3f750578c061b9a3bac1b903c11d66060821906760992378d0471049107629587750ef21bb437887530fb21fa41248555083a16f237ac6f50eb11d563aa9055901e1f6a829c21104e20912822d045048941462de87bf0fee1fa2827c28b05e9413610a904b85160bf2824c7b9208f209c40b47578fee1d5a822c7570fee20b2821c1d90c3a077237ec04b03b2187481445598fda1bf215bc35707350ab6025855904a6076a07cc2ad0cc20ada07bc0f901ee19d2820c291060940fe3348673095540f601c813f00f940b62ae83bd205940ee0da81c90d1e0ac281cc1b5039140de30d903587ae176a816c04b205940ce02581fd00f940c60f982d0a05f01d40398061205b0774014839ca05701341de807c814b00dc05250278096409a814c1f9009606d40ee502783ba005403e478d90261e32812c6f7102e1b62811c2fb0caa13aa810c6cb0bf21a2c36e42e385c60b9403e501f878e01f280ec74d0db2205c37b87730ff60bd42dc86568e9b16ac2d7865705ea1ffc40787768ddf0dac341809d0a5214f43e786ef0e9a1e5c80dcff10b760fb280cc07109b5405e27f8dd2a02b187c21a50138d4a13442555011904e1dca807c28b0d3a0bf4238cff50dcd11ae235807508e140361e683eaa0170e440154ff18be23fc2804c6cd06360cdc36e85c70609401e2fe84f0a00b0a4415a47a78f7211e41b586f70f4e121a801c52d0a89400639188070e193ffe195814b1ffb0c4410982f89ff70b7c1584ff987821afa36fc6cb0dbd3fde1b9802a9feb20a47f9c81b0ee93fc604e82389fdf1b2c36e4fed878616927f5c70910261e727f4c61104221b9c2de882910361f927f3c28b05f53f961ab83b70d0e0dea2cfc827104916762ce807b0b3d) (q (ReplayFast.packedGroup 6 0x209c37f47a1904e1f5a3c4c7ed0f111d1e3f687468e7f1fb439f47078fda1c1a3afc7ed0ebd1c3e3f6870e8f271fb43d047918fda1e4a3a2c8070e891c8e40387228e2f201c38b4785900e1e423b3c7850ecd1d463c287508e731e1439c47ab8f921eaa3cdc7c90f351cde3e487368fd31fdc3f447e18fee1fd23e7c80f10191ea640787a88f17203c3e747838f061e2a3dbc7830f6d1e963c187a48f2b1e0c3ca47c58f8a1f823c0c7c50f011d863e28760801f20540074787902a1e1a396c8150e591ba640986e88e87204c3a14657900a195a3f5c8030cad1c0640086568dff1fec32b45bd8fd616f202ec70100b91be637f805c8dd71be402e400f8dd6003a832c6010a56419229cc5290a7114ee294853a8a7b14a429e435d809a0d724bfc53112fd42de02490b68fcf1a243f3494b8a5e252a49cc45312711f962fb87e487071b2c1c146dd8d961b723bac04b0ee90ab60fd82ac8dfb07e437e50438096410a86dc0e1014941b6296906c856f013415b47598c3e1d6282fc6cb20bd41063669040a07307e481c502d83fe40b286cc0870149076602581d883b7012c0ed41dd809607720f0c04b03c10e76026839c873f01341cf439b809a0e6a1ccc04d0731077e02581de839300ec0e4430d8d9a0c32054c037015106ee29981ba86c314c41b0410f8072043a2b3c52f0acd048e0248122824b012409241278092049a063c047018d030e02380c2818b011c06240a7806e029a055c0370155048602481208a8f14b42a345498a5a15222b2c52f0ac9158e29785628ac314bc2b04379807a0de21bbc03d06ed0df601e837c86f700f41bd437f807a0dfa182c6cd06090c1e366830686131b34184430b8d9a0c2a2a5c52d0a951b8e36586e28dc31b2c37046db8d961b6a210c047084111a62f984689fcb00f47f24e7b845a08a473d50d78bce19fc83a46e98dd2003a86ac0d5074a24da869c0c3011e024604885daa1a33e6c7cb86ad1f05433e1ce853106be19d2866c5d3043e087433a90c988fa11fc01544238c12154a210c0dd084643221aec42106ba0e6a865c65d0cca1afa864c0910189431e023804b04c54316343858f0d7d430e860850909fe2df2860cdc90a222e1a85fc04d095937c6294852b1be142be767823f1ef135fe6bf85070a0a35b26bfcd7f0a2636e22a2c6871ff21512364d0470d9141ce35284af0cbe1b0a82ec6110c1231da823c507140313fc6bb46c99afe143c6e446c78d8e196436449d787be02f404b497f87760f041b044d789aa135a49cc61707ae10c245ec019003605723f2c61708a618f222ec61708ba18f23b9c03b00721dcc187877d85be03e23b9c06f00da01a403587730502186431e86d90b0e24e43f2803d08d21a2416f87e7051219a436188bd12fe24d448489eb04260c9c827877d0f0a28024bfc5ef13ae084c4bf904f05f621140a7890092ff19fc4bf49d780de01b4034806b1272149449784ff125122f601e8469117a227445c88990cfe275a727c59f0f95275e1939073007a11a472788b892730a0430c8219066a409c13047738fca00f4234803900be005401d806d208e1a2416f87e701f20a2433481d9061e1b0471485690ee61f7449c8329064e232a3eec89911260c8c44e477393ae17bc49c821305ea1dcc3bc88270fee205c3ee90af20ba2382857d05d121227ac812c52b0c1a1a7c85749398bde24d446788ef127214a433f81cd0c1a1a7c2a990250fad275e45e889911262274295860d0d3e073410a89d6a177085484ac329212942ce10989e6a15f07342a950958c22384a835c65f093e1b0a412c827104a41c2823c68905221f9a729c67f1c9f179c3694e298a5e38a23a7c7f70e9d392601c803b0d12401271ac61708b210ca714c5870d46252a711c1cb04d60912710c61708b218f270cc5870c2a18e2709c6d31bff411c84a49e785ea25fe812877292ef127433a47e7807200ec3f347e58fca161c4bb8619050218f40358069007200ec036806f1bfe1a2416f82b3204e19a413386c30a4a279c0d680c10a0e25fa707c21506460bd26ffc345007200ec1a080f8940320c483849778fca161c50088eb0c1a15a401e846913f614a401c803b0d120b7c07c82b3122e0c3c18c82890d3e073446389470aa60844191897693af154c4bbd0ab05e925762e7863c92ab1d5c3bc49538c2e116431b47e58d121f924a5c6150ac51f963f2897f0c2e18dc22c89e709fe275a3f2c5070a26279c4e087538d4a133435f46d98c320a0431c44698a5a1a1c2c78544870711a44bb83830ea618d436c84530fc91f9e16f82b28fcb1f9c3edc8a30a1e22ba36cc5870fb61b644eb87e508b2143c4bf47e589fe279a36cc5e90ad214a4366867f0db21f923f3c03700761f9a3e8c7f70fa11f9e7188e21045637fa3edc95309fe255422c850f12951d4e2348037007a25dc2c38569070614a42ea85cb0d9a18f420587530bce19fc14087db0fcb248c453894f1332261c18982130c120f4483547db8cfe1b3436c895d123622844a988d10d320c4c23c8329203a0a2c47846d98cfe179c01c803b0a5219b432d836b0a6e1f3c407881d0db20c3c15a475384d614a44eb89471402259434c8609050217a41e888c711d6084c19485bd0fce1f94407881b0fb61d4c4fe82470702143c056842f12fd27f630485508df7) (ReplayFast.packedGroup 6 0x40de2979036a47720ac3e786ae8ebb034413c809f0e061d7291cc6e70b6a0bd291bc6b10f9e1fca91ac5810c2a18da919c6ad090d48c63f487009497292c28881a714251f4e3e887be8f371e6c3e94ff986fe0f0c7fc522f87860de2916c5830d891fe63cd87f8a4570c7c36f52298c06178c2218626a44f17f48ba52078c061a442b992070dcd489633482aea447178436b5213a42620b2910c291200a0abc09f810ea43f178436b86d1062e1a045ce47c98f921fc28dad1b5105548762b985392437485c35852198ae614da90bc7c91015485618a86d6a4271f84314521189fe292a907ce4f0a7148362f086d0a41713fc61451b38a0a46ca904c3271829433636690cca40f416431352058d021b4280bd0171bc91d9e81281cd0fbe1d9c164520388d611d406e8434a403039c29281aca3ff1ae435a8674a3fb03dc3a451fb824a03fe07f80fd0ce9035e04280d7014947e61c287118f2a1c428fbc025032644c28fac485082303b408644098822171420451f3880a0fdc2ed51f1852e0874185471b82120b443b8871a8e9304f408741d18a9e07441c487950e9140d61bd83770bf640d28f7c71f0e86044c0e781770476030a29fc02f01a61baa1fdc53f07f60de28f6c0250042058a8f5c14301b2421a8f4c68f0a9510ce3ca8728885b10b421951e780ee13828f2c0e908e9478e03884e0a3c3038c23951df8226002c0e751dd8b7e173420651db828a138261ecc3d09f6140c61f4c3d98a613f461e51d9821e138c34480f6a37717848dd43f587ea10042ed51d7a12e1c028eac54106f504060808674a3a703b408551d18d6a128426f51cf83f207628e6c5410b4d472e2518124a393123c26d51c781ea043a8e2c087014d470e03f80b101421c0c38551c18212464c08a51bf810a035c06251bd8c96194c8d5c6e71feb3fd417a500ba19246ac255811f201546ee82d86d0a32341dc8c851b984060722843c03d210d46de2a0837ea36b1f3c35851b389fe314a8d8c5a90dcd46be37f8808a35b381429b47c5810602c20e9c1e703a51e8e3e287a2a357432425750638d3241c483187f4a35308541234813876e204a8d3c7cf105546960d881c297d7179c2f78beaa3470c5c8d0c5ef0dad467e0a284db00ea06b28cec0df0155466e09b8126a3333ec41a28fa0a32f036406351958212464e38a8720a323186c2ed518f81ae02aa8c6c68d063a0a447f785c70615462e0f89084a31319e436a5187862e461634090eca2e717a48b951838e0e1c628c0c3d107d933d62f686d699d733d421c8ceaa2ff186c35383970ac145f61e485a6a2f71a0436a51798d1a3fba8bbc6930ffd45d6346831f1fdd301e2f385ef180d45ce1b5853ca19b0a448669040a2e30c0433a516fa19a0c2a8b6c4cd22b945ae22883d72243186c89051698bf6459e3479002a2231a1c8885165810a00aa8b1c5ef0da145863519158a2970cd48a5515f8cf21b428aec6a522b1456e18b8bf6a2b31a2416f86c2a2af04d4090515585220c2a8a9d063204945463538562a29f14ac34f87fe902b0a4418346138c2620528a6c21f0611452e10c911ea2931bfc40b51478df61c328a2c07b00ee138a8a1c1cd1ef13fee3448ffaa2830a2c17b513f8276049a89ecded062a347a89dc0df081544e60fe81dea26f01cc03b81aca26b0a44158513385fe057a898c137024144be03884e2a25b16b4368512b8c3e176a894c477090d23d61488674889323d4224512790521bb436851258bce19fc368512381120292888c6a3222144861cb842aa23f0c64820511d8cea0d6c1bb511b8f0a1e7a888c5830ac215942df861d20da44440ec51198ad212dc35751178de21b4a88ac61d0ac1444e3d58820a22306d42a3510f8da6424c17b50bd829642f2874c4ed21d102d610d80b504c944360ff81d896432c842888cc6a2170e0421551098d0243523c1c36d0f060172883c5f90d161b6a882c67b0a6d440e35791018f4220222a2c5950a8943fe2fd8375200543f610c8268811b023406150fb8dda202a09cc139024143e60d582e2a1ef19ec2b686b0a1eb0994133821703b91d863b086f8a1e71be43b0827aa1e315b4413c5e9104d43be82486d2a1db17bc36950eb822e1c7c37550e98bfa1b6a873c08d0189439629086c6a1c711441eb842a84ff09fc13e807ca1c314dc86fc48721bb1eac3e950d58bda1b4285ec2152179434e18d9020a17b0c54369909305f141ae2fe8feea0a7039c0d6504d8702154281dc6850d81408e3d487bca01f03ec09049fd8cfa12fc3574903895a12ac23f8120904f0dac29b481b8412169240ac2110fd110b62e6842c90270d5c1ce480f89761aba20ec6130839203602290d4900f011c869480587a2408a401c03b2075151629685448ddf17c43774801864e403a211c52b08451fee333906a8fef010485e47f58a5627f23f6c20712051f5e30390528f9b0c8c82645378a5214da084c031021115462958550838700cc0e1436d806a0db21b7c03506dd028e01780a2813f00bc04f40a1805e028208bc041022d045602081148237010408d411980820462089c04102250436018810c815f00fc05740b1807e02c2059c03f0165074602181d0839f010c0e741d38086074a085c03102150e1e0228386870b01141c24389808a0e222a9c52b0aa51f2640d87cc8dff))) (q (q (ReplayFast.packedGroup 6 0x4bce149802aa39f06d48e752f181ba11b2977c61707ae1d8e2fb85da8a3f04dc28f42c985160b243b182f491eb1b3447a52ed8bee0f5c49c824d849a036c40352c78d0a43a23fdc4ad0d4a1fec255527fa4fe03c496351e38e121c7c05880050225099e03a91e284bf099c2e7825e907317e441c52eba0821a342e386e2a5d30a4418c8ffaa5cf0c4c53952e5903e1f4429e52e381b2439a84ec28121394b8606f90d8a5bf085440052dd814a102296dc6670cbe1afa96cc1550e561c4a94cc3ab06aa105c94c51d38252474a3dad0850f6a132296bc377256a0d642154103a54e044a080c10302014b5603f80cb01414abe1aa92aea5a706c40e752d1806a0eac84252cf877601f235dc08325051ade35b86bb01ed4b3606c928ea28f451c3e252cb8a424b260a284e2a58f400408952c5828a49ea961c01f01494b062ae81dca57f059495852bd87860dea95dc3bd07394ae606f8403014d4ade06f80a4a56b0d5c1db8376a5670f0426d52b181020282957c3a507094ab6105807ca55704ac0fb92a982260b5c953c7710e4d4a9606583e50836470a951c07f019602c2950c58f0be618e294fc413088d4a761dd8398a53703ec092529989320e1294bc20520554a56800927ea5270f1429284e0a52303d4939528f8026006c03e528d8022006403e528b81ee043a944c3a5082e111a943c35906f11e0e02283550f050226044808b0bb547561e191d4a50b090c0575283883202c2940c179047e02ba93fc1790f89472e01891ca8337066c046527d9436143c510527b806e037c03e42558be6254a126c24d04aa176a93cc497022949de03b80790aba1692903c1e9240d47361e191cc8df31be43b882d0a31700cc0968041076a462a701c10b1c06131a93ac2bf05a149ce0a0810ea03301d480c501f81d2407a938c035075a4212937c3bf07f20dda936c083015d1d863b08abca4d704bc0845265825203b40895207857a0b428e5d0850e32042a88dd0850d5a1dbc16c50e18102027a841c14109c5418609a80f3021d0a961aa82a4a05f037404283ff014d3b7e392811492f725ec72f4edb8bbe481a4bdc52d0a5e25ea768caa11b26053c68049f7822a1ebc26342a589260a924bdc97b13ee15bc2b98ac69c73032c8424e098e1202ba703c01f014d2b3e72f8e550d5a38e24fbc52d0a5e2b3c2b68ac893cb0bec4dec5bb09d526d62f4836b21c1269672384851ca9264e296853106f5262e1fc8983877e0de2474c03911d125ee296852f15962b542b58ad092870efc07183fd08e9244e4148ff305ed1d8655f856b158109e63b0827886cb17a41b283cf07d923a607a808720c120e634586e29067180c34886e68f13142c27f8d068ab334142828d0e86df0ef441c40018082000475742ab8ab2131a152c3b10a36105c1c2911b088d0a7637c8771206101462df85c704c9013e09d91ca80070eec26f4001853a011476a836f00023b44347855e80030aac75680451daa0a942518edb053a121424780030002013c028868d021a1c6438e87890f6e0db426383e10a3213e476e42ab86de011476a82a509463b6c14e80431d7a0aac15386890d1e3adc763855f1da220cc76f883983fe420a419c6ad0a6a27da2afc35706f50dbe0228ed5054a128c76d848f00863af403d838f077a0ee41db902903ba3b7c76c8ed11d6e009428d853506de12143a48eac86df000c0278051098e0dbc3c487b4854b0a740228ed50abe3b6c1528079076e049c0928ed101e63ab43448485134a260c25e81a713150a962af8edb008a3b540218ebd205a3b7c152813702490a9614e802701e63ab4344868f06f63b4424289a513261ab429a8ec7054a3ada2afc0451daa0a7409d83bb0d12137a14ec0431d7a011476a8e091c0e0a7409d84a30776049401380ff0abe0e7214ec0431d7a0a740fe81ff0d8e3b1c76d8edf0d5a07ec7038e09008a3b548178ecf026e244c41984a901fe04840d38327065a27944a188e90a0e1d644bd483380863af414e81fd03fe1b1c7638edb1dbe1ab44d28137024e26f40d384b913690a767038e09008a3b540218ebd026e20e4763829d024a009407f855f03b90a760218ebd026e011476a8e091c0e12a425380ff037204840ee818d071e3ad40d1834b053a40cc7658ead02ce20ca817c137032a049c09080fd094d20e609b80431d7a011476a8e091c0e20e481784a901fe068c090502f824a40bc2af80fe907304dc0218ebd008a3b547048e071072077401281b9094e049241ccedb00863af40228ed500923824703855d0abe499476f80ff0d5a049441c838f00f9129e25384a90ce949a60fe81dc936b3b6c0218ebd008a3b544da898b0976279493288131da21214756926781e604d409252658aba157c35f4f6384863d8a931c297043a0c12930c567221a158290cc54b040a400a89dc67b24311186073913a86e317dc23083710815497e06c808ca4bb0124023819ca4b718fc1a786c6a4b30b8c03e859b0d8d495e34e86e6a4ab0f5c2299120a4a71a9c86647318e1e1cc28bcc31d22f1190684f863f8c8216fc31f52518bee118c31b524f8d0a1b72926c1370245492e36890fb0d5d49261cb917f248612d42b390b703fe491e01281d8a48b1e8440b5243872e1a9c25552418ade189a91fc4370ad2189a908d2111496293291ec5730d5d) (ReplayFast.packedGroup 6 0x70a9e7c5151b554f361b59374a7973bec7f084851fad4f2623c91bc8aab07342aa53c78c221b9a9e2c6030bc2445a37bc6f7102d4f0e3bb93c2a37b46f432b87ff21324f0e4159238a78341c49b98828a37b16e48de51018ada43dc8808422a77f2d4428b85111add4ef62798fd096a32dcc2878b50a0ff186483f53bb9a1e4ee62878cf0a76f3efc7da84851dd94ed6575851117e54ece03f80cb01454ec61e084e2a75f0ef425649738a1e25ca9d6cecb030e3c5a402c45310094eae2c0863aa6cf17dc2299366a32b114c1eb840a820303b409491948127024c08053a9872a49829bcd31507924de29d3c3c106fd4e9625f867d270215cc86f87d10c9a2044357536b807a00ec2a541c5838a4daa86fc67d06d6437c9c0460b879a182a244c477091148ce413836b24654e8e22c907ca2ef14ac8bb53a189761a549cd8486894f013486484a702094dd640b87b926ae11e440e87a9103e1e649ba91808d430a2c34086a0a73f0ed43da5365a6ca0bea350c4770d414e761d986faa73715a41b19002a73311449aa53978d461582350c6a120394e56357848122754e4e025804d0acd4e460e787470e494d76300935ca71f207436a538d8e5a054a1f5c3d107d54e2e0e687d6a71318042b786930aa54e1e0778108a32b46540895385806200d424653838ade1a4c3584bc197722f048bf8bb68c470dac341852907a2178c3e887990fd2209c31183e68fd717ac29b479b8f3646023d5c4870f561faa305c52b0c161fa234ac67d0d290be63dd8ff309d616ec17c53498cfa4d229b9c67d26e54e061b5913aa6ff0dec204537d829e4d5a4f2c7b920222792407c61f08551a5634a880e820304040b1537b80f24de603b85a6a6ef1ddc2dbc4eb0b6e1ffa9bac16509194dce295869320d9122625d8488a6e31ef43e187ff213216e417e536f87820dda828c3d120a14db60a5815115750f8e1f1862aa6d747a42a3936987860dda9b3c3d708191f261b587c8a6cb194c3f45363813a17c411b5051a0a24d5a9b0c5f10fd14d7e84b9328901b105c406413f827e471a9aec56f0c514d6e10c83089fef1a3c7fb535997222c940e68b0ca6af11e49ab521d8bbe48729abc3d109d51f262ef857322761f24314535587ae41f29a9c0e101554d462df85cd080d4886910830a86b30d641be534f87820dea3e9c6830bbe15cc23c836b07a214dc3e984ea8c0f181c314534d8d46158a7fbc5fb20063fdc2a341c5838a00aa833c02320cd4d2e1ac83768f4b01743d28446a6931a5425d86b2872b01341ca802a8fdf1e843f750e784c2097c30f90e6a68f11e4275503fa07e4d1685b84b4a43348642d29002a0db11e43fe4feda0da151c7f6854a9fef07147fb53438bee185c1eb89390856035c2af840aa0fb187c83e532784320cec186480587ae17dc49c80d7081916f61e885bd0fd242643df8804a0131a34148918d201248869938e22a373021c05446e389da1b8a711c2911c4603d480291b90561388e1489221039201dc101810f0561252e30a863b1c46252a912c65924494d063e887e10a7208a4314533f8432410299ec0b908594cee047830aa67303cc09153378b6a1b9a99acaa11a7a02745f153338d221a7465753318ad24cb6135863e84eb179c33f853884e7484c419827304ea20b49968757008600fc12443258da6424c192532f862a0c4c519532d906620b43e8913b10561f3c90985730d224cac357813324e21dbc81851f1a64e47c2995c573236b46d441952138c06177c419857324254ca62b69024a64f0084012815ca46f48dc3145325a34e20ca991c7511045445e88b86e6a163119c858532196c614446c8530f84124c3a8c8c52f232145be366916ea24f1784893531b8bc24c6a3c1c3a30f054aa609592a88e3704bc38d41d187520742867c04d219d11c634e8470a61701c48e352ff82664c2a97ec3b125fd4a061da92fca2531a04894527f82f249fa3c4c083250115663c48558a2af03cc8ab47678d3e1d9a8dec5b12379200e0fc8802a63b0a2c98e52578c06495a28fc0490a3d1aee06786baa507033c9415279825a49e28e1c0cb2385480609e9200a3d7082c8f551f5825a47d28e8c3c923a143de34990f687f70f1c1fd4425877a1092975c31d25d54a4e0a29292a39b08148e652c183fe4b028d2c1e523490dc61ec8370a277177c89d52358be648d2704c2010391301e2f08c0688471a6421147f782521fda3fac6990fe91d6e066827b1c121d6a98fc13d238d000601f80008abf0edc2af45c38782264a1aec3b906b90e0e2e183828dfb06d437e42b7876e0ada81cc03b207109a630f80c104d111c61938471209d4c76109832705e9449e8939256a5e70a54979531ba22e495a701c1311c054c662c890fea62f17745ee85ef22ea36722d4c5a90b5e46aa98ac3c909c505861038160a62708242d3531181c602aa371c5fd0dc54c3e84f85a4a61b187c061530b8d5a0b5a984c07b00f207640128124a60f010409686faa2cf459c0e453058d0e151a12ec21b04ba0242981c5c508614c0626684aca36f0f0c8db52ff8a36106c22352fd83ee04cc37d52c3a586043a97dc0e121b13fae7f58446855b00841568088a5f3173c2ec8434a5ef038c1ff91c4a03f082480f4093812a024c2ed455781ce11d2212c557084a0e6a97ad06d03b9)) (q (ReplayFast.packedGroup 6 0x1a5c19f93bd05161bda19fc0b709ba0cdc19a833f0cfa35bc3fe90c09adf1a5c40b859f05f24d9462f47fda1aa458c5e744dd8ffa372419f8697016e0c8433e84dd102e167c8088ab11a1e4ffc82644dda1aa1b54541831519cd0cfe34b80b7064219f419f8d6f066a0cdc90c84dd158a05345c34d6f867e1ff634b80b70cfa35bc69187fd215135be23c83210b5614441458b3106724fa219fcdc9016e0cfc19a86970cfa317c17c88290dda458c5f946f18de2449219fd3b5016e4f0419f87e506722dcc28b8d6ea7834f049dac6971a1e37249ff93b4a7d330ac17c88290dda458c5de53c1816e0ce46878dc916e613cc558815f062a052c79c53b598be2ac418a91aaa09b0c5491c44dd88f241342d584e70a224ed432984dd16050c96189832498e318549f647fd85161a5c05b83210cfa37249f4847927822e1c6f4833918e20be441587ff0a52378c2c0917f0d911bdea0185ab08f237122d5c7fd0b5616c437b86d0a7e311e48a453bda806347a9a0c21517414c6e301931aa48315cc9a040b7a48202dc9de93fd19a94ef692080b70d9e0c645d88a5f09e60c5c7e144898cfa1222920c0b727fa49029dccbff013a2b029b2c5111605452629491492249490605b914b063213cc7e18fd1065a484463883171741486682690c2a1170e441b0504d8a2244b4581882905f1333e1158ea48dcb050c0d6444f865a422a1eac03d006e103a17cc32d278d02de9dc8cc10a1632d45d893b9016e33049208cd114be1b94348831f277a33342fc82f90652306c41c84f10d1a144458d814f0c061aa422787bf0f86425c84c936507960f5464f88030182333c80a856f2099113e23c850f09d6327c1e5880320fa113c1fc921885f3053c23c883310520be41888bb0a77b4ee405b8cc114be490466885111636053c30185df27e615cc3e983290a16324c60d850f196a327c40180c107ae333c83e9015086e0e0431387ef0fe94ee6372831f0dca408405b828b27720c9c41993f11052180c34892410cfa370c83685b91002053c72053b9a48202dc6e2851117060c9c14586e50d964ee4296868b0bf24f046f2850f0a1635ec6da861b10061a9c8bf83970b0a49842b38029239e06dc81a854aa773490433e80b70d2237146f08479051614a43ff87bd0eee0c9ca008ac0a36b0c4498e4f7597fe2fa45fe4e4195822af45f4d3f110651d961098470858f07343bb8765058d122e2858be8816f390468e86091906122c1968c2b065e2cc4372867d1a1e02dc68f856f1eea1fcc2878cf10c3e03048da85d907ae0994673826b0bc618a28dad07d177a10dc2f28626816f17d41408619016e18f422993b89eeb15bc34b90550f9e4e2415e86b0816f17d414086190c7218f405b9405078e03042364e419906122c1968c2b065e2cc47208cf110061562720c50f1a1d122e64186970cfa490468f8833105a20ac41490970f9e122c68e852b27064e2415d906d1a1d122e419882b0916320c34b86e50cfa1a9c68785111662143c678861b22fe0e5c40185690ace49848e791b503720b2c346831f055d200e060940689171f3c64186970dca1aa426c8d0709764d24720869505960aec14485690ae63dd468d868d063e17e42a3848b020e200a920c6e50fc717d48ba40b780e602dc87a46e5a77a1f8c33e832719aa330423c83290656143c60d8b1b0a161b9464f940b196a030440f881d102e501c3f087b9199e45dc178934726ae16b41e58c9320fa114c21b924119a1502e9ef8a5ea157207c40e90970f9e42aa9ddd24520491f8e2ac8c83277a0cb4615832f1662348c34b867d1a1e4eec23c86e50182501c68e852b0fc6347c2f0856f0da220743e7914f28130ae435847e38c3e0a0449c826519ce083c1e885ed0fc64352a03c61f22fe0e5c80a92f9085a0f5c13283c705024792855d383057a4e2208ec11d26291f363e690ab20494f9618a93e527bd501612f81ff21e94fb62f993eca807180c8934e418cfa3902a00c14f137b26f417e53ff9a1e0a2c66053958cfa15cc9ca509384260c4c8c2909305e94ff618e90410b8e45e29b0c3cd26c1390623b84bb1c821ffa878c67d21e11d563aa824883bf07fc0ef53fb839a4e22177c2ef0fd11ff63fe87ff105220748d8534388a64d0a9b2c311042617949b253a188ee4e829fcc3310dcd4cb604e836b0bd61f443cc874f104e0fbc9b18569086e4cb29cdc2811031122e25d84770cfa1ea43e7939b091546ae1948611042a46aa9cdd39b0d29244e0a5832b12261b9a9fbc27124254fd63c9876ea7e715cc348867d10664cac9098edb105a20ac0f980d50fa21f3c89d93810d5e0eb409982d10a1e1dbc3c98446a7e315cc29486910cfa20b441587d10f9e4e543ff53ef8182187c83e85d904c94fb62c08638a7d70a0412f53e982ee430a11ac1bd04694f9e2f99002a36346c436853e5902e167c8089238a7c715b42115119a2fe446492150958626084c2f7909496d3142c5b4512d8f761bb48969346a7c34514257429d83e60a729efc3150da946161899184a7bb03640624c07980e1b429edcfbf1f8a1ab47d0432584260c920e2d36b03894f661df842aa7af0e5c80a5339807600e415a46558caa0bd209ac13526714f561cb86a70c3649829e9c611222d393e4198e4f27014f46060825e8e770a3c14686e90e76) (ReplayFast.packedGroup 6 0x4af4928522188c618f22dcc7bd0f861ffc84c85b905f5114e229842aa433081407c43258bde0c9290bc1b703c1470634690e8a1b7022486d51b18d1a48aa803d007224946be2fc936aa25f15b4878921713f9401e2b69006a18701d4897504d81824052823c5f922e91d560e687552651401e87d89fc9fe3449492293288deb1bd41244e0f8516383a500c529235e44822dbc0ed2381110635385b686f328046f642f986ae0de20dfc3270d2e11040df85190f763fc483882f909fe411c28290c31bae200c6d94ff1888206fc3dd88291fe613fc8034edb887a18aa720c4430bc618aa6f0c6030c4d369e3079360989b13fc6e84a0189fe376a17cc2f909fe31a23ddd04d0f760c545008a36959b18549d54a0189fe06fa4fbc80b10121bb42cf91b091530c9ca0141bf837e0c9c454883310523fcc22089f7180646d456249f7915206fc1938679159a4c6a1b2c12d13ed06fe19388a9088206fc34b828b05ce313433e8de10a220d9437b8a00989b0c9c41988291fe6313433c932f263531365f291b515452b3618a87bb147113a614582f91fe220b4274882a947714a42f4874089d31ffc274874089cb43542d584e5102e167c8088e40915322a456683270d2e0a2c33e86f714752fa618a8a96959b11040df82e71bc222a6454844117ca4cbc82648a9959a22a43dd8441147636746d38aa31a7e053c23185f71fe24e6c6284acd91520f843dd8441037e13dc5668aa306223f0a566c7bb147711041938697051602dc28883651403069c51648a98f7611040df82e71bc236523ddc31320991d0630882150fd116c634686de888b1edc3a04365829e0d92220c4dd037e0c9c34b851920be40842d8883310561f3c3dd8a0117b62f2445488a517be19ec9958edb2242142c16782cd088211141554a01864e20cc4148ff30c420a2c10985e5189a46d417e8a1d02a22a5a3ddc327106620a43dd81bf2042417c1458be914022fd451d937d17a12806193828b17d220cc4148ff3042646d417e8ab302a2069c51245b1837e1a5c3f185b117c20c9c1458a01264116c61938697051616c45fb8acd06ca28fa2d8c67d037e0c9c34b828b042645d42e285b1034e48641888a290a222ada90cd1bd1e7611e455b8dd382962de22d8c32705160b9c0a4815f05fa20043bb85b10c22182430787ff08f211dc6328d731ba636bc06093d6a24319ec91e4c4d837e0c9c34b828b04262804301883308e220b41888a9b17f719ec9204a01953e0c448d58fb1067231321b2c67d08f20d920dfc30f037e413418f8a0109fe2fea500c30f037e413434b828b2356146418f821308e21824307850509fe28048618db318d2200c6eb50a98a2a36ca806c3810fe93dd62318f74892302742f8900c837f0c7c0df830f209a36742488da70c0611c41098be489230c7c0df830f0d2e0a2c8d5904d18a20c9c9e187cf05022f9410984710c12183c6d18d6118e211647108da10c7e171433d8569224246f435784911b11413634b86790dd12b365fb814f147d200e19c8802952b110c76d45b7872e12d20dfc31f0b6e06fc34b867d097e0c3c193828b27861f3c3578569237a11dc23c9219152a2fec6d9821322fe11c43048dd6952b1a5c33e8327051646f423c921917f635dc109860f08e11ff62fa86d88b6f0c3c33e9219064e1a5c145831f0b6e4f245fd8ddb0f83084c82645b7863e0c3c33e92190d2e0a2c2db8abb148611e498e87770ffe45dc2948ad3159a48d4287845915291dee2878a948b6f0c7c187867d24321a5c14592210eee1dec3e085b70d2e19f490c92212152116414587fd235631a2910c32722824c740a78bfaa1530a2c3bb877b0f8216dc6bb8517215116de23c814f0b6d486634b86e88f3b180c48946e985160c9c2d486d30dd21e72826c60308e13dd62fb939a9c834cdc17e4de1816e41346f08d050a2a39026f0cf751a32378468a867d034e2cbc5dd8a711a3217bc18b90751f86145c68984f724aa33ba8ebc4630c7d413634b80b70cfa4134145832727ca424c51b50c18a56475c81247fda73617cc2fb8bfb1ba2353c18887fc8ac316243538615071e1582826d04d2153069c5be504d957605dc0a5815f1e760c445fd500797f646d455d47ab8a520dac3d54ff18c224b7a6f0cde11eeb0cbc720c1a7165d378633e94029b93175c1324d6f8d4e12ba6a8c56f0fe902de26e80b693c719f49d040b7837e335405b83210cfa1a4466086f70a222c6c19b83391906306c30889e18dce1b5641482ed8dda44b417686d4838b17cc34781c4867f1f3c33e8529067d1ff68da8213265a1de23cec5a9222d1bde23c85aa8dd3205c2da9011209d137618f868d22ea401c36f447b829a3d321b2d37126ee500219fd3950ffd06fe05b833f037e0cdc18d83650b8e17e4346829124410d968ba833e837f0cfc26e86f722ea0a2c34b80b7064219f42ee85f90bfa3dd47208311236a084c3bc90990fa21e643a78831106627844f18d511bc24ee47f893630a52209c2bc836b06ca06fc32b83ef07da11ec06a83cd07a61ba43ce844a8def137419f80b70642347c419882d0fa245d433e85f90bfa346c6738573104d13763f1833f816e0cfc26e8337218202dc190867d280637142888b8289bb0cfc05b832109ba348c5628ded106620a47f991b51805137633e80b70642)))) (q (q (q (ReplayFast.packedGroup 6 0x13946448cdd2296180c6119125103e425c28581b3197a32548b58cdb0ad61a6483a86d520c9139633b868d0d120bb422282ef09ca0cbc19681a71672452c58544e5890e0bb42f386770d1a1a2422282ef280634a42728d5706d62b549ba918718111396344867728060c645038a05088a19841eb845109ca0cdc88f8cf324c6173c10f81570856142c01583911b79139634484e8890f1a343448511034e2e5a177c52905de121c6d48cdf08f21a7414586ff0f96142c6e0916b22fe477c6ac448789ca121c6d28cdd08f21a74193828b203a0c5456a44e589ca13a62888b9285df14a42ba85e705de121c272c51111522c8a177cda519ba37d423c869d064e0a2c30487ff0e0240743bb87bd137a139c17744878bce14a42438caf26660c9c14584e909ca313c9cc8d3c890f180c2f385190a5211e4892881f102e1ee42cf90110a16121c0d988a9192a4e6461145758a5236a46fc8cdf1bee11e434e828b0ad6144437f90c1172e1f2c63c882727323562243c3290e821b9c32784e71379111622284870a1e1a2433b8d811152328a243c44505da1a242878cf72296449462188170b3e41ec65144458d121a342878d82844b452c68041b3903a1ea440f87990fa211e42f3836b0c4645cc4139181091a121c0d985770aea089409881c3088a13222d5ce0d104d12e625c8f968a3b207c89242ed8d121a3c1768cd90d121a3c1768d9f189a19dc28e8d270516373c23c869d064e16aa28ec68f05da1a246e782ed0d1e1a248a58c750632367c62686770cc214741838149225a20a483d451d866e14445c543958d3a1ba2176c2ed0d1e32ac1ca8c4b189a19dc83d88290dda458c5ef43958d1e0bb465581bf229633fa176c2ed072a1eec05b42ed989a0e5405b86110d2216d437388290dda48142f085dd0b5e19dc41786f3105a1d5c25f89f713fa13fc17685690d1e19646e6894b086e14722dac32d072a02dc27f9326872b2f4440b859f103a1f3c40f874f19d21a4462682ed0d1e0e545278ba3062e242c37388330b6a183c6398c4108b24d0c5f58c3918ae4d8c9988694921733a4347839511c20bb4330865906422f5c6168319060a498c1838c1d0b9e087c1978b0502ae31849d4850b18ad0e565e888170b3e33a434882ed0d1e184483d86e706420cc41948c850d1e198432c8319060a498c1838b1d121624242e7821f24c2055c015839519860e4c4ee4beb8cee197c88c4bd78d1e33a49ca4bd18d1e313433b82ed17a22fd48c38ab297a34424287850b0da2458c6038bd717d649545e84ce9a2961a3c0d393ab0a2243ec9da4cd78bc24812650c5f709f104768bf9243023a1102602c61b24912efe9ab904922112ece308821506520c546ff923c8dab08f48dd42ed85da313434786770daa2ecc19083370d22184437388290dda2efc8b1851115d92efe3478cc305da18443488bb306421b9c41690970d1e372c0e693fb1b9a313417686110d222ecc19086e710521bb4884882d0eae1b5419b868f177e0844122826b1a922dd428b87e51ae12efe3478bf497670bb411d86d50632498c0f08bbf13c21b54176868f1766313488f821f0632498c330830714c2301418b8fb0980b0cb41988c4d063208ec347865f0cb22984484890b1766078458e83171ee6055c1218cc30056143c2858ecb194232dc0cc839109692efe36a831905da31343478bbf065a335a5dfcc051f620c5c56349e1865a450a36ac2ed189a1a3c36a8dcb1a220ca467490708dab0bb4626868f0cee1b545df832d19091b5633b868f189a0bb44f083290da9278623c8d250d22184419489e10b554c9e3478cc28dab1a4c37b86d520e12efe59a90750bde2efa87dc1bf198533ce18c8306971343ec88442eda7421eec05b868f27720bb49da8c4d0d1e0bb45c48ce990521bb491e8ab2971341c46e542ed8d22313434786770dee2e240df82ed105241c466b4b89989a1444347867719d22e2483a85ef15d933a6626850f0d1e19dc330938920e241d441485ed225a05249938ce9273233ca9dcd3a10f7602dc8a5868f034e4eac195832f19094ed68a58d10a7572ccc0df8b1ca7431a3c3dd80b718c214440d38b04a72b06fc60e47bb8f761a3c27f8c60a2071a4c88184228f77313434784ff229634443dd8cc2a713452c59a52458d2617842b7924a9be717849c492450da13136346868f0d1237cc6d09395189a02da9cac68f0d1a4e542888dd0a72b1a3434781a717194dde586827115e54dc61978c88a6cb29c40df8a5ca55b08941f650c58856426e1dd839c8a8b17cc2c792a1218a151431b909b0d8134761e392ac966b344c59a447b82be11ea689cd13034e34729b0c14500fa0eec1e2842c966b2cd42888d12a3bf15a44134d1d89fe34723a2c7230e8a477a99bc07f015d4cbe1f092b4a643049c09086a501fd4bfe7cb8ee9090a3e3a97ec29906194b7e250842ca4a3209c1b5879aa25702a48dc821f06151fae10c912a8d2f1f3c33c86970ada43dc35787eb0aa6120415d9176a48309d47029124a44317dc910507f8d9a41fa91ec68127bd48d606792fca45707dc97f4789819a1e22566c5f3159945ce3419172a32b17dc8ca48278d06209a8f5c04723d54866815807d008e10b23fcc2db24310fae3fc83eaa3bb01cc2d342c785160b1c70743d988c6103420491dd07b2) (ReplayFast.packedGroup 6 0x189c890883304ea1ac41b481ed01aa130c15c844727ea0b4256acc9b2732323a51dd38113bb3814884468f8d221bc43734391834e1a3c0cc81b305da1a24346865f016e156428384ff19de346408e83908d1f06640d9868f0a0a23e60d380b68d1f0c6419b866124c60c1c0ab8159223e173c0d3868e8eab17bc1968317222d1a3e11d819903660bb4344868d016e274c279850709fe1a3c3aa8cb309b20cb47e647558d12197c32c811d12de4ea2347c23b03c20e446658dd7065a41e21c8c6910bce481440b90070b3e41ec662419983660bb4344868d0cbe066428c85090a0e13fc2828d9516ba35746c2811d1b1e329c0df8cfb22963fc4623419983661d5434882ed0cee2d841c8819915aa23e46538b5d20f61a3c57d48f98cee0bb40d9875516c20e440cc8ad50d22143c2888b4b162a41ec347c82d1056425c3e7932917d61a3a1c8c5e713ba42ea0ccc66117a2329c47c88f7147631f4285833706323294679911f24c6055c0ac802b0722188c0cc92f897a32d843aa8bb585da2e8e378907a96c32d846248c470a22069c57e49a98c224fe23aacb610d1a365434681b3196206fc681831918a20cb430889a9134e0bb433086590a1e14442858d6116ca362419b8cf3223e498c0ab8159041e173c9d4802b1b460e443aa80ad25f12d860d98b6122962c725b0c1b316c206fc6538511034e2c525b0d14b19f614440d38b2a963b33f40df8ca895f7144428b8d5c8d1f363c2888b60890f187c34786890cbe19649c99243072e45fc26584cf0ace121c0ff8013251e169c85880bb08592b5656a8b5d0a162d6a56ac5110a2a3612527c617085528ee653850f193108de06a80d3046d281e68c8a05837e332a4fbc1bf183127760df83131759274e25f80b6929706fc64b482f988a31748b58c768f77207489247a386620cb450a479b9902452c60c473f965a452c57f473d9652452c57d473b86222ed2379c1bf14d1184e0df8b248b7706fc5da45b5862e0c4c536457fa2964842222cb3b22962c320d9c1b30a0a13fc28385b505da449440b859f0a321a2432f857f1aea36c408e8dd520e2332422286f28aff06cc27f85090d122dea20ac2131fcd0f4e1158f84879f461c1e9881e836716d43448677079e06cc6008cd30d3a10548a58d2109670c4c37444158d121e6c1e784b3036706cc344841509d235d40d3873e89d31a3c9a1441589d206cc7ba85b50d1210542878bf91b26319c55c851704220c5c8c38b7b1992205c19b9011209e345a20ac1b31eea118c344850f17f2319c10886891b260bb42da85e70a522ae418b9187103e205c30990111992413c68b841506323eb2274c50f03661a247ba84e918cd14767c38ec9047e3dc2259cc6f20f6334a1e7c3cf0d1230046cd82ed1aa60dac2da85e70cee2b0c8c393751b8d0f3e17685b50bce1a2433b83cf09660c3c18c8d0117c6084c36988172022413c65744b38d1216d434686610f764cd427b8e8d237244ac7688f38879f0bb42da83cf0a390f9e27b8526879f20bc1e781a70e790f3e2da87d105da45cc41381f10ad20dac3cc85e70366188429486770e7616ec4a58459079e0f9c1e585b307a618fc135828109650f9e3cc87e907ce0fb430483b301a615fc3d1844a879f06cc4a582ed0b6a179c3cc836b0fa245cc2dd867707a606cc22c87d105da209c2b4863f0d120a0452883cf145526f661183271861252e17685b50bce1e641b587d122e616ec294873b03661a2433b83d3152512ce3ab81b30d12294422c8617066212cc123473d85da06cc3e888270ad21a243308af10e7a16fc2e285c70a2e2f6422c863f05020a145d3833112962f1418c911f0616066c218494b85da16d42f386890cee42f4520473d83661a244a9851717b11cee3cc83cd255a369a2ddc5bb25590f3e30882ed06d61e642da85e7036614a434486770cc20f3c194873b1216252c1f685bb17f20f4e18b932c879f18440bb87d105da209c2b4917306d61e642da85e7036614a434486770cc20f3c39d890b0e7a252c1f683d30b764cb24a5c09d17f11cf618b8bf887a71d5c3cc83ef07da10dc2dd83d3079a18fc1358247048a033c058873d2349242e1b585e723024dd4369816902d64d5c81186d48e7729e419b8cf3223e2ae40a4820f20a10f3e176868914760f4455c82ed14760f3c1e983d1042a1f448b9882703e200cc2da85e703661a2433b831513ce4cb44e9873a905f1a246a68511034e2d1a3ddcaa1062e2f8a3cdc8290dda0bb489285b48e7f1444380c50f16ad1bce83d8c668dab11e41b5848c8c47197c32c84b48b6b1a2434685b5172e14446ee45b58d121a340d38def09fe37722bbc36b0f3645ca2bac73f0edd121e32f8659268a12aa112c3150296445c327910e836706cc344848718ce0894274c32d199108960d98689044a332434481b31bb219dca01448783661a246ec82250cee1114a018cc8888b11148a58d16888b0c9c66442efa0f632f2112c1b30d121a346ee41b38d1206cc11284ff1bd5089634481b3044a0bb42f386770cbe144427f850f0a162e146be8d9b1b6e11e408e91251bce207c34c9075212e452483282c319a508960d986890d1a13fc6f741b3888a0bb4344868d0cee0bbc24381b31b4a08946578c4f09cb0cb4a0141b385da121c2f386770d1a1a2422282ef0a32)) (q (ReplayFast.packedGroup 6 0x13746f747a184260c442de45ad87be02f421a43ef902e1b5a17fcc011586334c17f8d21029e17bc18982131fce426441186d687d30fbc2d683e88b4714bc29685a28f37384c3cd86491fe91e6e37386431c251d06189931c8e7f0c9c92b473d8bc21b4a378c69d24711a5e32486d28d1b0c8c70781cd12aa091217fc2ff06320a4434683068d1f02e48e781d903fa0aba186c20503910a5e14b821d06190bfe6e382ff0d1e489c278468f85fe14445c2833725d50bfe561868f180237bc18b84f31fa20bfc7e1468fa29631bc1968cd28d1b0cdc5c285111b8d1a2605c803b00720aca326c0b905224ce492945b3965a06fc58b445387ae114a2bdc1bf196515e659781bf16310da61b485790a6d13a622c8526897f1854930449b877a0e6a243c8270fa2204425f89fd0c9a26d21e7c5e7235a44921e5c31902bd0e4e4ee882687232074884433f84220f3a176c08901490ba60c792e2851f06fc648428d8d220a3a13ac5051a1909ce1948b0c8367207c40e90970f9e4f8c15e90f6833332740df8cee823b12ec17440b9817206640d9869105da19dc08e84ff08f2143c288850b04e644948a4881f103a205c3e887e10f9e167c13a828d162606fc15cd07b0e790a360cc81b30d220bb433b833f0476452c1c88beb051a06fc15c8b3487232c5c0df873e867f06cc348833f17d62c5c83d8afe867f06640d982ed0cee0a3483d8b07057315b43d0428d83660bb45908b1f09d243c4588427383660bb4346865f0cb22d645928b71037e111411d907b180a20b49af8b90823b047405c81b305da1a3432f865904e62df46658c690a2a145c83d8db31aee20b460290972652375a139c0b903661a441768273051a2c643cd86f113510a36176811d01720a345d18b00851b0bb42f3811d017219dc32f86590a2a145c1978bb518a630fc602907518c509ce08e8199036606fc1398c18823b06cc346914b140e452c11d80b9033206cc17686770bce0474597879b0a12145428b832f016e3414677848720ea2cd208ec2ed0bce02e40cc81b30d2219dc0df8b19067e142428a8517065602dc6598c9d222e121c3048cc4817306640d982ed023a06fc15c80b911f20a3460c81a70d2202dc2839007193a200c662433f862a2972146c8f903660ae408e81bf033209ce5d98a5c817306cc08e81bf017209cc146850f19350a360d9811d037e02e46598273836604740df850b0a26327205cc1b3057204740df819905da02e4060827312720a3425d850b19220ba61b59109222644a2146c0b9082606cc15c82ed0bce04740df81990cee0a3456a8cb322124f3452d428d836604740df8199016e13fc6594273836604740df819904e602dc27f8505196509ce05c841303660ae408e81bf03321a4417686770a324e64139828d1ca6207c40e88170fa21f843e7859f197609d419f428d86262f2c51d8bec84e74e6428c841303660ae408e81990d220bb433b84bb0a1609cc146831317ee0a3e9929120851b06cc15c82ed0bce04740df86910cee445c3018cc684e71a44139847705d2394c40f881d102e1f443f087a90f9e167c13a93492466352a139c477229102e60d982b9023a066434882ed0cee0e4425d850b08ee02e41398c650c064484500880b10121bb42cf8e5305d21b9a139c1bf0c222ecc10a832904e62ada05cc1b30332141405b847709760ae417685e7023a06fc34885290cee185c22c83930c22085419486e7105a20ac3ab87410f5a1f3c3ff83cb0d2a4d24147828d085610c42bd8381015a02f405c849b049246a409591ef0ed240c21c9c1b30a1627dc08e4391882606cc15c811d03321a44176867707220ca462984ff08f244948a4881f103a205c17887d10fc21f3c2cf8bbf04ea30dc2748c5887230e446298bb315490e4634791250b66184440b87b9268e053c52442b991f206cc3468a05023b1a341c8811d057234648a58c68857304741c8819903661a3427f850f0a1602dc34483930572452c4178c3a85730e4408e86890a1e1a3434b87bb03320e4c1c8811d0d1211e4176868d0572452c63b47bb87220474344850b0d1a452c62e43938722047434481b3033213fc05b850b05da1a342b6839318ba42849cc8d4517e22abc2f48551813a49421c9c50f033211e434686970726154234bd14b1889154617681b30ada19dc2a8869704320cec13481cb22051a5e2a882ed036615b40cc86910a521a3433b86af2206202c404906d0b3e41c41618c248aa3182417681b30ada066427f80b70d2214a434686770cbe196425b84ab070215443ec9055212e41b441588110d2e4e6461287a18d2250248384697a29630ea1c9c2ed036615b40cc86770cbe19641c946898366066427f80b70a16143c23c82ed0d1a19dc32f8659186633e4686939919da0ae4689856d072743c44da87cb096e1e8480684aa857319dc32f917f248615a425b89b4823b06640d982b9072606640d986890cbe1a5c68981a7016e156408e850719dd1a5e17687bb05da06cc1c885e70cee41543e793e321ee1e6c15e90748727452c1c888f9033206cc17686610cb2236c46e8319066e33cc88f926324221e6c0ab81590b9e00ac5cf9187103e20743e890970d2e318c93093a90726314c2898c3e8d2f182434b48f98366066415cc4ff11f109d62f386910c0615cc51d913b0c52) (ReplayFast.packedGroup 6 0xbfc6ab84bb07a6169c2f782ff0cf21a440168481106a452c4778213230a207c40e87d10f9e0da41c988f10a92243c301857322421ac48dd813305390e4e3e88529023a0e4c8788da711f615a4486917f11e5152601b803d09074654480850f11e51206240914b07a6169c18b82ff037e2122240c3d305fe1a4425d8529037e19e4729881d0902120c3ff84791aa5120e16582890d11120617f84bb07a6394c40e87cf0d2214a433c86b309021ffc144868901720d2c99c4481807200f424184811de512ee4b1881d0f9e207c3f083d30b4e17bc17f86790d2200ec01e806d00de02e48a589a323d215242f985fb0ad2169435886af059612dc344867313a2248c49d891b0976180c31389250876490c48f49d1826600b40df88f7106a243c26086030c520a7613b829c934724240df893492c70f4c2d385ef22be0bfa446d14b1269169e8a5889d1a8a0bfe4e883d309fe0bfc28881a711190f4e2d388c31a921a2c2d383d30d22229c45088b90cfa22bc23c80b9063e4ce44b186e30512274c50045a78b4e35223e4c31d1245169e34583d313ea1f2418f867b0d2217ac3458039006e00ec036806f0fc603e44b185a70596180c2b9921d246e08a41158e8e92c71f8c8a58d128f93489c4b143d3807200ec6a489a31a020dac3e488c31222452c18f894101f20c9c1e98861862221821e9c037007600f47ac8fab1d160d0c1e947c98f9222640df914b11391f264d18d5d06d61a2c01b803d00da01bc3f1831f0b4e1f244874d5d93460dac3458037007a01b403781bf22961f8c18f893b0b4e1f2630185730f923a5c1168fb29a03352434589f593ea452c68049a39346355e47b81bf2296248a6a4cd491419354e8a589289a9701048754d49922e06fc8a589469a8b06fc44c4d2989fe26b2690cd21081d349e18f877c9a4b17742f385e126d627c2650c2810ee6069c6508ba29a430f5c239426981824be41344d13927606fc4874d01971206fc67fc9350d16251a5c4c9090d16245a4c4c5e70bde22e2401c5ef21650f560d383391006409c13485d907aa11d483e4973930e13fc4c4496f92e62714283896e936b1a0c4da497389fe25ca34acb890d2933de2f0907499e7144443c468b8d1646ba4b5c96b10f6144c439496b8a2a145c4b54ce99102144428b8970910321cc287888090f321fc285887899bf0d5402e879523920e1217cc3b705f13376017803f1c71336e31283b321e5336606792d099a702e49454ccf97b22a62379c6f315b133266648a710a22069c50b4cc994e6331627f8a709987126408a4c63806e14cc2988c62995f04f40d6405580aa0164657811499770d541c24cb3a722044a657c7250f220e12655c3a92109329680092649947082c8434bd58762111c85384c69317125c155497b94b606fc537486381e20d92425c20b20790df6723884b10c6396c2e186650b921744337852d0abe12ac2158e4d1ca2395420b837c9097391c2e18e4717aa212c431c98b1c8d212e2e485c112f5211e4258863037e211a2dbc1290b6d327603f875a9937104c28393be988b31144dc4c378b921744218497b8c6e432c4bd4bd58a5a14c495e4acf8a4a32524c5c3bf1325123623b848c8a6f2b3c4d48e5f186e39421bec4930a360df21e7c67f079d0df6723898b0b8635941be8d6d0a6e0c5c5ea495592aa124c24a8e1092ab392c24c8e148adb04dc94d45378b9214b42e0852f1ace35a46b685e70cfe1b4c40f87d10a6e15a42b5856d0c6e432c4aa4c9981ce32560a281ac9923037c0d64c8f80f2043a63bc18d03591cc6398815498e719943378049009a12c2637c0f10229319e16288cc98c7011c8b24c6184821d6a36dc5c10db5317609582c1039e0b5c3a3876e8db7197436d4c5781c60ffc0554c5387fe13c22bac4c713a6132204fc08101a2027a0e1c2d50aea070a627c41b025649fa0e7c1e90582073a626c28b21650df629685310cba43a41be42b788260ada4c5c52d0a62262a622cc451cbd312e2f3867f25ca4492622ce250a9e393229ace5f1c8e14d470f45ab8d0616aa621c0e118834a3405244878d06121a2d5c5e70b5526964d28e0a987f07fc0ed4c3b8f1a0e1261cce1f1c5e08ac6fe449b8a5e14c424d4c378c4a38ba618c52d0a663822604d0c3180f0f142394c018b8e173c31c4bf181724ce48664beb878a42c42714bdf878a428a5ecc0b70f592f5e7ca8f5f04563a725e8c5bf26052e8e01b803b1ec2333c7cc493d87864b5a495c9d30d6524862cc859b00f924765cf8931009a011c48e892b08a31144216491d923a2e7c4988047009a2484292842c923b2e8c49e891d00c2019c209846f087601340238bcb9db2107c7ed4bb58cf249125d1c047009a2e7c4988e3512572484287892a973f13fc4954b938c2e013402383d721112e161dd83c508552d862c39396962300ec94b43998776013c251802707312b5656a850515f7142c6e24ad59b6a13fc6d746938d2644ba561c049009a12d2524c669207d28ee83d8cd0940f106c8e14a05809a4b3a1eac5d90b8e0f524fbc4ff0a122dea4eec29119e526a66ec84ff12ab25545c985111bb11a36306868c92ab069c3d648f98626084c19488db8c221e6a417c5ef062e1b4a350c3270d410236061808d22991eb63d68dc68f7711dc34d91bc858f1a7c16347ad85fe))) (q (q (ReplayFast.packedGroup 6 0x3f2c74983e51f8d017e34090ef268d00ee33c91ba80731d3c40f86d6806f3e2474282311ea500b610a868c802b177c2b98550802300b402f80150c22004401c803b063e0a7407c82cb006e1a44034890f1712226433d85df0ae609c491b406980be0054008832d037e24ec44e93f719fd00de016829d0976005430888c3122225044308764805b0bfc01b805f005a01a401d806d050e3d4a17fc01100be282417f8014806f004402f8a09002a00dc17fc271118d01ae0b28f30806f004400a803705fe3a144638211046201ac00a42ff80d2017c016806d050d071605c900480bf1f8c02f830f002200e401d80b901f2401448b82df128e06fc506405f8fc6005402f821100d71844008829d122e11c44a3405f80221f8c4634015802200b447587e3002a00b400888eb11c6180c449806b063a017a035c02d1126238c3018015017200e401d900500bf232c3b288ce802b02e4008802d11d600e401d830f200a232c46781bf0976239a008c29d002a01ac008802d00be233c45488ca80bf0a7402f406b8cee1a0433f860f1321005614e8011005a017c46888d5119e442440b859f0029017e008805f124623bc34084e480bf00442f08329002e0c5442880110c061a048938844807b1a04a01401786520f5200ac73f1195004e2218fde8023004400a899e802300f41f0802d00220a7400983931125004e01e83e100220a742f68611002622e449a821106d1004e01e83e100220a74035867f212a004c18b8848802719fc84a8e53102e167c83d88ee8023017c0098011002e071201ec2ff07a6228401b803d0f4101be30a8b6080d700b414e806f061e01ac4c488930fba0f5610a88da80df00e401d80f900de22621e9c2ff117d01be16f806e85ff005417f439391c2233c465867f09650da6194833f86261e6a17fc0b9005a23544a7860f132219fc14e90951245005600a82ff06d21b3c3b985f7007a11a4340802d119624244788899067e21121b4c02d11962444308869106d21b9c194829d11dd0da601b803d10521bb4884848311e10bfe00a890e853b00e401d80b90632401200ac681002a01bc2f785490d3a1a04016829d061e0c64467832d27a50a7605c869d0d0200b401c803b2672401414488cf12520cb437b406f817200e401d88c3037e01ac802889c80d70c6444e40158d3a1a04016803900761f9c16f8289052203e418780151126227445787dd042a11e43a689e6802b01b4016801503b21a042f786d30a922074494893b08f238a48a78b34805b0a741e9868100d6120405c914b1a4a01bc01683930a9224ea016c02d0c520bfc48089050a1645b447d42ff807600b416f803901f20c3c14e83d30d021cf440b901100de1f9c144806b0172183c8a5869d263a24a49f8888c80df452c0358481053a0f4c340889d117e22a444c406b853a0f4c34086890c0601ac4809127064e354a035c51106d21a24310862907a61b3c035806900da01bc277896f05fe0f544414369834e00b414e83d30d9e00e401e8369099a13dc9e5468980da01ac034806f07a61b3c34489cd0a22143c285888912f226ec27b83d48d1318a41e986cf005a00f423487731312171434485110a1e142c374868b120a23cc9d1886c8dd300b41e986cf0ee6171431488b310ca4e8c451468b853a0f4c34085490c5200b48a5892f22da2492344c3d3007a00b42348989053a1a0448088af0a92354a314c3d30d9e146431484ff139a1a2424084ee8d1318a44e68281174622ba240c3d30d9e120401646298a3225bc31483d30d9e146434484ef0c4201ac034806d00de0f5417f468987a60a7466b881f0fc2178430185190d9e00dc01e83d70c520ce40608689086e18ac135805109e6103a344d3550c53142427f887e88ef180c1979126872700b405c82df0fce19a41c986c3096e45b4144829d07a61a0401e890f11f611a47ba869b08ee24243d588f087270e4c3148898872700ec01682df007203e4187914b053a0f4c340869d07261ba444e4393853a0f4c34084b3072518a61e986cf005a243c4828509194221b21c9c3d30d9e0a7401680b90fce452c16f83930cd2212449d91870ee6207c36085f70fa215a4413891a890317dc3b943d3a29600b41e984bb128d0f4e1e98689122d0f4e3be86ff064e00b41878629263a4264418877707a61a2c4f8848120e227aa3bbc30f263a1de43e8877705161a7414e802d0a521a0c3ff84770d1228244e086a50ee617dc4b288270ad21f2605c895a8d1312ec01646298dfe0a7401b803d118e1a2445f87fd0ad218a43e5882711421e868ca87da8dff1bfc3bec02d007200ec3be46ff8c060c3c18f8765118d1a26463868b117118a614e86830a520a2c34e90110dfe4c7423c88ae89671a74259460f807600f42fd854a8b4f180c3144549864e0c4c62644bb807200ec69343d3807a27ec2348a08872700b401e888d08d2452c49d429d853a00b401e88f713221a2c23489a7133e180c453914b124616d43b2429d87a625cc0169125134e4b1c4c3894f10a20e4c45385e90a5200b43d0829c8903161c3fe43d392e6205c2cf88f70d3a0e4c373832f034e21d21c9c02d0bfe180c3078609133e25a44cc8e290b0e116431b863f0b8a0944218436990f233cc28a89ac85ff0bfc69489b285ff141428589c4853b248c3e48e48805b) (ReplayFast.packedGroup 6 0x762377c0ed24d5191e01780d121090f8e2f187e107c61fa2303c12d09921ebc1e945f581a64afa2d7c52d0d0e19d2057c31910f1001e0fa8cda800b079c3a2870d015e00140038cb28167106c05945ad86a2160e10082ae8aef1a8c2c186870d8115ae1dc842725e10d2692785f50d46161c70c83492075156e09986f88a7b4e34385452ba0024a8a246c3c708e90e462ad902885e7068c0cf807c847317c43a78799013a406a0b9c2710c0d00e6013810e806708e418c8647063e0c3c0198945118a18243b28914806700cc420889b007218242388896807300bc01885af0dae205c410859f0e6e41c41798172806700cc109892d09fe249a019c5ef005e00cc01c42e58be246020d0c1a1034a01f211cc48d0c8e14ac11c82e513f214f4343883b099a1a943a9856b0d850b96172848d0c8e08e42bb85ad0dde0a7434489cb0e660e449cc88d9130a23fc196868119ed1cce43e851513550e4614e89ab130a0e444a842e5891a08e42d6829d0a1614440d38876853b1a1c26686a50d7e1b0c2ca859705ca0a7402688c6853b1a9426693011206069414e46ef92da14440d388708d13163c12a45ad938e14440d388848aef08e42bb850f138d15de24685130aee143c4d545778aee143c41b4577899a1a9434386c30d7e15ae2ca88c68a7717cc4a98e210b2216b2246c9cf0a22069c44543918d0212343d48390891b00d4018848c8473191c29582390a7615aa29ec53d137d15ae29e916d137d14f628589d48a7700cc01a8c4a8473191c2958a0b0bce14f43ea8751118214ac505802f006614ec11c831710bd14ee1098211127e452c472452b8a5614ec8e089608a7714ac4e7904713e600bc0198577134114ae29d852b208e271a295c53b0ad614ac3f190470fb622dc4f7885b131e24cc30086888ad74b1c82389588a774b1c29d85e90bd6227a29dc02f006615ac29d88ad0aee229229dc31f0ad600bc019924f0a7621542bb884e8a7700cc29d89850dde0c443ed89268a7700bc0198035230215dc3cb899d0f1614ea2b5d2c712a20c7c927895f129a14ec34190dd121514ee01980350ad614ea323c9c910ba24144ff86470e661f6c59a4733862222ea323c90513fe1cd44cb868313d217e432391791669191e3248647005e00c40a7817313ca1cca39ac02f0062221c0b987350f52265c485c4792709221e0a4814d029e221c59a8909866e2772482c9c9132e24143408479270a1ea49c74905920a217229ec033006a19fc29e4905862e22ea01cc039047124060bd812b057e2234953903082030b04080401180222f7a47dc01117d523de008892091eb0044502464180221902479c01126c123c60089218894f004425348ef80223fda475c0112161147e008851e91cf004497948e380224c3a470c011203d236e008925891ab00448c848d18022402a467c01122dd232e00890c884ff004413f48c7802243e226bc01109ad230e00890a48fdb00443f648bf8022427a45cc01120ed22ce0089068915f004481948a9802240aa015c011005501f6008807c914304b44c5489d81720d041a288a1032203d40ae83450682064444e48a78746337a451c30d0d8d227601088a32522227436348a3855e0a440af48a19ff603e433482930d8222762c7830c91333a441158f5a912726f41968329191106ce2f3867b224a06cc83a488d8256044a444c683121511ee0bb847a910717ac5fd47dba08e1f6a0adc0f502b50bfe1d882fe8a8b15148e7487f83d2317243cc29117e121d63398a4890db02dc58e48658cd6183a3f5c6cd0fd5218601f8cd890a304dc63b46d58d061b522bbc5e90aed0c8e33c8df2858f0c8c16347838cf61e0a084c12902110ace07782b290930e8c65d409787be025a027c3bb009d07960f292d2908b11f4845483581964cda418c0b922691ffe05c88f4855f02e415742b581720ad2158c0b905611ff60c7925e8fcf1a0c99647dd8172388a3edc31f20110f662fb83d88def1a0437b47ab8c2e4bb23d0c99320691e6e3538c048f071a44995477d806a1e0a0e8c1eb03a11dde00883c904124292084c0ed0211056e8a5815a8013061c09480ed0932002476f42ff8a360bfa3b9d31f1de11d8e023804d085a33a23a6cf2302f23b7239ec5bf0b8a10ba32bc61927360a042e390c68a8b004430c90290d4640e405c854485c7050484182e30d4a136a171c14123b10ace0b3926a818f02e4159409f845a05a404f40c580220b8a047c421018e0314239846d011e18643b144e78022347217ec4790d3a180c19386572462426427382fc8dff3a2475386ad1d4100263878791016200241c246e9825e0b42346c10f004e01cc03d81c725864dfa345c02f01961baa344c5f1029e084c82845a580ea01cc2d245ad802206a484f433b8182187c19d90fc8acf004430f86a7072e159c82685ad03ae41dc864811f096919de33c86811b2518a6289851716cd183e0a08cd28aa34a9c08c4549848208fc7bb44e59d863aec11e8ecc8977179410882710465120e011802702c5120600886690ce62b0c845802a87ab2c6c1938b3087a704b408a4097843602fc04b439d888610ec67843939f324d4c7524161802201f40b082090d810da62f9858f26090bfe0988495030e15d43d787f6853b00440248e00809f128c0278027073901b615f926480d3)) (q (ReplayFast.packedGroup 6 0x36c0b045498aee40a2272c54909ca26647c549a79dea3a6c0b28f4493473a8c0b48fc093433c747d28f7d1dae263e095898e933f40a40ee80c6933b010478d440f8b82174420747518ea20ac241cd26302ae20e23a8c75101f126661218f64932f239c1584991a4c600aa4c7c2c10009262e14980c692a7254c20448a580f6479a2a4c54909c91a1696e80a6887b188434288a5087a29f24c4cc110886306a4c3cf0d1f3a0b147b4462b8c561eb24c2c031006a00bc7354953878a254a4bcc2bf058a3daa4b9c49901e201524b7c041008a010c782496d809607ec03e4969a5461f1473a494783ee251a4b2c04b00f924b6078892c92c70b0416a49618402081c07c443b8e261c643848707254610ec96a495f9d8a1aec7c8495b917240524acc3c909c1254e69084748123086c0488262876f01341db807c92a303b408b48a1808222824a7c0451955253606e892e928f0ed488d40e381c611d20e7c0f11201002e00581ce928b1b64140805092830f8495f493f8fee464c8e9493b828a4aca49ac4ff0a0e24ce0cc8d748b5b0b6c2d6492d857e4aa2388c4190d761c44424443981a61bac37d87090e0a4a8c21c80a083db24b47c081ed1ea924b60f781f31ea123be7b681e71f0502269a980a50bf60222379c6f314f522ee0fb939c916723d41e491149133125c93c84330711211e0fd81d880db04a415f806d05a34a9c1684839a29a00aa315c9a9088610f469845dfa4c60cdc8f84005847e0012004c41f0011158e1d28417001114067ef8ea507ca3f5a205c41b082e3b521f4c1ef03e63d4a01bc0371cf62262035c06b1d090bf654790251489025e37b87e3012e29940df85a11351025e3f1829f037a1a5c04b892d0d5240842ef40978b421bdc0df893310523fcc41687e10f321f44301829f037a0a4c3308a410bca4c7449a87ad05fa17e40e38097150e110c914862b0ad208b41f49166812f0a7c17e88390bf21bdc0df8661037a24cc41687d1148224d43d6869710523fcc45d81490bca0a4442387e10eae1f8c33686690ce20a4c14a88b31572140427e8a2b1526025c2b491cd1bc205cc21b8a510816187c04492b6812f071c520916711de100c4eb80970b9e29448e7856327162b4217ec6f7037e29042f2821305122b2c29482fc926b1b8c5439021154245cc56549338dee1a5c419873f12590bf65508ab90d060bf2496c5a114cd227e27f8aa48bbf29945308a67106619ec2b985df241d0fa61b183e88def0a4437b8a7b113e1f8c53b489f8522227c539892d14f21bdc53d8697244e411c5358a9514e9227e148889f14ee24b453c86f714f61a5c33090e914d6411c53a8e4f14d924b614886f70b4229ea44fc2910dee1f8c53d46f78522294c34e8697051229b437b8a708d2f24b41488697034e227c539492d864e24b2497c3bf08e9227e27f889e925b1f2c0d386978d2e0cac1938a148d2f0a4450b832f14a50bd618982130bde1a5c17a44e78286039c273433f84260cfa378d0110b3e0a2c19386f091f317bc47c447184260c4c238492ba2a641ea008c047002124a60958410924f0ed40fb86ad0f69218e07883b110c6274c303492587fa4c42491c403238915062a0903881ff03fc9264921828a136a462c4791369216e30f88c48f171e2c42d41dd8372077248fc14f166d122e420848a9237142c5f94917954e142c558491598aa142c62f49118d3a1a6434d8cb8921f4cf447843eb813a0faa486cbb109fe2eba1f5c5e308860fac914490b82be3cfa482cb3f0a2234d2481c329241123fe92e819d01b201f2472cbad11b7085423848d99b222f6c3e08ca68b430c7c2d048c7809607fc03e48c5818243d21bfc2f927b20dfa460c28b05f91e9e34187a726ad22ee109904a88b70cd40af445788b6115c03e48b78b8a16fc023804d0869217e42f88b7279e2dca45bc51116d122c693e85110a2e2a2a456c8ad0c52358c28a8b4e915b142c288850f16992296221843915211a165608a8308762a322d0c2df0d0a3fbc2e090210dbe1f8c36588a511620ac445691610d8e0c3410285a1004a323a458c66905260c3481d48ad914a49cc3078141004a1a940e4807b0a42136a452c2df244a03e430791588f7b0cb490843d586560f5236ac36b0f7e1ef43cc87a9230205ac36a489f94e20c9c52e489b8a0a2ee244bd06b09e1222e03a807b050d221e24a8606873b0e746758d1e873b0e74673843d19c1221656f8bbb029a28c243ecf311e8e21e63128f4e90ef141460b487182c649722f8c3110be1217e284850509fe2d9a42ec1891dfd1afe35293af0d7d216e5cd832d1755215642a8c2b065a320a42ac329064e306a427caf7065e303a245c48b17e5210628284ff17cd19564da87790ca920de29084f0904f13fc4584825a77e326c27f8509169d1fa6946928f02c51f5603d807709b51f2e52f84ff14b917c610985f10b791ebe41388250f951e5e0d8887e84b3096421085da8f170ca41938b988ea7067c0d188f68ea30a4c0e4429985322fd428881a715d91d160d581a90e8a23dc26a85250c811d160d581a911b623dc233925a85332ff427f8bf482af0a640ab83068d630cdc9fe45558c1a155229cc67d12550f0e33d878b0f9e14e435881bd05960aba1bdc2050416031a1adc3c306b60dea39ac08102d2054a399c2af0526) (ReplayFast.packedGroup 6 0xbf451c8a7314be2afc5468a4d0bde084c34e841c85fb45ec40f90970a0e0bf25d6c5090a0e21ca426c84d0a0e21625b0c3790b421f943644a5189a6294220ec1cd083a4c7214fc383053d179e2f38298969b467475243798632004c1878379169a2d8454f8be10bde485440b86f119592d863408b610d020e5427f8cc696c32ffc2598cd0969b2a9c68f43798b42004c1bc4aed866230ba558c4ff16f12a9e27f8d14952713fc68c429f86d21a1c234829f2239294647b89810a1e27620b0c04702c1291615f8eea9417178482d922280270d34009484f864e0cb44274a07a15e08f41208ebc940306240c58eae933b3e0c7858ee900da3e32009c013028a267498a49bd9de23a540b28f3e80d701ac774417b917226f40bd817f1d5d26f675a81851dfd22e67678f1902f23cfa1c3c35507460e1a407c8b9101d004e4ce8013137a0f1496549ff868227c606b90d9033926f618f89ce9377430c64a499d802626662d084f292a713fc60c42898a0e2c4a071c2890dee1a5c17b40139cb6004c4a980e29327250c0dd440f9c3a060c72240e3935a004c07140338cf2445a009c01313261ae426980331cba4c821edcfd11e46061476e401380661a94207899309a606b406f80d9091e397430780130d720f6c24e8a50802726644f4801293330f843a689511d4a3e645498edc9327103c2d089ce92a33bec3fb8f22928714242888ab0920344e45224095812a058a059c0cf016505ce2f281728a8b012c2a2468b807e1a2a314c50f0c511ba60f786e8882304a420848a781be2802432c12912a1211609e8c9088a7185c22947978cce21921eec3dd1089129e01284a6844b0cac112400781aa001a0e1c1ef03851b6e7a681831fa1170e73c822b1e4d12d67c681831e61103e269803320a51006198832b109d0f6e553815e8377288427f8a2280670d2c019814103764c5427183c5135906ee2e1803380660f6c5b080e3878a4b22019c1bb01ae06ec1a083db0f2e037c26984d10d5205dc01989cf118e13947ef8efb1f523e647a68edd1fa23dfc4fd812f03e649b415e870d0eda0b5a019c1bb06821e5c26984d10d5218844a180e313fe1004209925d033a49ec25181e325f214ac81b8033096a3bec7d48f991dba3f742078fd6896b011401f8ed2881f04bc06688a687b71b6c36581bb0b42430c0a284e3078a0f0489180a5233a4d441ed85fd0bb506ee25a840f0376050418f89bd262a170e3528e5d1331157e022899c896b103c0dd814102ee123c20483c11326138c35284b4881f18841e2840f0aad14ae2e585d50869103e0dd83c5028205dc24784e30d4a103c25ac6a90282418408780eb1416183c70b8e37025604540f992a705b1103e2e1840e887b290451881bf145d06ee0dd8797032e064c48041bb837610f42098177091e10b4251852a887b06ec25a843d0abe27c44a9c1452629157e20483c1259110f60dd8797087a134c268895303761e5c20481970326157c47f495383761e5c21e81bb0f2e0f840bb8fdf1dba3a944f48a06896b06ec31091070b4212d221ecfdf13d210f225ad379135906ee3cb8621078a2bb41a0925d028a039c271807d0aee1a944dd8193017a109c2af84b512a6197c33988cb0b8e1b044638205037526ee3cb8aed0c42039c2bb83e1082605dc4f489ba8abf1a945a686c10b2e0d6c2af4ba3934e106c5044b9b81ce11ca5c4c3c125ad1e5e0c7879696d33b7420d8fde8f2f1e5c86190d90f2e430c5b4814509c6019c03d88f28abf157c25a4b698c421e5c5b4910726f230244d6486d90da1eb25b4d29102ee123c5b48413031a14aa5b4c7970c4230245b0c145262a273a3cbd2e10f2e0634209929102ee123c295cea51df63b74791852b0fed2d36352865f1fca12d23cbc18d0b422bb426984d10d524a440c881a3139e231c3cb8b1114a12c767c68f0b057e3e0a576c62101ce301a568c42d186e25da553c6cd22e12a4e39087250e061c3c9d9827110692a2e549850709fe2a2a549ca8d0a1e2ac2548c2bf057a3c1a547cc150eca309a53ac3d726a210aa538c3c90d6a137a530c4171f21240677d8fa91f323c8c7e88f4d01de24024ddc9bb1db929467ef8efb1dba3f747cc8f23019a158a524d05720b2169a2e8c5310a5e17442e490c4922f351c2858d4284c316fc2e38260913f245c282889e812f03e404b82b0948b473c0f08293055d283657b832715e9282e7168e2b0c1d28267558e6702ca3aca502c02101490c2689183089403381c3a449ef93de3f624f5c9eb1e8d102e2058bca93ff0f1429291e093f7033c06a8ec493f30ea4323480784b2201a4fac0d101a63e524f9cae106222c9a17ec2fd14ad017e1e8805e93e3188423589bc93df107c76b49eb83023b624f4cf4d1df6059475249e5878a10224ebc8e7056910be17c9287085d27565158a15037e285a4e8c1b703b1273e27989ac939b00dc50849cb82ca059c74849c99e4a3c2c3128f1e938f3b9c7bc8f6d00da3c224d0cf931342033476b4005819a04ac00249c5858a0b047d149c19e323c2415e8f108f2f13947b08fa91efe1e5c79149bf85be0aba4dec4ef135926ee8e18ea48027004c3a6c74d1e9926d67e18f4d02d23a924d0c9a11f25004e50c8013144526ce033806309c126b67ef8f990c4a3f8a4ccce5b0c1d15de1e2847482c3))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbde18c85de84cf2004911881720220bdc17d82131499013e26c82df009e0cdc0278347032e0cec45289b304ce23cc85c433b86760d6c490433b8676168449083c9139e2b0489e8404809f013c19dc3c512410c06066898e816b410c05a404f828a068c02790b9017a25641e4859b11e102f630b827b00d22e1432040698b8a173431b404f834605140bb806912b21ae435a83c9118e013c36690b90ba209ec478833b23f61ddc0f185970b1a0d4430789f1017a063c18090cf085902f63b089c700d626f411e8914809f01a41e4814512b2068c85c88f10b1a013c0c7842d0906426a027c069079242e40a2827b0eee4fbc4ac81a311e216342e886b5113e02f40ce804f085902f642a8e450c1e029e06b89bc80d301a485c827b0346029c4ee4069a17209ec0d18069114a23cc0c781930182476c1dd8559113e2b5405e834d10fa27240a789151b560ca424c8fc8817b476c4458350814f063c3ea88f280d342e42d0827b034624843ea893b09e60eec4798a75018202f4053891710aa01a25ccc0b90562206633486c08d43014440c44059b6a37b46cc8cd10d42347a176c40505d92d864cc84d896173f447918fa91f32073c7a64aed83d207cc7b34ad1877a49dc4634abf8ce230c415a46558caa2c2a3aec1f30eb92ac65588f4a957b164c2c8807c8c670efc9a5462f8102020c734424d884218cc317824c95633e5c7df8fa71d423be404fc2b32306027a549c5c50b9a18ea31ac0d1019a3992246c0e90c6a1232547c0ef25b24e1a546c2bf11192a0e73b8f37045a3cb253bcd870a16362a523ca4714a3294418b83151779294660183111a4529365d883271779291e56292e714710f561ea8a47166120064008c02948f0cbc64148018426348c6f68cd50c0620023b0ca5f0ec229344958abe94871a5c15849e79fc23c8c24b8fdc93cb29dc56b8313147d276e197832b14a527464bd8aac8f471e8c908499b8bc21794521499591f228d24abc07523b925465908327065e2cda4a3c133128d252e44591e4923b086419a909c920745643348ffa91cb16d45194361877e0ee41b045e78bde179a426c1d704c5200e195832f19151f9e0fe89d08f770c4c21e47b999da252c6ac427384e62cec1988c3284e70cac13947af983a30b40df8c748c27184c5cb476b9a1e142c683475f83ea4212369c68305161eea14fc29f1a45195657a81bf15ed193e2e285cd0c79184e3098b3a8c5b035c0549311011610c2305c9a914ee06fc532428f851e33922eed365157116f67778f3d02ca3a4a2d5cd1b037e333225fc6a7097d13e60df8b1a844308841958aec88cb4b7c568408f81ba023a20ec3a507563f521f9c61708690de60a093b086b70f241e2863e85fb0f044f2429f837e3352049c5a1012613cc72d427b808e01342164093869a024a110cb3706522c22107c5091561024e18c809283a7090464e40e381be3102049c6a506f20e0c30785a109a20c3c04984f905be0a7c07181d3041e2f7467e8d970cfe12cc654420fa74e1aa424785091f323f5c77d8fa903e604bc16c87690f1a1c7c4a884a302123f720e9c6a501720b7c36085870b4234fc5f28d031546368c6d08df1042617ac30485bd1b29038e04984d10d4a0de414f93a701720b7c36085870ad2168427c838309a6004c187835b0d02038c17e820f0442074c22e85dd0da6205c3dc827b0b564df46e141d38d02074c34085ed0b561b4c14c8d791bbe207c109860a84f71a040e9cbcf0966324a071c6810d4a02e416f86c10ad2183c26984d10d52123c8bd8f991fae3bec7d4881f102e07cc09782d9212e40443b4876b0ede1e343a187150ebe038c1f98b35072a2ecc0e9827b1efe032446343f38fea0426283884881c71a943078efb02124e1c79180e3093e47fa1adc6a501720b7c36085690b4212dc1ad8ac51aaa300c6918de304261f9c1f9865486b71a9405c82df0d82161c2b485a115260fcc27f835b1a9d0fce2d0832b064e24643a98b2486b737443d78dd685fb163c2cd856911ee276c2d5895684432a0c2d58abc841f339c2d58d1a81270de426986a509a217dc70c820f01720b7c360859b0b1e0884049939b08ca004447b88c704be266c8488994812708843528379041e02e416f86c10ad217dc70c83830c1e134c268830f05fa024c31e85ff06b60fcc5478b9c87e723e4472435b966a309c4958c7c85fb29b452388f9146508861bc86a5041e02e416f86c10b1e17dc70c87e50b420c3c5f28d031ac2368c6d08a5104261a642f584652736314465889030839083e1bc87e50bee134c35284d1061e2d8434080b905be1b042cd858f044218649cd8465002223dc463825f04c624741908339041e2eb431683f284432d8417e83790d4a02e416f86c10b1e15a434085f71c321f941c1860f09a6134418780930c7a17fc110885506b618b4401934107e518b61458461993e143c66043f39006179c4f3435b966a2ef46418c2b2776461a110c6810bee38643f2917b102e167c110878b0a0e14241ad84b31766304a1adc91d0ea62ca2110d0710dce2cd4327869d1766424c5cc40938b3617dc1c184650c5a23dc620928d003a08842ed83f3012627a217ec3790d4a02e416f86c10b1e15a45b085f71c321f941c184d3061e213447b84650c7a4e6c2e682fd0d2e47fc1ad846085fb) (ReplayFast.packedGroup 6 0x1b9a299cbb3175914b613d880e80f301e4296439f82560e7a186c4d10619085e30e821687e30fc43194439806a337a01fc03f087114c603b868c8a5f0e9c450452d80f622ca24dc3a711310cfe2f7833e873f07a44b1437d8bd21b52186c6590d7d041672d830d0cca19bc082806706fa148456191da86fb0414639830d0b46013402580490a5e2554622410586fa0414279437d8b8245d2182cb35147a0c4c56941058a46148408241238326455a082c10502460e7c338885918620d3c1574123820a0e7c55f85c9061a14b42e0852f0c7a14dc2ce8534820b18a41cf8671020a19bc09b866506fa0d8c2e0852f0a6614c495b80d7003e30dc0d3812309560e6c24d807b22ce0ad2082c39f0cca146433785d30ce212bc08288e9134a0c14325815e934b19c41a282b0820b0414314c13d01be4b0a1cfc34b069a14da082c66f0cca12bc28c86710a5e14c40828c63186e0e7c4aa89a50c9618a24d2c37d06c626946ad4859861a172429685c10a5e18f429b859d182d14de18685c90a5a1704297863d0b3a14da32ec85909fe215a29ac65d0a69305e151853481271334049402d91da280c01689188a6b0df41b1852d0a6919761be83630b8214cc1019166861b19c460b82df055e199429685330cba0c343604c17982e308404986650cba0d2c36083c9124130fe10282ae9873125c38849b7a15a26da619c4850219308672d8521182f19948ac413f827e1b0a4c4c98918411066067841885db006c031810e81c3038417680aa96af2d5c60b8b1289c30d6c2704c2f86220c5c59d45358a6a30e414c45a380ce01942d1498ba39e262c0ec46f987d21be2616ce951eba08ac7c64c279e963c847e78fa7039e3e5a224d2bb0b1622a220cc419089130768c9841092f325e47e84c1b93820afc57d4c17837e2ca2576d1cf1316443217dc0b905f518de14285cf0b8e22fc55e8637077e4f9a2a8c5512061222e74f888b1e9123be57688ee982b39c477f81651dc1304e0728286981f1a743488b229813053c59c4c079ef2271478c4c0580464da2494c71512512fee5fd8b3897fb1d344c84bfb829e2dea372c0df0dc9195632a832d17eb0ca45874bf393522c840df8b3692774b6c80948399072056401548f3927623ca5f8c8f5095d2fb628d8fba83d707ac4a74beb806200d47794afb858a3db24c3cafb130e3c4c1608f6e91f3196447c862297cb3eec74e81691e8d2f867a58ea102ca3be25efc50709fe35d25eccefb1e9a059c7e149c9825627225e7cb9d1f292f2e00f92b69773281c7c68f6704863b125d9c4cd20e52eb604990728333141c27f8198973b3e447628f8f0e223cc24aec5c712b9293630a8a4d22a12e1630b8bd10c7926467918f7f1f523e641808edc82c726440b14afb930e0afc15e8f0295a3157461f4a918e460f4a4bcc97915223c3a0e9c1f303a51dfe3bf8f3295833e7c79981691d0d29d615f86ad2555294658884ac949b1a9c2b093930b160bca49dc23d127527be15e86e88cb3196432f84ae939f106c3e2477f9dfa3acc79783011e511d1e3a3877e93930afc6a54977894225da4e3c9ef082e106c769491581ba24524d9c6ad273d0c2686c83088b4b2b442ae85a4922b109c48a498f8762111c853891692b3134c268807c9277090475c48019d92200478a491b87620aaa48bc3b1099124561dc847291f3451447a48f39ec63afa176c0e105d922967758f3502ca3a22445c1651ded21f6671884d837e32322dcc5b91a211ad635a8d1488930e9422446b18d6230ca402cbed18b236fc47c8d088d0f1a1c2ca90fe90033e1c1808f708fdf064c218458d8ade1632316c61701ae24e4316476b8cf248321afc35f2539103623185f708191d868d0918919ea2f4a2f8c61d04c913ae1e885f1062213aa369cd93037e329a35ac1bf198d194e5fc8645837e2eba275c64509d5085e10b884c86ff3a947e1816b1df50d661ac837e8ca319e4357464b834e013a2dcd0fb1b9d13ae328864b0ca616e427546b1984a06fc63c469b8d224f1a2e6c69d0b99174618a85e120ae005c41486ed243d17361458315064e0fbe37885a907dd114e8ca881308a516369fd87ef02e5120e30d934c880b19a4361404f913e013c3f1804f080a42e42798804880b013c24584f52172245c30b809d0c5a3a921cac0cf1fd61f12027c04f0d62013c1ca8d8717b20cdc202439595f642d41ca804f0d36488c40b859f0a16415c6c5832117b2101614883191ff6055c3a44395862e246a14fcfbf092a3c5a027c559009e120c3d6404f8b42156402790b484cf186414092a0809f099c2c6804f06720a7a133c405072a099c027858d0502186416f86c70b32166ca02819f0326063c47f4405809e45842c64395809e0a7c3d681bf183623e45d8429f862a458414f8c1b18d618243b28ba0853f0c5400b8bb3262d099e2ac82670f5a0a7c13387ad0cf20c541ca426794a2099c6f68d2319aa180c3b28c0284cf17341338d1f19a2405c304876517fd099e2ac8603072a1924202814f04cd1016660876517e50e561ca84048b9b0b7c528804f0b9a17446dc8d2319aa36746f183270da5174602785cd0d6a1744683839519691ad6340867f1b2d17462858559072a33022e6c6a30d0e48b22c6c7ad0ed6120e0df84059982142c65a433ba086099217dc66923f5)) (q (ReplayFast.packedGroup 6 0x3c2c02485190f0a1ecc37d891703c60edc8438f911f36105c2b883888b33106c0c092a30e1a157e38b938682bb3cc404385231f2a035c76289fb0836020c0c080b10e1a1c5c1ac8ee902624e1a043c0851e16148c7ca83b10a32157c06f80d71d8a106c0438f3101f706041ca83e10155021e07d8087031a05722afc0851e160d64035849b81f606348984359810a418478540858a3216647ca83591e6203c47cc85211f2e05f424a83b106ca0f4c392870f09363ba497f855f1d0a4ae42018085256a257a2afc1650b6d126e7cc85211f2e12541ac8f3101e205f41e987250e1e14642cc8f95027a0bb43148e8513ea126c06c89cf1d89126e1d8812d008212541e9871f0a7e078c39287930c0e157c1f28f8f076e421c7c88f9b082e15c424d455f83c64a242268f910afa22a47cd449d80461a121accf99263e3ba424e8f8f0b323e5428c85211f2e12541d883591d8a27ec0c380090fee3e4439292b50f260f8491a4359a63e3ba47ca818f01ae1ff41748e850c3e104c4fa855f07c20d640af90d309ed157e1d8849501da04a40188041088e1e944c7879f0e46045c1e982cd03123e0c1a28f8c893b0d8c98f849d25fe14847cc449da63e3ba409485991f2a157c28c892712b2035c74289f51f32148424e8f9692b316647ca931f1dd2249c2af83ab0a3227ec223879f0e2e1042493c41305d21e8620d8ec48abf0f841f2855e8b33148c7cc455fa3723a120adc0f5031e423205fc177030e05f47628f310ffa0ba405f815a875f0ebc7cd44ef87c20f948db8f8e89a73e5479892f71f31127624a8bd48863082c45443f78266249a1ecc1ab035201f2170c4cd07ed0686170859b0b320f6421884cd0fea0682218c67107b110762fb8617154a1f921ecc3d9083a0fde3fa874487b3118c24e83d907ee035c21888ac893b118c293841d87b20b842cd8599258a13345c988ac87b31d141ec851917261fd420e43d985c2163c29083d885c31d148eb846300d20b84206806300ca019c621441d8c9622b2170d1d7069e43920b0c49f093a11f433584d10d4a134c0b08093099a123c209842b0b8a17641eb8fef0f4213bc7ef8f991fba3f5c791855f083a035442480350f2a25640f1805d02560b847d44959808e03644ac4b41a05206d48219396961306141628ca525092a661e487f900f929560df8b8e931b3af41608eae8e6707ec399494d8f5a02de05b803290db30743fb42338bde43b499182328feb012485f4373a77e4f5442f42f7a2161fd20acc435129a10aa019cb4116be21b467e898d009e00cc6ce8d8b0a1e357c19b837309e24baa019cbdd10da33f45a08b5f16f2056452a8c49009e32a41968a990c224c5c4c6831700660bdc5844b7996822d7c436890919f900ce3d6869100652956436914b19f921b61738a551b3232a443686030b4236742388bdc94ef071c1b44a5585ce21b452a8a76968314446c54a5585be0e0c05c86a50d821b0c2cd858f0126183c3a848598cf21a449e24769923a4e6c2108a548e871d0c5a085111a811d0e3388d4109fe350a169c32d0d3a4f4a005c2bf0256481c12187690e3e1d0c005888c820704ac08182d28d7f1afc42c4b6f862a0c444644733a39e1cca5b6ca071f19284e0a7815114252d6e05c86a505be456436084d311ed244e33c924a8e031c045bd48e392ba098a218c61708611146228930d21c5203e407859116d9203e28a850b16f1164628889128b0317cc12a85811c421644471452d88fe075c29646d58daa0cc4407459d8b3a0cac9b88b388cab100432a4b23a4ce0ac2584c6a511961ffa369c6d319f5244653585a112211f762d089d4863b0c748f890210fba463248fc14d123d2b7e0a68c088c930cc43244abf8a262d6a082c14d029e2cea070c10501c10bee08282fa92ef04144bb424d820a0932403c105100d02260828088812304140484259820a096207fc10501fd1fae08287ea811f04140474797820a1e5a171c10505c5183e082860e954b041486d4a87820a4c8252ac10520fd129e08284a6855b0414156425d820a097251ec10525dd1eae08287aa8fff04143ff4a27820a4a2a35bc1050d6d287e08291fc934b04148f943f5820a0fd207bc10501ed176e08285da8ceb041433a46278a22282a300c5e11bc117262d6828685770b6c16e88ea83cf172455040438f9e1784340860126ba0c8c5da93830ade45dc0f380430982189c15d89a49417143c5ac46b58d6a26a24d2c0d50ab50dce19b837292c72c2483d8b2086e70c6448485df02ae0dca4aac60314150dce41c87dd06e60f72489c5151b5d244652a81bf150d1a365138511156913ae0a784ea8af31a342d9850b0af11a363468b7a8c930cb458b42e5813a0b92112c315044a190c324891291d30c6441848b3865e495a44cc14d26da3462337c317113119963378664914341c460f4839a4c620e244cc31515bd216669683111819203e1978c188dab2c641968b0082c70cdc484831902b2058a35fc317062a2f1223bc47714b91a362858b6e8223044478b46718a32192a337c5110a2a2a92332ca210a16287a319c5112151174e5be850b16e1172652c81bf14d902d6055935300e602d22e0c5c722cd168e90686810cf22a8205ad18f015202ac12f80210169167659c8327164514de1958a7a880b198420245359222) (ReplayFast.packedGroup 6 0x3a1202ccf83010a05dc0358f0b00aa3cc403b8f9501ce12540cf80f107a61c943c884b7001601647c483511f32065c76280a1077e0ee47c78f91083e2122050c07d18ae1fd442981691d0901de24a851b10c501660358f0b092a01540cf81771e6203c41e987290f6e04b4005808503460d0403b8f8d11fe146c53a8f95078e3e6a02ac06b1e16063c762805500ae016c02c813d02863ba47c188ef001207dc1f48f911f3606d4960405580d63c2c24a80551f06050c02cd31f00b101de25b804f0aea1fd41d0807c80b306447c6818f1d8a01ac7858495096e002c0428ee901da0bfc7ca80e706b201f44b287f51ece097c12188d680ab06447c6806b1e1604b40bb82bf05a20462005c17703c6044c1658055001601ac4ce400b80160644798405580163cc403b91c6801701640898177010a002c0358f0b025603c4050804f091e045439487b700aa3e5c43185751f2a0eb41b6405580d63c2c0788177022604ac04280a1009e123c08a87210e2a002c0a480551c620aca050c06b1e1603c4089812b001601640a4805502ee38c4050848f022a1c8438a82d71f2e0ace25083a306823e24159860f1dd10e8e06b819c8143002c02c80a11f2e0b5e28d8f9907fe3e52050c0850fa9002e00581130596078c0bb806b032e3c2c7c68b1d025603c41688a8c80173a14040802f00b20f8408981e302ee000476280cb00d63c2c09580f10016337437d87250e0a2a340508f8d02d205fa005c06b1e1604ac065807700e601ec0058f9507663e6c4638f670582106c93f400b80163e3c1fc8f988017002c1d7405980b23b14000814905ae467474242d7822601ac785812b00e6021402a81e300f605dc01780cb05ae3e542368413256a4a8c7c7870d00160ebc37d42d781960264017811300d63c2c095805503c605dc16b86eb0e12106c4b442d787564ad47c7405980aa044c16581e300ee05dc042918f0ad63a147ca802f13ea01ac0cb8f0b1f1a2c74020812b01e22a3439387250ee24b4484282d71f1e0ec435493b11f2d01560bb8f9100aa10e4798811300d63c2c078843f0e4a1c3c02c8e851f32463c62b8ec50d763e5202cc4391e6200bc0898f9100d63c2c078843f0e4a1e44095805500e601ec04283a300b227d4236841309320e14424835306ee3e3a1d1c04503c601cc03d8085129e42147cd83a707460e947cb8f8f1f2a4e9c2c98474887f01ac785812b02ee330a21cc0551f2201dc0398085238a3a1421c83a707460ea47cb8f8f1f364ec42cb93a687fb4a44774436d87fa3e3a02ac0551f3105fe1a08f8880ab3e44022811303c605dc0bf8e85005e01ac785812b00aa3e544fa83a5210a1bac21c87250e123cc435d80f11d8a2a340cb8f8c80ab044c0358f0b025605fc742802f07c23e4416581e300f605dc04283f91f1e0e8c1aa84391e6203c421f80cb1d8a065c7c68499151a015439084130f0e2e6c1b684431f2e274c496444380ee01ec3ea84e30c46166c35286c0887f0e8c02281e3010a42143929279022a3e5c24787d48873044c0358f0b02560b2c0f18177031e06447628b1d01961a2c20f91e282ff0f841ff84031f2a3e3c7c88355022605dc0358f0b025629840bf89fb031e25cc798417f808a0eac01a81e30dd61e343be807700f6021495787a5087212e2089c2db1f05002e03b808520a601dc03d80e7118e3d9c0358f0b02ee044c0788f31031e0644762800b1f19044e0bb806b1e1601dc03d80e7118e3d9c160812b03c60b44089406b810a012409b90611dd205fc7ca80e710a2414c7988193032a03bc0008ec506b201f40f1806b1f3210be4cc84e280d73ba479880ef06b23e347cc8f9700d63cc40418ee901de05dc0428c571d0a032c21792ff07f213c2217c1310216472c38983b50e123e6c94288c71ecd01ae0358c571f310d6677483a1078a0efc1dc8f971f1e3e440988355083e124c1c2878f0e2a30ca0d2c6a50d863f943fd417fa0c23ba40d2834b1f0604bc1a08f8d09363cc40188137009202140bf81ad02ee064c0008ec513f6106c3e2870d0eda22ec7cd835903fe08147b389ef1ea50d6603e908711520f245ce8f9109263e5a0bfd0611dd206941a58f83025e0d047c6849b1e6210dc018808500ea036406f81a30f423b143178e8500d605fc8e18a2314360f841f28443087e3e3c514803f08ba185c1f48543085d06960249061034a065409b83450242009c00f8996834b4184774849b1e623e240b380ef1f1a0bac0d2817703263b144fd8083083614f43e241a59f12126c7988137024203f41838f8d05d6418477481671991057639880b081f70f1c4634085810a3e62043c1f7129d021604285211f2d02160428f0b0a46021c24784931f22499c0428f0b0ada3cc47ca83b10a323ba4098815d1d0a037c06b8ec5083603ea0aec031010a3c2c2b68f311f2a04dc4fa816502ba05dc0d2819300023b1420d87c5254a1c347c786fb03c60eda0aec08523363c2a043c0851e1604dc043818d201d021e043852302ba0d647988e85010227d47ca84b70a323ba40988571096a0d041a28f891f060acc38c871d0e0e1edc87080a1122e00dc27790d08ae3021478581370a323e541d88ee9026203bc70184b725fe166476280d9032602044fa802f107a15c4382872f0142054c1f082e70fba0f9a2b8c3b1010a))) (q (q (ReplayFast.packedGroup 6 0x1dbc2aa894f08450b8e3f182e284c7018c0308239067206b402382810096186413185c704720ce47108ce885c724644a481bf141d0b5e0308067116e17f423742c792920b1c50142d18096012478b8f7305823e82159c04d0092279a035c12b00d50a9e4768a03039a246212bc61911c508e6025804727d508ce119883f0a22215a119c1a70cb908c63028eda82c31a7c2aa413b969e2cf45a588c516a5036e348923b106502ee9bb8b9480231a9c30d906f22fe4e4c0ff83c90022133c05d845700fa38d421580db0c9d00460b08441027645fc98a86a70c364e4c8bf83c920de07fc0b08441027601f42c386b9046208e422a80111ff2480c29583dd07be08ca11cc42b267a17545434161a2fe0f2483781ff0d4e186c9c98145262a01f42c3816108aa155a0b0c65f02c210b205dd17f079241bc0ff86a70c364e4c26690e3099e45f422b890f00fa10ac216893d0b8a02ec3cd91cf0cbe152a0acc81302b108ce05c88e70ce908c61cb911082ff48fc8bf411b8806229a08cc0d9195d040e2d08cce816f288c0818b87016e2cc418a810115d6180c3b28b1a816f2bac05b87ad22962c0c08082710422040c5c38a23062e044c0de84bb04661d2c3218b1b0b3e0cb482b41038b421eb4081831b23e22bac8a58b1b02022c0c2c683731701040e2d087ad09f22cc2080c94d0b422e0c0808b7f15d6288c5c38033230e207c3cc8103168a22245b94103a6862d42080caeb14462e1c0199187103e040c30c81011662086418b86cd0be6163c23483690bb60d8c0de83f104722a4c5a287ab16a1040e5758b870bde288c18b8b0302061b5a089c319052226fa081c8170b3e41ec58d410195d604045c38a2306222c6c98e909910464682080c5a109f21eb202fc5ed00bd02fe0278a22814304dc0ca91570242021614a82b080e301c4031806700ca018462040719cd201c4763804b010a3ab415182a11d6e3b2c118834f068a00fc12f8a07112902160388ec700960d2c1a783451d9600fc12f816b140e210a038c2ed1d5a0124757807100962634432812b1d7a07a41684071809a3b5402484991d5d01ae0f482c11a9500fe0358f0b007e01c40be8f3080e300fc0358f0b030e06247628f8d01ae02fc7428ee900e205ac0bf407180d63c2c01f81871d8a02fc77480ed03123e341a28f830ffa096c7b382c111de1c6a01fc06b1e1602847cb812d0082002c04280711dd204f44228caf20a63a140648f95005e0ec401f8f8906960d047c18b1d05521be201fc085001601c47748caf108a3a14187803f02d24c2c798403f810a002c0388ee9108a3a1465780d91d8a01fc0508f97027a414c7ca83b1005e01ac785812d1446273401f82a31f0623bc0fb81b51f36044c385870309de4b52038c085001602847cb806b1e1601c47c481011d0a05ac51181070b6e240c25e8a2a820301c47c480310016021489b80a11f2e01ac785804101be1b9406b8f8306a204041608f67140a040c0ec8f9b0d8e0cd44a389d513f6059c2694103801602143728071020e03e400580850dca3e0c0358f0b01423e5c0388f8902020b047b383511c6202e48e786fd07220cd412b86c313aa059c7cc8f31134a46e2080c0ed111a040c39089d3125101c60358f0b01da041c018800b01423e5c1a583411f063e3458e8a75151a21bc7cd87270e421c943b887150dd23d4c08080710232104405292ff0046475208cc34b068201ac58e8f0b01da3e0c7c68a8d0e4e1dc43748f531d0a04647ca82a702363b12153c06b1e1603b47c18f8d151a1c94387807f01962c2441a8f670476473a08dc00b010a0d2c0358341163a1f1c0508f971e1638c40478427095a125458b411980160d2c0358341163a3e0c78580ed1f1a2a3439387710dd23d4c392870f0e421c0c3c080a11f2e29d47cd8031025a01041d880d3210a23bc0da81131d8a046479887fd04760ccc173815e823313bc2fa411380fe4a0c41a8f9104762b42080c70f001602143e3913700d63c2c0508f97025a010482981ad24f63e5406480d91d0a0ec4762908500fe4a0c41a88ef1f2208ec0da8ad0814301ac785800b010a38c40a280a11f06414c0d687c71f2a036406f8ec51d0a0b8c77480ed020205ac7c483411f1a2a34392870f08364a8a080c00b010a1f1c0a284e30202024c8cf410180d63c2c0a2800b010a1f1c27181ad01be3a1406c8ec520a63e540508f83139a1bbc080843b1ece151451440a1810a002c0a280598f8e0b7c2714055a3f21f12005c06b1e16002c0bb80851c6201547cb814500b23cc407880a11d8a011c06c8011032e23d403e8f951f1a3e441e084991f1e4a643ca8729151a1fdc08d8f831dd20b143a482a71ece009435b80f724d21a9c26c40a180aa3e5c0358f0b010a028424784991f220eec49040a1815a016402a8f9702ee02841e283c107762f3a050c00b05e6016403580ad033a3c2c79880f102ee01347c8841f01421c9421f83451f050286387879125461aec4248e851f2a24947c7405980aa3e5c1fe818f1d8a01647ca89fb00aa3e5c0358f0b0016158c7c8804d07760bca02cc1911f1a063c76280551f2e05140358f0b0016039c1e2896500fa3d9c12f824318cd01560358f0b092a05dc04280551e6203c41e987210e5a01dc7ca8059068a3e340ce834b1f123e641758735205e) (ReplayFast.packedGroup 6 0x36442b98bdb062202747e28e9112ae02aa122c6d30223044454b41e792ba0c6c60041118632452c14882451ff626fc16f85a1194e473c8308d9517b60c5c0f3898700660cdc8b68b5d02223612122c7db2296311c653832d1b26365433b869b10522f6c376882e83cf14640f340ada12e1d5c30b86990c12084419681cd0aaa40941248245070215a4056826b0e7a18ea146c2e702ee0cac0a5890a84cf33ec1738d95194e1b4c1468bdb062612cc46c867f04ce3632146cca705161a746238be92355079e6ca803309e62a5c0f38cfb194e0a342848b5c851b0cdc8a58319188e113c5ed41e7862a329c34e832705161bc42d488172429036e06d81e708b20a160d388b083cf0a1414680db099e132c015869103ce19f425b80c50ad21abc408880b1012425c376859f22120bd416182f085eb00fc3488f752442292c2ff861520f61a6c11e855314c50bc6540850f14f90b0e32780110c2e1f9417b8a84851b0bc41378aba81b7036c26682f1050a1a440f3867d051a1b3425b8ab705861acc35782cb0ade2ad4353860f11d10b0e55d8ab710161bb42d140db85e20a1434881e70cfa12dc17a8ad706d20044569856f01b61abc881880b26e60b0c534436985e21dea17ac1e7050a19f4146850f0a2206ec17a8a5722960e8a17ac28d050a079c33e84cf099612dc008836905ea0e8e52587bd20f6500c41486ed22c628fa1b4ca65176a298a17ac04b0eb10bc63ed828d834e06ec2889365050b133455c826f8a22091e0d381ba83cf13345508691096e079c1238aa30cf228cc14686af0d6615a41658285153e180c42c856f067e0c3c2da8a9d0dee1b34353826e851b202c4048ff30dda167c17a869b0afe29b2142c4cf099600ac31f84590509091e25b84cd1542079c3f19047153e0a3454d41e7899a133c265824714b2079c3de804b0eb20a1654b850f1511091e0dd832f14b100461cb8010846b0a1411c41bb846228b40dd88170b3e08d45088231145a06ec40b9011142a1d048a58a16846b484483d8a148463284411880b90fc6168418f8a29143a1f6c51586e3208e288430185e50cfa11e450b86911432289410983d11c9e14a43e982f1246108c605c80b70fc616845148a2b0c0617943488a1513aa452c90887a320f609c4108882d242629243a787570fc228942b48247046239042fc8547238608d20ddc1bb074628a451083ab143249f40d0c1a1268606a41b443aba1aa143c33f8679143628943448a2a8747335c50e4005800a2a621b9c00507b102be00280ae86db00145ad4369800a160215dc00505750d8e002883882c700140b14359800a18da18dc00509cd0bce00282f285ff001455e42ed800a275a171c00512b50b5e002845685a300143a242c9800a1d4a163c0050a750ace0028ca2854f00142b3427f800a1dda13dc005109509b600288fa8473001447b4233800a1932062c0050c8101f600288ea80e300144704067800a421a032c00511a9018e00288d080c30014467404d800a232a025c00504fd012600284d6808f0014461402d800a1fb2015c005117d0076002802a8037001403e4019800a0312005c3c30fe5001600580191102001413d4019834e0014023804d085a102c4ba84ff12e10016002806300c201940338019005a11cc0d6925d0fd2013402392f9223d006600280190036148c16b83410dc1006e00c800500ce2e6c45b917480330c84002806300c2013400d8019003a011c033802d035a2e6c2ab834506720f5c29592f9116e0cdc1a38341086a40dc2ff804907f2012c3fa848124e60ac2025c0050016098c29a882d0a0a1d5c4dc88d7100a23f49c588aa8093002c025804700922642016c00b009a012428c85250a4612b4325807080170134024800b095a145428889b0801705dc0318061035a14943b14005800a146400582e10c9608ca005c00b068e001411c85250c7e15a432b84b7009a011c71a8321005a102c4be88d30d2219448d3869a8473013400280471c6a08e40bb804d009212b44b54239800a146402680490472149422c84ad0c9625aa11cc005009a011c71a840b034e21ca038c2b310f5002e038800b000a08ce02680471c6a25aa038c00500160134023804900ce12b471a92cb0a4a102c1ed88728017069c002c02d0466018c030804b008e06b4002864b149a241c4ef869d0c12002c3d68679037e24c448e88df0eaa22d2005c06300c206b4002864b05be4574049826c800b018c03081ad003600640028341063221c2002c06300c206b40258047000a0d3c1a2825f0016281c27f88dc800b00b4031823300c206b40bb804b008e012411c8321068e0cdc038800b173e0c5416891991e2e00147b94239805a08cc11c82a7062e209a153c0490096011c4c388cd00e23ec41218f7284df183c158426d8d4a2b0c17686730561098e02780b6805b1f8c0308019014a011c016891d11da013400e8263066e0c644ec8919065a09b415384bf0a16270a136c23300c6012c00d8e7d1ede05ac0878ee484c7011c016891d1122013400e8263097e14544e1426391222324119806100320294025804700920a9c28b89811726259c04e8e631cda05e445e8e72805b08cc026826305c61aa42d0806f107625244768a03042a23245b78919054e1a644f6802d236a0b1c164826f04da1de409582d9212e)) (q (ReplayFast.packedGroup 6 0x2dc0c08376800f02c47dd805d1d96106c00685270356001a02ec0f31dda035c0854007801a3efc7768131006202c47dd83b10a36017424781371c7e000476580cf02423a440a98fb10316001c1a780e11f4216fc05993b712362f540fb81e907c23f147b982ad015102ce491824d228e3cea003cfb103163efc776813100620ec428d803f06a2090405980070e1a3f143d982b3276e131a0a9c00d1f7e3bb4098803101623eec1d8851b00ba123c1a283471f4200fc0f982ab0f6a1e949db93db07c2301495c412181e63bb40b283768217272c1bb40f389363cec079810b1d22035c7658181048d042e006805d091e3efc0588fbb0762146c776849b1e7603bc70193b701e604c401880d302424ac41f092b51f72011420b81a70376042c0c1879f1f62112c1a286211f4206941fd824d13663d6c8e68fc482431c14085c00d1f7e3bb4098849b0abe3cea079c00d1f7e02c47dd851b017d02c602e800d1f7e039c1f481531e763f0c0798193023e1d2477680eb026203bc019812102161c5c0588c531d2103ce1f480f282ab109c7dc40b182ee064c0588eca82a70fa4073885080bb01748cd40f3826e414a02ec56d1e7600347df81931d96499c7768fc30ce201747dd80e701d603cc090cc57139503ce77680ef1f7e04c4041817702161c4c395815305ce093a075d3b707e20efc1fc892f08da4ad41f940b181061c3439792a309fa055202ec51b009d003600680558a423f0a006c13701d60174006811f20a5003602e83c50a3e126c79d80eb0946123c09b8121032606547658fb1073200343a48eec801b3b2c0bb80e71f72041c4b0803f019a00341d480051f8900360188ecb0106078c02280b100aa1c3400686fb025e3e84105820703fa3f1447981d11ee5017624d8f3b01d6128c7dc848f1f760e9402e81770326047c76580cf0d761c4402a870b1f6a0d4c3818fc30e920f5c7768e9112824dba02ec0eb09463ee47dd8417074a126c022849f094a123c09b8e3f216e455c01380fd1dda00c40798347007e03540ae8fb510921e541a28fa103de04bc02e415d87824d3c2d784e281e73ee47dd84171e763ec4183818307aa0574079842c82bb0a241938b2881d704dc09280eb227d03ce06c8c9481d715b479d8bcb1d2202040798eed139603ac0bb8193032a055c76580cb02b90e66209841f07323ee20aec0bf06d2140c27d815c849f055405f84fb06d107be7d081e903e607dc0f7824d1ee63e247e28f5b049e3ed21bbc49b1e7509367d081ef07fa3d6a043c0e708ea463c748802f084e3ee424c8429008238fc078817d022a1c942118fa106ee093401f842501a23ec404380ad0c623f121bbc413084e3ee424c80f102fa0454392879110923ed40cb8fb1084a12347e283a9070a0d4c1bb4425839e00fa211c31b005a3f1401f81f513f10ffe06b8eca87fb3e840f481f71ee615047e243fb837a03e21bbc3bf06ed0a5614a82ae849f093c1fd834f1f41093e13f8fbf01ca080409e80f301ea2c440388f171e76491c7dc8fbb04a2093c24b8ecb02f61c421fdc2cb01090fa62918fc287bf298c5178609067d0f768ca912314790f6e1e2852512410f6635186a709bd0f5e201883686bb49e4219835c870f136c35284e286bb125c1c341b786ae10941fd92c10aba06dc1ae85da8207148464a404783f6011a02ac41f00a9029e05b80bf0206029c1eb91370f8e04dc0718f3f03023aa40b28e6487af44dc3e38137259a44c2053c0a71171040e8ab8caf01b222e205fc943020602fc05b8337129a1a94057410394be29cc08180330d0212cc51c4285850a2a2a1d7c52308d5040e0818ac4875703c4443436986d22abc53783ab155219fc51a84b314b50eae1d58aab14de0ebc2c789d0875f17cc4ca86d924210eae3018a6f06d22abc51a847114b50e8e0ab836286d325ec2d08aac86bf14240dd43498022490a17ac3d70fd5002e2b9800b24510bc64fb87ac841f0b0c1078dc4858713fc28880b6808711e402141739852482c6158511034e2bda0b1c51915a902b606e880680df02b461a806f1a7a452c43e406f815a30d48a58ce30b4234fc0378603179211c464640ad815a0b0c69e806f02e634fc2f081630ad208ec17a8ce305e2005a17ac0b90d460b7c36286cd0522044c3ff91cf090615944bb835e858701bc0b98d3f0cf22f24646832d05ea4c6a0b9c16300de168469e8573208e34da0b1c06f191a41ec41687e102e62f22056cd3900de180c5e4821104e232340e6832d208a41ea037c06f1a720d2469e8369186a02b40b18331191a06fc0e68ce31ef2485c88f416382c6069c59f40ad869234f40568b3f066e21f2056c2c3069234f41b48c3506421a6c416816300de34e469d8459179202b46464369991a0d2469e81bf2296338a1a4c16305a234ea17ac31714fd0b0e28b8d2e82c700cc27f826680df34ec0378d3d058624144268ce30d4e1ffc23e847f02c50bc618a8a7e858734cc285826680df01bc6718e290a8a044a037c3491a7e2f2403792b508d234dc33f84b3191909162cb81c72609044608882451b2a33ec5f482c31f85099e0888267048b168412242c382220b0c2d086d2858713cc08882c30da636540888cfb05a2069c6538a971b222d7434e828b062a1e72161c5a109da1f8c6c990211b1a34d454b811119f6) (ReplayFast.packedGroup 6 0x2428c802d000e3c5c0298eed053e4eb47e180e701d621b2023c0090a3200b47df8e3f0a363eec02a804707420e9c0aa808e808f01540168fbf0012146c7dd80dd1f86001c14f85191e2e014c77681290062010471f805b276e0efc1fc926f008e023c95a83530dd6104c61d8fb880b700b47df80090a363eec02a842101ba3f0c003829f0a323c5c0298eed01da04a4018804100b6104c21384291f7212b40358389070a21242a683531f6a0efc1fc804702b2260c04386eb0be63cec38f80a307a501ae0038f1700a63bb407681290f1e1c54086405b80a63bb40038f1705d246fc79d89cb02fa24fa02ac02d1f7e002428d8fbb01ba001c14f8f1700a63bb40768129006201040bb83d30e421c9438a805b210a011c8fa8fb4808f0efc0f1824d0286006a004c02d000e0a7c0168fbf000e3c5c0298eed01da016c035800900ee0d92004c0b100d6016c02a879f005a3efc0038f1700a63bb407693b71f8601dc30389d30a463eec00480471d9500260168fbf00a63bb40038f17001248d49978fb8808f47ac0234077800e01dc78b40b180d6016c0168fbf000e3c5c0298eed01da04a401880410dd61c7c03b83d280d7016c0168fbf000e3c5c0298eed01da04a401880411f4201ac7b980b10dd6272438f8fb107a64eb40be80d904b6066c79d40b1805a3efc0038f1700a63bb4094824d1f6a4edc26387b10e2a47d202dc02d1f7e001c78b80531dda03b4094805b07620eb41da83a71f763ed47e28fb906363e8405881170e4e1c843b887150822130416a40b1800e3c5c71f82c1036e3dca02ac02d1f7e014c77680071e2e38fc391886501620ec41d683b5074e3eec7da8fc500aa3ee2058c0071e2e014c776872310ca00b47df80ed07a61ecc0948031260e13241668fa100ef0d1403b4055836e3dcc160831b1f41011e7e281f5069e3e22016c055005a05dc4dd85a109e63f0a016c0b1000e3c5c0298eed005a0f041dd8fb9008e12643fb40479f6a3eec0038f170e4a1e4494c402d81623eec0038f1700a63bb40768129028a2484271848f0d52045439387250ee200b47d0839f1ee6011c01f81f305b100b60038f1700a63bb40948031008200b435e803f1f8a03541d9875e81633f0c1e28145085d028e0bb80071e2e38fc17487fd0852096403bc1891f61014e007931f1e7500d605883e91f75003e0038f1702fa001c78b80f101623eec03b800f07b6001c78b80b31f7d003e00780d31f7d003e39287910e4e1dc40038f1701623eec0738077027a04b40078ecb006a3f0c29180a3032e013c7d880530036078c16d92751f41014e25b8007053e3ed40588fbb077204247dc40359f8602c47dd83bf01ce001c78b852307f2021c236400f800e3c5c07880b11f76020c01a8053019603347488f89001e24947da400f81623eec09e80711f8a1c9c3b88721000e3c5c0078f7301923ee41dc802d1f420b0491540c98a9e0d72007c0b11f76039c09e80071e2e010471f896d03f60ee47dc835506ba003c2a681af03b6094c12583f5262100d604180071e2e04b4392870f0e4203c40588fbb01ce04f4020926d047603247c480711f8a462c7ad820100360efc1dc8fb51f7200d41aa835d03d6003c2a68f73035e076a064c0071e2e04b438780b11f76039c09e80410f123dcc07d8fc5076a07d49388cdd1f6a249474840b181624c7c79d80c901b23b2c0708fbf000e3c5c0bc80f1053e106c94a83d281c302c403a80e0816302c4069c0771f8614845b040b1800e3c5c98f8f3b01e201047df812d076202c40698e910a7e1c7c14f817d07a5034e0588fc31f7e001c78b812d263e3cec078811b1f6a035c765817910c21c94059c29f07a502c67e18fbf027a078c02b801b01a63a4408d8fb501660f840588fc511520a947dc40b183ee02c47d040b382363ed498f8f3b000e3c5c8c78ecb02163ee41de8fc5016607dc7d0410b82f230e2069c1e3027a034c1f28fb5049a019c05940d380ae3efc1d880071e2e4c7c79d80f101a6042c226829f0f3e05f4548410b8a363efa069cfbf0a36015c7df83b1000e3c5c98f8f3b01e204f414f817d07560f4c2be87250e923f143c981ef08624a247dc4077a63e01da051c52320a501de03b8fb502163efc1d680071e2e04b42478f3b01e205f41e987250e521e4c3db81210aea3f0c2918fbb0146229c1f0923507fd028e0858fbf091e001c78b8f3b01e205f41e987290f6e04b403b8fb5075a04842ba8fc30a463eec3a487210e061c7c0208e9101020f9429f80d303de028c151834f006d0486247810b1f7e001c78b8f3b01e205f41e98725095a01dc7da83ad025a04f402085190a363f0c7dd905307720bcc62b81e31d22191c66e8f891d9600ac48a410b81c2132c7e180f389ba13ca070ce3f01c101de71f8077078203867e1805d827a148402e4077800e3c5c7df84ad06ae03847e1926f263e3eec79d817d00ed03860708e910236249429340e18a32001c32c84ad1f7e123c09e8f171c7e4c7c95a8f3b07c203c40be83d30e4a1e4c7e185231f76289c1d880d3088e1a9c15b40b39f8a02c60f882a31eb502a644b84f280bb0e1c307400d87760f6484d4007a0c200347df80b11f760ec428d8eed01e60174765841b000e05dc0c68f3b13960e541f0919c800f02c47dd805d1d9600347df851b000e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c1e080b282170d3406980e50076020c09e81ad069e1ccc0158105068e16b4141810d021645d491386290b7e17144a5811581122f943f7839d037e18aa085c34f01a600ec041834d068e16b4086820900f600ac00486bf037e05cc196908301dd00ae072834d068e4ff48a5802b05221722084c84106221562082d31f0105034e041813d238e0d3401d80bf01ca020c09e81ad068e242466283271fa2033e05c80a88193033c66240bd8b5a006a059c469017900ae041813d00560a04072803b035a0d341a783471212498c0ab836306120634423837109ea25e2044cc1b180d02168108750810704141a6834f068e002404180851836126c04481671e560af479a4089868e0d3c04180851836126c1a6808921021ef2044c10b010502161a7834d010a020c0828a4301ca067c4b681fb069a00241a7816b0e660ac407c8831022a267c129866d0cd240e403c90210b0a022437f86be81070d340048085033e05dc08280e5068e03240fd8083031a3c6406985b725f602ca069c49509323f3c47a8fc8810704141a68009068e02140bb803b01d63cfc05f80831e3214142db4083869e0d1c7d1803b02ee02fc097819301063b3a064c105069a00241a783471f4604bc04281770076301c24d819301d63cfc76780bf0107020c27f8a8e810b0d3c47480850502042401d834d01ca0d1c0d687c7192a034c08b80c90d524dec40d861d001239147e7808913a602cc0678a6c822f0d3481085a12625032608a80c881a7039401d8c95010a09f4084834d069e0d1c36380ef0ea24084064c0c90d7e033c53c408582120d3c1a38fa302120d341a783470e6602140694115869a0d3c5cc827f120504261a680e5069e0d1c0848115022e0024090849b2262007c07e80c3060e3db479a8ec705d6090c0b94121868e0d3c1a68109022a045c57d8f1082372ce42d08b3a822f211c931884e822b0d34004827d047604241a6834f010a0ac44188751208e0c9c78882c51eda09447638185088a19bc34b410d880a1984334827f0d8104261a788e9019204141a7834d0562021415f810925c239c40b5869682130d3c1a680c9021209f43a88085057e04341758efe821b04348238b3b0cde285a086c34f068e2704128817a82130afc1a6834f068e1ccc04289c0820b0414084834f057a3baa082c1051dcd042e1938cc8820b04141a6834f01ca04dc4b681fb0e660ac44cf866d0cd219cc17d838f00f212aa084c3471de104161a38ef11dc20d3c522407184fe01c429340f1869a1b7460940d381a63c62077cfa31f9e1ab47e940ed82be2f62075cf3f02ce3bc2059ce9502d63bc2056c1811d9d00ee0d481a7069a0d3c07680b900760d341a380ad0d961f8c6098961016616b2056c0b903520d34072834f015a00ac1418467017a0bfc98c93e707820f9a056c34713ba0d3c1a681a7010a00ec0d4851901ca09ac07786a9015a043c00f8295018608041b9804907421b1c2b480f10f4603ac110895504e503c645c8f191e7e0eac7e740ef81ca03bc04287330caa041445c80c3003e043c158896101e219cc3348bf110e9041632a89d50c26303c5f985d11e323de44e28b0e81e3195404286650af222e4061801f021e26f2077d2c312c20a1a042d157010a44c2076d1c71062057a075c40104e6213c18a8b0e81c32fec56f814b1a2d034e1608f78819f1eec37940cb8c66174a01dc34d00760022045c4d501a500ee0d4804b04fa0d3c1a680bd0076022c0658347267e0a040d3826b019e06ec4f280eb01da038453d40ed86262394535860322120e4c72c881f044e0f8a075ca3101c30cac7e840cfa67e069c06740dd985e2bca067c08b019e0c4418b8ced013a0e4a045c45f0bf60dd4203840901164ada067c0dd062a19bc23d8bba807709f41a7834d035202f40658347267e02e4140804b034e09ac29080cf019202c406986bf007615a42b790ff233a038407583150cde145428b8bc081d716ec5e340e186220c5c6178ced013a200c74a403b8d22180c01d80dd185e17944018a4881bb2bcc1468bc681a7165436340cf869a00240d381bb068e09f41a7834d035202f4065933f01720a04025826b13ca266c06790ff0d0e15a42c285a7060a1fc434c86ed1492168c29b40cf89ee032e13e81a9069a0d3c81080bc81930d3400440bd8ea2043c0128e09052902c605883150622302a058cbc3062e34aa056c90317321fe4024408f86ae1272023c899008d015e06b800f9e9a003c4f48057032e4f7400f874880af003c4f480c9017a003c06c89e9027a065c1a08057011e048c0298345158232bc29382d7084e10a425680b1015a125c2e3830b187e015c36389a30d5a2b7c6d840bd8192036409e8197068e0d0465783450a4a1d24157801f01860cd406580bd135a033648f8dd31a29032e1e4820511e103261a0808f0cc202ce3348a1e81633edc0b48e988147198c33584ae811f37ec0b48e3c810f22140a7814b15d1003e4f48ea502d2003c1508123069a2c2a03bc6a501261b0a035c09322b9016e3338a2680af3a7c0b48fbc80a7014c73740558792231a029c1691e29011e0828b7c805b03bc0b2871a801300240168ecb01963a440678fbb18ae3f0a016c0d700123a440688f8900a6001c78b8eed069e3e8402b83471f6206240364009805a3efc0048bed008e) (ReplayFast.packedGroup 6 0x3722014c07b239e067c014810f221900a603d8007031a069c0cf81a300520744457913926120e3c268893a8053473c07581fd03b200a4010906105d903ae07581c122fe2402075c909126a215203dc195033e068c03d88af01c9018e08f861f05c6099425184a90436018a03dc19500f60392026c5f10bae0132059ca0522460cea026c0510c3a085c353838f012201d402684aa80f7064c0ca802b00f601440c6935b034e45d40a182df034202cc00486bf0332501c08440b3a6b602ca003c195036e04fc0c680068167216c0598008800f418407580068217320427f8c828167042c05941e197be1eb20edc93508c107468e7906101f1070603c8b22837313fc2ee41b78056064c0ca813f028648440cf8b6d01ca07f40a7d1cf03b2043e01281b9021e0ad20a1c19501ca064c0c6802b26b601448ba82df087a001c09c8142827f069c18f84f3027d050679e8e9302d23eba09fc1951fa103a60a6814f166502f6188800880230e5c00893d5085a47dc256407380f601cc1bd801b04f630fa03ec797027d007600e833701ca00ac1a281e7208100e616e82db0035007601c801d10bd00e600e8459115900760738291003a0c2c01c82db263e20c201cc141052200741859041066e403c01c801b077212b200ec141052202e42ec821f043a013403e80e9036e0d6400d81c906c20abc15a801d068603d440a407d8522173c2e3814100fa02f40738345003630fc60040bd878e18e203ec141038201f405e9052838302f40a08073035a0aec07240bd866e087c10e804d0bb20e8c1b082910282039c05e414185ba04f44744039852200e47fd829100720ac40a382b5040609b201cd201066e0e8c0e08141007107061e2829105620ad40a38203037b039c00d41b7840e160a09cc6a9027200ac1a59021068a00fc8ba87e3244e4ff421e919d0c1600dc138903904c2484209cc08d017e0d7c354808d0696002401580bf01920d14484914b223e1ff490887e717710236015834b03560d140d381bb027202344ed41398696069c1a281ab005604e4046d263267e0a44908808d0d1e2ee209cc34b001200ac01f81a703760d1416f843d045a3a5495b92e101ae007c09c817a835f097c5dc92108343291c004419b847218fa0c4c2950e9101be9e5840900dd061690d910482f300ac01f40918436024412e826482d7104c1cd89c682cf0d2c004415d81ce2b3a0acca55166901be280806e82af03540688e9c814f2d9c0ab8591014e1f8c6d9415796ce055c053863282af2d9c42f831f0fb6168482f8d052042099c6d887430656393c6d640a78cca029c18b8154814f029c40780090cca180c5b385e1044a0c6468240a7935626bc456841310be11640d0802b0202055431687430c9e36b452782f9014d05560aa85110a2a2f9a0aacae90a162b9a0a9c3190011050e53c831315b104c6193828b0d3a0fba094c397002212b2091c41d26cd045e02684b0820306a40d5802b05fe18fa053c63f0ad219fc2f585190c4200fc280924122c60f3c29081a9035606f40e0822b0452088c40f836708622f5c7508e890e9e08dc099893680bb1f6c043401785be00ac00b80e5113a0b4411d805d067a23a4148813d0616414c4ae405d802e0b7c072802b05a202e41c1823b05920cdc0d181970d8e1b045cc836d06b61a8c02e804f1202029c084851c814f14141b4401785be00ac03580170c7e1b1c053867104760b7c18c802b002e18fc05c86c7014e01ac02786c10d460d6c09083830b420d041798a770202083406381e120c201748f68b0a8203184411d830f239e040446d8116820304042828c7e82030ca42828cb71972435c65f40a785a2326200bc30f0632163c16482d10b42005c0538b3b161e2ccc2f3867f05a5005e18783190ad2163c2c382c900d60b4431085a1002e040409881290a2a32fa080c329020233540918de8802f179c00b41318b0e15a409890250a0a36ea098c7d91fe6383c13a41298c220c642d08b0f164a2b74194833e814f08ec0bb833d01e214240af80a682470a2c10a860d039a40943e687670fbe05e437a41218cc22062082c0b3020902c605889e4822b015c504405b8cbe016a006c4a1001904360fc8b4080f319b417d407580ea01e2072c02b06a1034e02b8ba2810b007c253403b931a3b1a015c10d069a0024015808501660d3c06980e5007632bc1a68830810b0d3c1a680d301ca00ec657808481a7067c0868115069a0024015803b01a640842d087e3244e0484188890c8243320c5d58c851912321c63d8c810ae60faa08ac0b9069a0d3c1a392632296447c14885ad055e304c1ac8e0881a7034c086c02b00761f2a082ca5314d20c4c51740f186560cc40b9408592c20212069c34d001200ac059c0b3062a1cea059cbab062e322a041c173062a1ac2015c083069a0d3c1a3802b021a0abc02590610111012e2a49038805702cc1a3834f069a00ec04180d301ca04f40d6802b020a0a0402580f104a20674830808281e30024044926701e2042c2d89175244e18a41d785bf0b8a0452085ca470d7e06fc2838cf9062e2eda078c38d04d102ce01580d301ca00ec041813d035a02e41a6834f068e1ccc08582f301e2304c059800901121afc9338561037e05cc08bc9e1166902ce0858c1301ca00ec041813d035a0bcc1a6834f046a)) (q (ReplayFast.packedGroup 6 0x2c586416b80162c920acc00b1819053e0058dc08287002c5cb413f8016343209dc00b157504e60058b7c8257002c5b241258016335208fc00b1849046e0058d22822f002c5c84111801631e2087c00b1729042e0058dbe81f7002c6ed40f780162d22075c00b192d03a60058ba881a7002c57940cf8016300a064c00b178d03160058b8c817b002c27a40b3801635fa058c00b09ed02a67a681811db9029e0a28054812f056458f408f801613dc72e802b0a4e18fc0d481ab020201ec25b84cb0ad20dcc09d858b138e05ac8e89067011e01c406940918016184a041c00b26b100565978315002901ee174805680e31d2405c80f680bb015c3a64025869241bc1cb852c80332ebc00c851115b900660d3890c802b002c5be8b2f02622c62005c00b09b9004e0e68b348017470400c919d0016004c82385190fb600a401587e3063e057c288808300f61f6c041802500e2024402e80e9002a247a048d3570f7e1f0c3cc873901220274172848502d9024614c87d315dd01c604880710a22020a048c29901d22a0a041c9f3001101ee5b18b2b15ca180c275407188f21e9c86f891e8017470400540198a4246c2009c019004a411c00983210fb60d04688905f0222339472787e31a29004e0098019208e0c841a0905f02221f8c05e8299179a393c5fb40198fb616840389227003101c682385a10b72009403d85eb04ce0dac038407b8c8a2eea038c0250cf61a443f1831f0d6a01ec07240698a4e193c034814500e101ee2b982cb030901e60bb85150a22029a03ac0750a2e189c6bb407594162df2036c0510cf2178436888170b3e20cc036914b0da901b602886790bc21b4440b859f165e1cfc58c405185e201b43018051172e0c6400481bb062e2bc2036c60300a22e5c59c8af10b3a0cfa028c23123822bc45a3831d16f613ac59c404d818a07fc12b403b878e06f201bc88b0a36269a01ad14b0ff9004e2d0800b017243a43ed801280171f6c488800b21a600d40128cc9037e09bc52e400b80160a1201ac0bf0b4206e2005c0250b420c7c3f1800b23621f6c8ba81390a4616fc2e2809701ca10ac190860b0702041c3018833006a20b441590970f52354401b8e4f09122b1c1cb8aa8806f2a6c4418a3280171a444a6803b0bc600dc54d8a950d2e002a01dcac9153e1a4c24390170ad245fc2828aaa806f13fc9d28ab2805300043254025a44e1f6c0148025034e168468b86cf0a22046a014c4f12361009601280290b422fe2014c0250b422ae41888028804b411c0128029863e0022012c5a100520094550831117c500a65658311053100962d085290d06009410985eb06221f8c4d488c114cd00962d08a4117a60df49be4019851e3532000c001034e006401280e5066e004c003802b007e009400080e5032e00a40d181a7001200640c88337067200dc18b8311045a042c0b9803b04e208fc7138e81233a2ff4913840301620f743644037806e13fc3298bba806f1eb45d881bf177900a60008019000e069c0cf81a3005200dc47c80a8806f23e436f4029800200940728339066e00640048007034e291c4808129126900960148345059600640008009000e00ac0cf81a3004a02e416d8039009a01e4036806300f6097c0289175020a1afc0df803724d2410c353838f00ea024408b40378396075c0da8b35006e3fb4880829880db0024036814f177101e60008007015e0e8c8208667071617644bf84ac80db020c0b990210fc60c443d78ba5174e1e2c3c1404d804a0b6c014834500320004004802b03460c2495b919d0042489c026825f1772020a026c0b303b10096014834500320004004802b000e067c0d181af004a22bc01f822d035e27c47348e7b1d2a09040da9211009a49a2014c001034e033c0d380010032063c4848057001202fc8d880c8804b04e452040198002001c0d18025032e0062012c6a50b42001c0d3802b033e068c0bb8025068a0c342798991118e1f22012c001000e068c00cc0e5061a0062000c34b000e14cc00081a7017e0c640dc4013837202fa000c0250052063c1a081a3000e069c03589f10696123c015819f02ee00fc000806d0476097c031807901d639c47578f11005e03440e9883500261c342568f212502169479240eb80fe3b1c74488350e1a1c8c3fb931f1dd501fe15f812b0aa101e60008ecf1f463a5478c863500fe20d40f9802f02561c343ad876d0df6004c16c84c51f9d01b6012818f005600fc01481490682001c0d3806b063e0c641a5830f02ee01e40368773239e041c063898b0cd219cc9f0406da39e224c4db878b2312208439b816f02e2041c115898b1eae3c040f1806c80f302245dc895280c7097c07589448053069c035894c804b0d040d38007033a0c7c2798056800f069c015818d03260654003802504be242442a8bb902e60c9c4a94025832a064c0d3802b033e068c014834b0172018c933812500f2009406381f9239e1bf481481c905e601442f88585200617641db84352171018e0318195032600ac0fc91cf021e40a2031d061005201ac0c689090696001c0d380c700c62bb442a877522fe24d2031c0290696031c149806b063e06344848195000e064c0d3802b00c603ec0ea810f809a0bca07dc0c703c2076c028829301724bd449a83270d9216ac0d98b3481d703ec350407b8b96) (ReplayFast.packedGroup 6 0x68c024800500b200ac003805527a2000c0bb80390aee01a402b81da80d3068c0018577001a0014015800700aa4f440bb8039031e076a032c08910ed001601c8145068200145cc4059800642e202ac039028a015402c810d03f223d202cc121018d012600184d88047217c001c1ab0006012435480650a42069c0118e5d001a14940158039028a00fc7d48efb025e203c4d680a714e21ae41028f7f01fe3d840d88f23058221fc13881c28007008c00685210a4a14640158039028a137c00183c9078226b401f8fdf1f523bec7ee8beb03e60162032c02300560514168835b09bd008e03280db0046069c29085250056057c02b80a9099a12dc0cb803f1fbe3d340f58691019a1784312891280cb148406d81a70046057c02b852500562e14032807b0309019602b80a880bf062c75a40238046132c1b980db00561b340d381ab0a4214940a2805f06321d2483092910c1e02e48a5829100e6007c250863f135a030c040874d138e2d5202fc03911d10166097880c8047008c012c1a70cc9008e0d38521028a00ac29281ab001a00941a0802313d2419c181919b007222b40aa8059101e26b401f83c9118e09c4873808900f22bd202cc1ab00d2017c5274023804a0d0436681a70356149486c92b701ae448c14b8023003e019494e8059081607ba02cc1a703290096290800d034e19940128bd88073016429081ab034e0d141a5808d05b600e403a84cb07820034076911f24c617040e2407181e2283202cc14500b2000403840eb80120424027409981d6006202fc02b0352112431f400f85a2048c007802b06b6149431f864f06e6081404c80d7170a017a04ccf61007e1034752822b15c1017e5b481f4801f0b44047809903f600ac292863f06b6051418783e1007e06ac1a0834b001e0dcc4638fd11f5208147bf8f61057a08f40a38a1300bd026601581bb07c22d3400483e1013205a47a6815f20ce00740fb863f245e14020fdc2d10247023c2938459023b143c0fa40ab8156053c285808e81570b845bd802b0156148c080863f0c9e2e2c2b491250a1e207c0fa90970c2e004417b8b8e81570b8472e87010c2e1164274812317122d1c0d580ab0a01023e04781fb03ea2afc08e808f03fa04e45bd8b67221220743e787a90be602e44f1411d823a07ec0fa808f0a262daa08ec1fd03f607d41e6808f027217b45bd8267221204741b5881f0f320fb4573809d037507ee0478b7b027207f41338b670d2a04742b4825516e9023e0fe813916f619e40478459002243541338b77103e1f4416390f116e9023e133813903fa442440f879907c206ec04781fb15d107f65a184630056488431f86190c2a15a45808b7712562c620fdc43708b212440fa41f786320074080404d8c2202ea007c28106b618fc7ba939b035206ac8ce83730206029c0dd804d04c2116c00740bb805602ec0b6816b065a032c04880d302861a44373882b007e032c0a1869106320a4400e80090c7e08bc2b4892b0786045c63880c4817702ec0bc40cb819602dc27f8138819707dc26680ca83ef457406541cb839641bc04141f583de20920c2cb29030a2c4c0f8c5cd037507be0c28b1303de205c2cf81f103ea2d540f788170b3e2c4c39f8b2883eb07bc40b859f162607c41688b5683e30b9c15c41ef969606ec8c38ae283d71334048405f96022bf402f8af883cf3c8c0be8f4c83b307641b441e583ca3acc0c18ecc83cb062c0c08f3c83c306ec0ec836922da250a0ecc1e1034e07620f1c0bf09fe04ea0f0c505017d076628a81ba833706ec288813a822304440bc82712421054e1388178822305e413881111846180c18b847102a605ca0a7caad029e066c6858315026232f20cdc14f03b220a4376819a83b30bbc8a58c5a8337468c5f7419780a226a20cad19b02f503ae04e80ea83131ff45dc4025a5c20dfa008c025002105760ae8ce509fe069c673415d964e144467241358cf2483485594028103397402b846480f701ec5b4400d801a06ac80c400d8102069c00686648103003444f4053845a02043ae400d805600346578177000e03cc09a83450672065c02941418212002209ac13501ca0034038c2df09b1003609e813500560034290814101ca01c401c41418a4204d409e802b001a14941a2807100361d24298829480e34b0c17e400d914e0032029c0711321003609a8141001a05dc32581970322065428c80f3068a0ce4560807110021dfc02981691d0639fc1808e6680e3473c09a8188804f066c270400d8206057409e91c70e92009c72e805700e229c4006863f135a271c2168b551ae614346b54141826a04f40ec815d0206039416d803900ea0d6c8e38141102a26b44a841db934225e4272898883b304d4325851909b2075e16f80e480cb10b45e88065213504d609a81a701e64c7c1508135000e0d040158b0a826b040c1e58341026a00ac0ae82a11e9a015c7d48fdf1e463f4476e82bf13f6313a0ead15713d1037633780dc828f07943a3833280eb0f240a3801a8017002c03a40cb8016032a082c00b0209011e005804681bb002c06e40bb801602ea0e9c00b0d7d074600587b8839b002c37941c18016291a0dec00b088906e600583e6836f002c82e41b58016223a0d9c00b191506be0058cca8343002c65f4199801631a20c9c00b16e106160058b5882db))) (q (q (ReplayFast.packedGroup 6 0x5c0198019177a236c5d040338c060cfc641803d0065005e0e0801702361d940924017834e033a00ac1bf0191004628c800b066e0ce40158321007e00040ec8141061e180c007827102e61f0419f811e801f006434e925710523fcc44d85d11c1e03a2005c00b002e0054037800f00da1dac285811d103e207440b87e10b3e004409a886b00862c52008c691001e415c19080112296014483d8649163e0c6411940118c06002c2f085b3012e05fc008400f802e023c00b811d0052005c00580b1001d005600b81bb22da005400b804d05be044c04581c706e5013600b804d05be0c6408985df0006228a026c1bb009a005600580150a16002c596831502622c5a026d16d002d011630f9404802f005c005804d03e22c6200bc2c3008a002c5978b1922962c0483d801710521784376920504cd01161618b2f16322dec005914b160241ec41486ed0cf2458c574400b8016032c048400b85ce06f40b5800b01ee02a405a882d212e032c0a180ab00560074022808701890116054801d063205ac1968611047604ac00580f7016a20ac3e7882d212e1d5c065814300561a740da810f01ca034c05b89d30a72045c4808083042227f416582cd059e0584124856911d201148b483791ef5021e9948117015e021a05ac0ab20f605b417a81f50a1e04e2054c603229602ea026c4ff016d002e09c80c307c2002c19a80b50376034c04e80a88017002c0b5816d065a1a749e3882d0eae01340e587d701a502a60588ea4809b01341e88138809b02a406285e9009a171c0718321223d038e06980a9018a14a4173816b0d3a3fa40de404d821a01340b640a9805602a4071810d036e02ea061c50b032500a601580c301cd003e0078028821f07dc014408f811e00a200ec01d0051018e0318028802f005c014410d8ed200a2085c2e100510426527802882072574014410188a600a207fc64f005103ee168802881e30b2401440ed980200a2073d22100510396566802881c731c401440dd927200a206dc7e5005103662c58028819b162401440c38c2e00a2057c615005102ae2fb8028815317cc01440a788b200a2043c63d0051020631f802880eb00048d9864a80a301d40288b012422066490f88170b3e22cc60c40518a22143c27f82c302da219c43481f515fa014457c916b160e2b6c040916d02210206340920d103a1f3c40f87e10bc22ed4191856f26ba4e0c26084c303d2180413b87a480a305b457e8681241a205c2cf881f0f3248445df888902922c1414e805110660c844ee407580f22c04288850b15fd01c628c855880df01bc0cb406981e201a200ec3190039016e335805a808b011420c402980521444038402980ea069c0148b6280eb01c401484ff006501c6133802980ea00a403884ff22b62ada03ac071005245ec40b859f010201d483d84ff18c902068a5808100eb01d46634081805201c40988aa680eb13fc014c0290b2201d4040808722da1ad2043c081156e2fdc0148177164201d41978071230e205c2cf916d229626a434d8c6481031444014c075048e00a40408b3715de2c8403886810965020601480710d0201c48a5896310521bb44178aee80eb02040438c6d00e22ffc2f7894d0d0202dc13186a51b8a143c6bd82a719a237942598075015e347a043c071017e2ffc8c388170b3e28ea040c177041d01d6847807080e701cc01d407180ea043c000807080eb144407d40718216142c07d406f8156050a01bc8e90679009e3e3913700e204dc0d680e301b2009c07981e503aa06ea013c071026e06b406c87c7226e038c28f9061006e00ac1a2802700de2534558851b13d62f940dd406f804e01c41a287c7226e04dc071851f20c203cc09381a500dd009e0388137035a03643e391370a3e009c25180f3085a271c05481f480e303cc0f3802b00e20d140dd8057132200dc89b807503ba40a4157407590be04a44124071932600dc07980e50dca26d201bc037035a04dc02ac34b068200ac0798b0a806f00e41a583410056039c06f80f3006e4184585403781e6015401b899280ab02fc05b8115031616f2023c07100aa455c06b834113ba0aa4023807500f7217479f4075810e060c61640478682277415482a1020e01d4043804702f2468461688210e6e05d41158f01039e3d5a03ac34113ba0aa408c852301b2040c150813d020e05bc39c882300f601d40348f3e80eb0d04130939b00ea01ac0658e530102022c122837280f701ec03580cb0d8e394c463808b01032dac2858b7480f701d4080863f06de05e42e184ad02a901d60cb81790b86462406940718012015603880d700aa056c02b81190006056c28c802b0a463a8473c8e9d007e04b424a817d0762035463787250f261d24058801f07c24a7c9ee405581b20464001815b005601c4020802f02d2015c29180751e6a3d1c4fa803f1e9604cc0f983b1045a09e411d80550e9101de99d80c280eb0c3c1a28815020a03741978f3e80e3455c06b815b1ce205a477f4069909e2fd40384059800e03648988055803e030a024c661080a01dc0134013802605ca01cc0270002000c04989ba804f0014001889e800b000c26c800500b1008e5dc8c3c800b008c0068003009e009c01587e50346001402a93d1236621040a98162804f008c0d180030056051401c83db004d00e641b8023001a) (ReplayFast.packedGroup 6 0xc5c44d400b8a0a04fa003c003001a069c0008005001246e40038761001602f4752400b83a2005404e8158800f000c0a4800d0322069c000804f10421cdc0b888172022059c0c7819f034605dc24d802b007e018c0078007239e02f404d81ed1fa2318476e400985be0042003c15d00060524003878b065210546084007800605247fe91410031000e0018007001a000416f80050021001e00d800b06960d0401c8017002625340018179114a2f844de8177000e002425e807f1829005e00d80170005006e00980030036455400080ea8037004c00181a30002067c006801f0056002c07689e9003602f408090b8803f037c891400b8026002a004c00700aa0034008890903a6002200bc1a3000e27fa00ac6a903a2026404e8014801703cc0058013108a0004015800d233a036c85c4013834e000a005c01322ae017400540138002015c933819d068226d2008c0f10d8d003600981a7001a0004009400f84be2ee4032400d81e6004c0078191005200340098011001e013c949818d1e463f84038801f092a005a007c01300020034008800f129a01c40069293003e008425e80f31fc100860068017003f14140a7401789fe15ea008c01302ee00344a6802b000200fc00b90b909164fbc010400f9212004a006c031001a199c01c9158801b03cc01780b9001a1a9472e8674801b42e401380b90062007c150800d0d861a8c01586c7009e05dc0088023001e05e2011c0c10089003e007802184e246ca00fc03100720b7c013801f02ee005c01581a3004e00bc363837b05e60e840cf803b000e031c05c86c30722008c588806712de26140bc8c27011223bc45281570ab5007e0178027006200e406f834b018e029401086c706f6007a017c03105360122013c003004700c4011801702ee44ca007c319061e1e2c0074023805e0b7c018802b004e0004024804f018e00e40d1819f031e012c3638b1104be0dec01d842d004500be018806b10bd009e0188319006201ac013818f0231009e018803306824584018830f020e05240b787391046488c15080330d8e499c07a8095004e002c0178089205a077c82680b2806700c4049800c8063004c0eb8177002d00be0d7850b0341007e0e4859505e5004e0058013003d00b60058013802604f40bb91c70005004e0098335068a05dc01b402980523f42009c0130936009c01a8012805300ac8a583210522277488f83190ffa0874347849b0312009c03a800a804b00a40128664805300940d3889e804b00b40008025005e02fc0858ab926ca009401780bf02162ae452e914b242241ec41690970052043c55a9329156500be284800a805300ac00e8081035206ac00d40258052227c0128029800200a40f08029005e01ac004402f80520c3c35280b905221ffc030807d25d100a6014802d8002144400540298002002c0148ab90cf211da014c1e3034e066a013ca011d9e061c78c401f82be000a00dc0d9019a006a009c1770007002c00f817d030200b4757801f0006002c8cb914b116205340a5851719dd000e0098027000600a405381b8805b009c00980fb005601b4005915700d202e44ee802d009a144428b8079226200f449980fd010a148c084402d80d200c2009c02d00d200b41a08345005e00ac01381a90006002c00f817d03023abc01f8f110012035c7388169013e33240ec81e100a63b840a8805b1ade08ec0098ab8805b00bc00f800b030605f4013803101ae3c64015800b22ae00fc74a8ef1137a332404681511f46180c51b813b03e611c40164031803e002c0c180ac805f00ac01381ab003e002c0c18181005e00c4019817b22ae010c754821922460144732827102ca144451b4031805e007c005818302fa00c478c402f8682009c0d5800b003e05f40c0802f22ae3abc1488076805f0d14474401f801600bc03d800b005e007c02f8f3e803f00bc00f803d8db6002a018c0590432010a00fc0270a4644c4013919b017201b48ab81ab0006007c07e808527ba11440dc402f86820d1401580270352000c28c800b006219a47a58f35007e00f429382b122ae3bfc0208187092a3ad406b8e79005e034403983f71e9d00f60158345004e0d0401886690a4600f4037866906820d140158027035606a400180770562020c02381d880ef0cd403b408386820d14912806914a101be0058eb5030e3bfc8ab82b080633d3401580270a4600f401f8f4701aa000c7a581ab035214640378030807b3d1c01e803e80df02e40368a1e80630d1479a802b007e07cc1a080f91dc61fe458880690062019c7a18eff1e821214297406d9c3a01bc03680270cda19ac33186cd0cb6002c00181a903560d141a086c3055e038472b8e3b00f21ab42558b111cc101be207800a80db19ac33186cd004e002c0ec808d0006078403684ab070222c41a4806f13b6386a037c6cd1992002c0c181511c8638cc3468ab90d5a418a036c6cd03b2023400183410142028a034c34506820282026c42101fd010e24d92fd2261004e19e80691f9e3e8c35586a90016004c0e68cc9087a0c941ef4013867a01a4348800b009a3de47e78013008501360ef913901dd010e082801900120d2c7d186ab008620a49e388a080873fcc3768fff105e06ca009c1bf002500f643c808080673b040c18eb0802f002c008833706720c8430181a70382)) (q (ReplayFast.packedGroup 1 0x644016400580020034015801d0206447a000c00302be000c00681a70002063c00280dd217100160d3800d00020014004804f000e04140e981bf0016) (ReplayFast.packedGroup 0 0x940008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28253 : (runProg 6 (evenMask 217) (s28253,get4 s28253 0) p28253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s28253 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),Z4702,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,(R Z5175 u86 86),Z1966,Z1966⟩,⟨(R u53 Z2807 53),Z6036,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4092 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),(R (R Z4841 u78 78) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2138,(R (R Z5423 u91 91) u109 109),Z2138,Z2138⟩,⟨(R u57 Z2952 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4338 u91 91) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R Z4929 u109 109),Z1479,Z1479⟩,⟨(R u47 Z2405 47),(R Z5548 u106 106),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3359,(R (R Z7214 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u47 Z720 47),Z4548,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1765,Z5037,Z1765,Z1765⟩,⟨Z2693,Z5747,Z2693,Z2693⟩,⟨Z3611,(R Z7639 u46 46),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R (R Z4743 u78 78) u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2004,(R Z5218 u91 91),Z2004,Z2004⟩,⟨Z2859,(R (R Z6400 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z250,(R Z4142 u86 86),Z250,Z250⟩,⟨(R u90 Z1326 90),(R (R Z4865 u78 78) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2223,(R Z5458 u91 91),Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R (R Z6877 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4380,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1553,(R Z4962 u91 91),Z1553,Z1553⟩,⟨(R u80 Z2493 80),Z5569,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3424,(R (R Z7286 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z791 80),(R Z4577 u106 106),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1818,(R Z5066 u86 86),Z1818,Z1818⟩,⟨Z2715,(R Z5777 u106 106),Z2715,Z2715⟩,⟨Z3692,(R (R Z7696 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3977 u78 78) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,(R (R Z4765 u78 78) u86 86),Z1137,Z1137⟩,⟨Z2042,Z5262,Z2042,Z2042⟩,⟨(R Z2911 u128 128),Z6581,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z327,(R Z4177 u86 86),Z327,Z327⟩,⟨Z1349,(R Z4885 u78 78),Z1349,Z1349⟩,⟨Z2256,(R (R Z5481 u91 91) u109 109),Z2256,Z2256⟩,⟨(R Z3100 u128 128),Z6973,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4410,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z4993,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2602,(R Z5672 u109 109),Z2602,Z2602⟩,⟨Z3496,(R (R Z7376 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z877,Z4614,Z877,Z877⟩,⟨(R u68 Z1859 68),(R Z5110 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z5814,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3739,(R Z7764 u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4038 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,(R (R Z4807 u78 78) u91 91),Z1177,Z1177⟩,⟨Z2068,(R Z5286 u109 109),Z2068,Z2068⟩,⟨(R u121 Z2934 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4230,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1435 90),(R Z4909 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2293,Z5521,Z2293,Z2293⟩,⟨(R Z3208 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4501,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1706,(R Z5016 u106 106),Z1706,Z1706⟩,⟨Z2660,(R Z5715 u106 106),Z2660,Z2660⟩,⟨Z3550,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R Z969 u91 91),Z4657,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R (R Z5153 u86 86) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z5839,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3799,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z4714,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,(R Z5187 u86 86),Z1972,Z1972⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z6100 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u65 Z207 65),Z4106,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R (R Z4849 u78 78) u106 106),Z1235,Z1235⟩,⟨(R Z2159 u46 46),(R Z5428 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u90 Z2976 90) 121),(R (R Z6838 u64 64) u128 128),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4346 u91 91),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1497,Z4933,Z1497,Z1497⟩,⟨(R u63 (R u47 Z2411 47) 63),Z5555,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3382,(R (R Z7226 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u47 Z724 47),(R Z4562 u106 106),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1790,Z5042,Z1790,Z1790⟩,⟨Z2698,(R Z5759 u106 106),Z2698,Z2698⟩,⟨Z3637,(R (R Z7651 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1087,(R Z4747 u78 78),Z1087,Z1087⟩,⟨Z2013,(R Z5227 u109 109),Z2013,Z2013⟩,⟨(R Z2881 u64 64),Z6468,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4151 u86 86) u106 106),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u90 Z1331 90),(R Z4870 u78 78),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2235,(R (R Z5466 u91 91) u106 106),Z2235,Z2235⟩,⟨Z3052,Z6892,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),(R Z4390 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u63 Z1568 63),Z4968,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5581,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7328 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z4584 u106 106),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u4 Z1828 4),(R Z5071 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z5786 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3710,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,(R Z4775 u78 78),Z1155,Z1155⟩,⟨Z2053,(R Z5270 u106 106),Z2053,Z2053⟩,⟨(R u57 Z2918 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,(R Z4184 u86 86),Z334,Z334⟩,⟨Z1367,(R Z4890 u78 78),Z1367,Z1367⟩,⟨Z2267,(R (R Z5485 u91 91) u109 109),Z2267,Z2267⟩,⟨(R Z3104 u128 128),(R Z6997 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z599,Z4416,Z599,Z599⟩,⟨(R u96 Z1643 96),Z5000,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2610,(R Z5681 u109 109),Z2610,Z2610⟩,⟨Z3506,(R Z7388 u46 46),Z3506,Z3506⟩⟩,⟨⟨(R Z913 u86 86),(R Z4629 u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1864 68),(R (R Z5128 u86 86) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R Z5821 u109 109),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3763,(R (R Z7781 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4055,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,(R (R Z4811 u78 78) u91 91),Z1181,Z1181⟩,⟨Z2076,(R Z5290 u109 109),Z2076,Z2076⟩,⟨(R u121 Z2938 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4243,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1448,(R (R Z4913 u86 86) u109 109),Z1448,Z1448⟩,⟨Z2313,Z5526,Z2313,Z2313⟩,⟨Z3317,(R (R Z7117 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z660,(R Z4514 u106 106),Z660,Z660⟩,⟨Z1726,Z5022,Z1726,Z1726⟩,⟨Z2666,Z5720,Z2666,Z2666⟩,⟨Z3581,Z7578,Z3581,Z3581⟩⟩,⟨⟨(R u4 Z978 4),Z4673,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1946 u46 46),(R Z5158 u86 86),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2759 53),Z5845,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R Z4733 u78 78) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,(R Z5210 u91 91),Z1976,Z1976⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6206,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z214 65),Z4116,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4855 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u47 Z2190 47),(R (R Z5446 u91 91) u109 109),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R Z6847 u64 64) u128 128),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨Z512,(R Z4358 u91 91),Z512,Z512⟩,⟨Z1508,(R Z4954 u91 91),Z1508,Z1508⟩,⟨(R u63 (R u47 Z2417 47) 63),(R Z5560 u109 109),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3390,(R (R Z7247 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z734 80),(R Z4566 u106 106),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1802,Z5049,Z1802,Z1802⟩,⟨Z2704,(R (R Z5764 u106 106) u109 109),Z2704,Z2704⟩,⟨Z3645,(R (R Z7672 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3886,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R (R Z4754 u78 78) u86 86),Z1093,Z1093⟩,⟨(R Z2027 u111 111),Z5232,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2897,(R (R Z6492 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z303,(R (R Z4160 u86 86) u109 109),Z303,Z303⟩,⟨(R u90 Z1337 90),(R (R Z4876 u78 78) u109 109),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2239,(R (R Z5471 u91 91) u106 106),Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z6920,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4396,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u63 Z1573 63),Z4972,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5660,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3446,(R (R Z7342 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R Z4592 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R (R Z5095 u86 86) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R Z5793 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3726,(R (R Z7740 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4010 u78 78) u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1161,(R Z4781 u78 78),Z1161,Z1161⟩,⟨Z2058,(R Z5275 u106 106),Z2058,Z2058⟩,⟨(R u57 Z2926 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4206,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z4895 u78 78),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2276,(R Z5490 u91 91),Z2276,Z2276⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7015 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z615,(R Z4481 u109 109),Z615,Z615⟩,⟨(R (R u96 Z1654 96) u128 128),Z5005,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2634,Z5689,Z2634,Z2634⟩,⟨Z3534,(R Z7508 u46 46),Z3534,Z3534⟩⟩,⟨⟨Z940,(R Z4638 u109 109),Z940,Z940⟩,⟨(R u53 Z1879 53),(R Z5132 u86 86),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R Z5826 u109 109),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3780,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4077,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,(R (R Z4818 u78 78) u109 109),Z1186,Z1186⟩,⟨Z2080,Z5296,Z2080,Z2080⟩,⟨(R u121 Z2943 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,(R Z4918 u86 86),Z1459,Z1459⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5535,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3335,(R (R Z7144 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4524 u109 109),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1739,Z5027,Z1739,Z1739⟩,⟨Z2675,(R Z5726 u109 109),Z2675,Z2675⟩,⟨Z3586,(R Z7593 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z986 4),Z4678,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R Z5163 u86 86),Z1951,Z1951⟩,⟨(R u53 Z2763 53),Z5855,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z4739 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,(R (R Z5214 u91 91) u109 109),Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z228,(R (R Z4130 u86 86) u91 91),Z228,Z228⟩,⟨(R u121 Z1280 121),(R (R Z4861 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2207 47),(R (R Z5454 u91 91) u106 106),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z6865 u46 46),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z518,(R Z4364 u91 91),Z518,Z518⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z4958 u91 91) u109 109),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2454,(R Z5564 u109 109),Z2454,Z2454⟩,⟨Z3417,(R (R Z7264 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z742,(R Z4570 u106 106),Z742,Z742⟩,⟨Z1813,(R (R Z5058 u86 86) u91 91),Z1813,Z1813⟩,⟨Z2709,(R Z5770 u106 106),Z2709,Z2709⟩,⟨Z3675,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3963,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,(R (R Z4761 u78 78) u86 86),Z1101,Z1101⟩,⟨Z2032,Z5252,Z2032,Z2032⟩,⟨(R Z2907 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z316,(R Z4166 u86 86),Z316,Z316⟩,⟨Z1342,(R (R Z4880 u78 78) u109 109),Z1342,Z1342⟩,⟨Z2243,(R Z5476 u91 91),Z2243,Z2243⟩,⟨Z3092,Z6961,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z580 68),Z4402,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1587 96),Z4976,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2582,(R Z5667 u106 106),Z2582,Z2582⟩,⟨Z3458,(R Z7358 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z851 65),Z4604,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R Z5106 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z5800,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3733,(R (R Z7753 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4024 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1169,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1169,Z1169⟩,⟨Z2064,Z5281,Z2064,Z2064⟩,⟨(R u121 Z2930 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z4221 u109 109),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4901 u78 78),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2289 u106 106),(R Z5496 u91 91),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7026 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z639,Z4489,Z639,Z639⟩,⟨(R u65 Z1692 65),Z5010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z5705,Z2646,Z2646⟩,⟨Z3543,Z7523,Z3543,Z3543⟩⟩,⟨⟨(R Z964 u91 91),(R Z4644 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1903 117),(R Z5145 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z5832 u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3786,(R Z7819 u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4086,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R Z4823 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2089 57),Z5310,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4332 u91 91) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u61 61),Z4925,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5540,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3351,(R (R Z7166 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z716,Z4538,Z716,Z716⟩,⟨Z1761,(R Z5032 u109 109),Z1761,Z1761⟩,⟨Z2680,Z5732,Z2680,Z2680⟩,⟨Z3594,(R (R Z7604 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z999 68),Z4685,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R (R Z5169 u86 86) u109 109),Z1961,Z1961⟩,⟨(R u117 Z2784 117),Z5869,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z4704,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,(R Z5176 u86 86),Z1968,Z1968⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6052,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u1 Z186 1),Z4094,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R Z4842 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2140,(R Z5424 u91 91),Z2140,Z2140⟩,⟨(R u57 Z2954 57),(R Z6825 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4340 u91 91) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,Z4930,Z1481,Z1481⟩,⟨(R u47 Z2406 47),(R Z5549 u106 106),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3373,Z7217,Z3373,Z3373⟩⟩,⟨⟨(R u47 Z721 47),(R Z4555 u106 106),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1782,Z5038,Z1782,Z1782⟩,⟨Z2694,Z5750,Z2694,Z2694⟩,⟨Z3613,(R (R Z7642 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z4744 u78 78),Z1077,Z1077⟩,⟨Z2007,(R Z5219 u91 91),Z2007,Z2007⟩,⟨Z2865,Z6424,Z2865,Z2865⟩⟩,⟨⟨Z251,(R Z4146 u86 86),Z251,Z251⟩,⟨(R u90 Z1328 90),(R (R Z4866 u78 78) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2224,(R Z5461 u91 91),Z2224,Z2224⟩,⟨(R u121 Z3027 121),(R Z6879 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z541,(R Z4382 u106 106),Z541,Z541⟩,⟨Z1564,(R Z4963 u91 91),Z1564,Z1564⟩,⟨(R u80 Z2495 80),Z5570,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3425,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R Z4578 u106 106),(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨(R u4 Z1822 4),(R Z5067 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,(R Z5781 u106 106),Z2716,Z2716⟩,⟨Z3694,(R (R Z7704 u64 64) u128 128),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,(R (R Z4766 u78 78) u86 86),Z1146,Z1146⟩,⟨Z2044,Z5265,Z2044,Z2044⟩,⟨(R u57 Z2914 57),Z6584,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z328,(R Z4178 u86 86),Z328,Z328⟩,⟨Z1352,(R Z4886 u78 78),Z1352,Z1352⟩,⟨Z2258,(R (R Z5482 u91 91) u109 109),Z2258,Z2258⟩,⟨(R Z3101 u128 128),(R Z6978 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),Z4411,(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u96 Z1637 96),(R Z4994 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2605,Z5673,Z2605,Z2605⟩,⟨Z3498,(R (R Z7382 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z885 u26 26),Z4616,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1860 68),(R Z5111 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),(R Z5817 u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3741,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4040 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,(R (R Z4808 u78 78) u91 91),Z1178,Z1178⟩,⟨Z2070,(R Z5287 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2935 121),Z6718,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4238,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1438 96),(R Z4910 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2294 u106 106),(R Z5522 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3209,(R (R Z7067 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4502,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1712,(R Z5017 u106 106),Z1712,Z1712⟩,⟨Z2661,(R Z5717 u109 109),Z2661,Z2661⟩,⟨Z3574,Z7568,Z3574,Z3574⟩⟩,⟨⟨Z970,Z4659,Z970,Z970⟩,⟨Z1928,(R (R Z5154 u86 86) u106 106),Z1928,Z1928⟩,⟨(R u53 Z2756 53),Z5841,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3801,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z4721,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R Z5188 u86 86),Z1973,Z1973⟩,⟨(R u53 Z2818 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4109,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R (R Z4851 u78 78) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,(R Z5429 u91 91),Z2160,Z2160⟩,⟨(R u121 Z2977 121),Z6840,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z462,(R Z4348 u91 91),Z462,Z462⟩,⟨Z1498,Z4934,Z1498,Z1498⟩,⟨(R u63 (R u47 Z2413 47) 63),Z5556,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3384,(R (R Z7237 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u47 Z725 47),(R Z4563 u106 106),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1793,Z5044,Z1793,Z1793⟩,⟨Z2699,(R (R Z5761 u106 106) u109 109),Z2699,Z2699⟩,⟨Z3641,(R Z7656 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z4748 u78 78),Z1088,Z1088⟩,⟨(R Z2024 u111 111),Z5228,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2883 u64 64),(R Z6478 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4156 u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u90 Z1334 90),(R Z4872 u78 78),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2236 u111 111),(R (R Z5467 u91 91) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3068,(R Z6897 u46 46),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z554 4),(R Z4392 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u63 Z1569 63),(R Z4969 u106 106),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5582,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3441,(R (R Z7331 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4589 u109 109),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u4 Z1831 4),(R (R Z5088 u86 86) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),(R Z5789 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3713,Z7733,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1156,(R (R Z4776 u78 78) u109 109),Z1156,Z1156⟩,⟨Z2055,(R Z5271 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2920 57),Z6634,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4194 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,(R Z4891 u78 78),Z1394,Z1394⟩,⟨Z2273,(R (R Z5486 u91 91) u109 109),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z602,Z4470,Z602,Z602⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5002 u106 106),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2611,(R Z5683 u109 109),Z2611,Z2611⟩,⟨Z3527,(R (R Z7391 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z917,(R Z4633 u109 109),Z917,Z917⟩,⟨Z1871,(R Z5129 u86 86),Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R Z5823 u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3775,(R Z7783 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4061 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,(R Z4814 u78 78),Z1182,Z1182⟩,⟨Z2077,Z5293,Z2077,Z2077⟩,⟨(R u121 Z2940 121),Z6740,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,Z4246,Z387,Z387⟩,⟨Z1450,(R Z4914 u86 86),Z1450,Z1450⟩,⟨(R (R Z2320 u46 46) u61 61),Z5528,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,(R (R Z7127 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z669,Z4520,Z669,Z669⟩,⟨Z1729,Z5023,Z1729,Z1729⟩,⟨Z2667,Z5721,Z2667,Z2667⟩,⟨Z3582,(R Z7584 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z980 4),Z4674,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1948 u46 46),(R Z5159 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),Z5847,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z4734 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z5211 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z6208,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4122 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4856 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u47 Z2194 47),(R Z5447 u91 91),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3001 57),(R Z6852 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z514,(R Z4359 u91 91),Z514,Z514⟩,⟨Z1509,(R Z4955 u91 91),Z1509,Z1509⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z5561 u109 109),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3412,Z7248,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z736 80),(R Z4567 u106 106),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1803,Z5051,Z1803,Z1803⟩,⟨Z2705,(R (R Z5765 u106 106) u109 109),Z2705,Z2705⟩,⟨Z3647,(R Z7674 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3895 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1098,Z1098⟩,⟨(R Z2028 u111 111),Z5233,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2901,Z6500,Z2901,Z2901⟩⟩,⟨⟨Z306,(R Z4162 u86 86),Z306,Z306⟩,⟨(R u90 Z1338 90),(R (R Z4877 u78 78) u109 109),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2240 u111 111),(R (R Z5473 u91 91) u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3075 u64 64),(R Z6928 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4397,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1574 u32 32),Z4973,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5663 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,(R Z7349 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z817 1),Z4594,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),(R (R Z5096 u86 86) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R Z5794 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3727,Z7746,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4016 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1162,(R (R Z4799 u78 78) u91 91),Z1162,Z1162⟩,⟨Z2059,(R Z5277 u109 109),Z2059,Z2059⟩,⟨(R u57 Z2927 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4212,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1417 u26 26) u32 32),(R Z4896 u78 78),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2278,(R Z5491 u91 91),Z2278,Z2278⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7018 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z4482 u109 109),Z620,Z620⟩,⟨Z1659,Z5006,Z1659,Z1659⟩,⟨Z2635,Z5690,Z2635,Z2635⟩,⟨Z3538,(R (R Z7511 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z942,(R Z4639 u109 109),Z942,Z942⟩,⟨(R u53 Z1881 53),(R Z5135 u86 86),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2748 117),(R Z5828 u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3782,(R (R Z7796 u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4080,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1189,(R Z4819 u78 78),Z1189,Z1189⟩,⟨Z2081,Z5299,Z2081,Z2081⟩,⟨(R u121 Z2944 121),Z6766,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4326 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z4919 u86 86),Z1461,Z1461⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5536,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3337,(R (R Z7151 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z677 u46 46),Z4526,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1744,(R Z5029 u109 109),Z1744,Z1744⟩,⟨Z2677,(R Z5728 u109 109),Z2677,Z2677⟩,⟨Z3589,(R (R Z7596 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z987 4),Z4681,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,(R (R Z5165 u86 86) u109 109),Z1952,Z1952⟩,⟨(R u117 Z2780 117),Z5860,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R Z4740 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1986 47),(R Z5215 u91 91),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2844 117),Z6260,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z237,(R Z4133 u86 86),Z237,Z237⟩,⟨(R u90 Z1315 90),(R (R Z4862 u78 78) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2213,(R Z5455 u91 91),Z2213,Z2213⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z6870 u46 46),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z519,Z4374,Z519,Z519⟩,⟨(R u96 Z1530 96),(R Z4959 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2459 47),Z5566,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3418,(R Z7274 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z745,(R Z4572 u106 106),Z745,Z745⟩,⟨Z1814,(R Z5059 u86 86),Z1814,Z1814⟩,⟨Z2710,(R Z5771 u106 106),Z2710,Z2710⟩,⟨Z3677,(R (R Z7687 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3966,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R (R Z4762 u78 78) u86 86),Z1129,Z1129⟩,⟨Z2033,Z5256,Z2033,Z2033⟩,⟨Z2908,(R (R Z6532 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z317,(R Z4169 u86 86),Z317,Z317⟩,⟨Z1343,(R (R Z4881 u78 78) u109 109),Z1343,Z1343⟩,⟨Z2245,(R Z5477 u91 91),Z2245,Z2245⟩,⟨Z3094,(R Z6967 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z581 68),Z4406,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1593,Z4977,Z1593,Z1593⟩,⟨Z2583,(R Z5668 u106 106),Z2583,Z2583⟩,⟨Z3488,(R (R Z7361 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z859,Z4606,Z859,Z859⟩,⟨(R u68 Z1853 68),(R (R Z5107 u86 86) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z5809,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3735,(R (R Z7758 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4025 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1172,(R (R Z4804 u78 78) u91 91),Z1172,Z1172⟩,⟨Z2065,Z5282,Z2065,Z2065⟩,⟨(R u121 Z2931 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4222 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z4904 u86 86),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R Z2290 u106 106),(R Z5500 u91 91),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3205 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4490,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5012 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,(R Z5708 u106 106),Z2648,Z2648⟩,⟨Z3545,(R (R Z7530 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z966,Z4650,Z966,Z966⟩,⟨(R u117 Z1907 117),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z5833 u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3787,(R (R Z7822 u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4088,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R Z4824 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2093 57),(R Z5419 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),Z4926,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u47 Z2402 47),(R (R Z5543 u106 106) u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3353,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z717,Z4543,Z717,Z717⟩,⟨(R Z1762 u106 106),(R Z5033 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,Z5734,Z2681,Z2681⟩,⟨Z3595,Z7618,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1002 68),Z4686,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,(R (R Z5170 u86 86) u109 109),Z1962,Z1962⟩,⟨(R u117 Z2785 117),(R Z6016 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z4710,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,(R Z5178 u86 86),Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z6076,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4097,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R Z4844 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2151,(R Z5425 u91 91),Z2151,Z2151⟩,⟨(R u121 Z2973 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z436,(R Z4342 u91 91),Z436,Z436⟩,⟨Z1495,Z4931,Z1495,Z1495⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z5551 u109 109),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩,⟨⟨Z722,(R (R Z4557 u106 106) u109 109),Z722,Z722⟩,⟨Z1787,Z5039,Z1787,Z1787⟩,⟨Z2695,(R (R Z5753 u106 106) u109 109),Z2695,Z2695⟩,⟨Z3620,Z7644,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R Z4745 u78 78),Z1082,Z1082⟩,⟨Z2009,(R Z5220 u91 91),Z2009,Z2009⟩,⟨Z2878,(R (R Z6446 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4149 u86 86) u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u90 Z1329 90),(R (R Z4868 u78 78) u109 109),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2225,(R (R Z5464 u91 91) u106 106),Z2225,Z2225⟩,⟨(R u121 Z3028 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4386,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1565,(R Z4964 u91 91),Z1565,Z1565⟩,⟨(R u80 Z2498 80),Z5572,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3427,(R (R Z7292 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z793 80),(R Z4579 u106 106),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R u4 Z1825 4),(R Z5069 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2717,(R Z5783 u106 106),Z2717,Z2717⟩,⟨Z3696,(R Z7719 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3990 u78 78) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,(R Z4773 u78 78),Z1151,Z1151⟩,⟨Z2046,Z5266,Z2046,Z2046⟩,⟨(R u57 Z2916 57),(R (R Z6600 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z329,(R Z4181 u86 86),Z329,Z329⟩,⟨Z1358,(R Z4887 u78 78),Z1358,Z1358⟩,⟨Z2259,(R (R Z5483 u91 91) u109 109),Z2259,Z2259⟩,⟨Z3102,(R (R Z6981 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),Z4413,(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z4995,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2607,Z5678,Z2607,Z2607⟩,⟨Z3501,(R Z7384 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u90 Z899 90),(R Z4622 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1862 68),(R Z5112 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R Z5819 u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3756,(R (R Z7768 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4050 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R (R Z4809 u78 78) u91 91),Z1179,Z1179⟩,⟨Z2072,(R Z5288 u109 109),Z2072,Z2072⟩,⟨(R u121 Z2936 121),Z6722,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),Z4241,(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R u96 Z1439 96),(R (R Z4911 u86 86) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 Z2308 47),(R Z5524 u109 109),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7098,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z657,Z4506,Z657,Z657⟩,⟨Z1718,(R Z5019 u106 106),Z1718,Z1718⟩,⟨Z2663,Z5718,Z2663,Z2663⟩,⟨Z3575,(R Z7574 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z973 4),Z4663,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R (R Z5155 u86 86) u106 106),Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z5843,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1018,Z4722,Z1018,Z1018⟩,⟨Z1974,(R Z5190 u86 86),Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z6184,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4110,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1253 57),(R Z4852 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2161 u46 46),(R (R Z5444 u91 91) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z6844 u46 46),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4350 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1499,Z4935,Z1499,Z1499⟩,⟨(R u47 Z2414 47),Z5557,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3385,Z7238,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z732 80),(R Z4564 u106 106),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1796,Z5045,Z1796,Z1796⟩,⟨Z2701,(R (R Z5762 u106 106) u109 109),Z2701,Z2701⟩,⟨Z3642,(R (R Z7659 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z1090,(R Z4749 u78 78),Z1090,Z1090⟩,⟨(R Z2025 u111 111),Z5229,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2891,(R Z6480 u46 46),Z2891,Z2891⟩⟩,⟨⟨Z281,(R (R Z4157 u86 86) u109 109),Z281,Z281⟩,⟨(R u90 Z1335 90),(R Z4873 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2237 u111 111),(R (R Z5469 u91 91) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3072,(R (R Z6900 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z555 4),Z4393,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u63 Z1571 63),Z4970,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5584,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3443,Z7338,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4590 u109 109),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u4 Z1833 4),(R (R (R Z5092 u86 86) u91 91) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z5790 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3719,Z7735,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4008 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R Z4777 u78 78),Z1158,Z1158⟩,⟨Z2056,(R Z5273 u106 106),Z2056,Z2056⟩,⟨(R u57 Z2921 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4196 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1403,(R Z4892 u78 78),Z1403,Z1403⟩,⟨Z2274,(R Z5488 u91 91),Z2274,Z2274⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7005 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z603,(R Z4473 u106 106),Z603,Z603⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5003,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2613,(R Z5684 u109 109),Z2613,Z2613⟩,⟨Z3530,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z935,(R Z4634 u109 109),Z935,Z935⟩,⟨(R u53 Z1874 53),(R (R Z5130 u86 86) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z5824 u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3776,(R Z7787 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4062 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1183,(R (R Z4816 u78 78) u106 106),Z1183,Z1183⟩,⟨Z2078,Z5294,Z2078,Z2078⟩,⟨(R u121 Z2941 121),Z6751,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1453,(R Z4915 u86 86),Z1453,Z1453⟩,⟨Z2388,Z5530,Z2388,Z2388⟩,⟨Z3331,(R (R Z7136 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4521 u109 109),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1734,Z5025,Z1734,Z1734⟩,⟨Z2668,Z5723,Z2668,Z2668⟩,⟨Z3583,(R (R Z7587 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z982 4),Z4676,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1949 u46 46),(R Z5161 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),Z5848,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z4736 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1979 47),(R (R Z5212 u91 91) u106 106),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2833 117),Z6214,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4124 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4857 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u47 Z2196 47),(R Z5451 u91 91),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3002 57),(R (R Z6855 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z515,(R Z4361 u91 91),Z515,Z515⟩,⟨Z1510,(R (R Z4956 u91 91) u106 106),Z1510,Z1510⟩,⟨(R u63 (R u47 Z2420 47) 63),(R Z5562 u109 109),(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3413,(R Z7253 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z737 80),(R Z4568 u106 106),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1805,Z5052,Z1805,Z1805⟩,⟨Z2706,(R (R Z5766 u106 106) u109 109),Z2706,Z2706⟩,⟨Z3651,(R (R Z7677 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3915 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,(R (R Z4759 u78 78) u86 86),Z1099,Z1099⟩,⟨(R Z2029 u111 111),(R Z5248 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2904,Z6508,Z2904,Z2904⟩⟩,⟨⟨Z310,(R Z4164 u86 86),Z310,Z310⟩,⟨(R u90 Z1339 90),(R (R Z4878 u78 78) u109 109),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2241 u111 111),(R Z5474 u91 91),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3086,(R (R Z6931 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z574 68),Z4398,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1581 96),Z4974,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,(R (R Z5664 u106 106) u109 109),Z2576,Z2576⟩,⟨Z3454,(R (R Z7352 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z840 65),Z4595,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R (R Z5100 u86 86) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z5798,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3729,(R (R Z7747 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4017 u78 78) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1165,(R (R Z4801 u78 78) u91 91),Z1165,Z1165⟩,⟨Z2060,Z5278,Z2060,Z2060⟩,⟨(R u57 Z2928 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4214 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1418 u26 26),(R Z4898 u78 78),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2285,(R Z5492 u91 91),Z2285,Z2285⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7021 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4486,Z621,Z621⟩,⟨(R u1 Z1663 1),Z5008,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z5691,Z2639,Z2639⟩,⟨Z3539,(R Z7518 u46 46),Z3539,Z3539⟩⟩,⟨⟨Z950,(R Z4641 u109 109),Z950,Z950⟩,⟨(R u53 Z1885 53),(R Z5139 u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),(R Z5829 u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3783,(R Z7799 u46 46),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4082 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1192,(R Z4820 u78 78),Z1192,Z1192⟩,⟨Z2082,Z5300,Z2082,Z2082⟩,⟨(R u121 Z2945 121),Z6767,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4328 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R Z4922 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5538,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3339,(R Z7159 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4528,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1750,(R Z5030 u109 109),Z1750,Z1750⟩,⟨Z2678,(R Z5729 u109 109),Z2678,Z2678⟩,⟨Z3591,Z7600,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z989 4),Z4682,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,(R (R Z5166 u86 86) u109 109),Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z5863,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R (R Z4741 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,(R Z5216 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2845 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z248,(R Z4134 u86 86),Z248,Z248⟩,⟨(R u90 Z1317 90),(R (R Z4863 u78 78) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2217,(R (R Z5456 u91 91) u109 109),Z2217,Z2217⟩,⟨(R u63 (R u57 Z3012 57) 63),(R (R Z6873 u64 64) u128 128),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨Z526,Z4376,Z526,Z526⟩,⟨(R u90 Z1533 90),(R Z4960 u91 91),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5567,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3420,(R Z7279 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R Z757 u111 111),(R Z4573 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1815,(R (R Z5063 u86 86) u106 106),Z1815,Z1815⟩,⟨Z2713,(R Z5772 u106 106),Z2713,Z2713⟩,⟨Z3689,Z7688,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3975 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R Z4763 u78 78) u86 86),Z1134,Z1134⟩,⟨Z2038,Z5259,Z2038,Z2038⟩,⟨(R Z2909 u128 128),(R Z6556 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z322,(R Z4170 u86 86),Z322,Z322⟩,⟨Z1346,(R Z4883 u78 78),Z1346,Z1346⟩,⟨Z2248,(R Z5478 u91 91),Z2248,Z2248⟩,⟨Z3098,(R (R Z6970 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),Z4408,(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R (R Z1605 u91 91) u127 127),Z4991,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2585,(R Z5669 u106 106),Z2585,Z2585⟩,⟨Z3491,(R Z7366 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z864,Z4611,Z864,Z864⟩,⟨(R u68 Z1854 68),(R Z5108 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z5811,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3737,(R Z7759 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4029 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1174,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1174,Z1174⟩,⟨Z2066,Z5283,Z2066,Z2066⟩,⟨(R u121 Z2932 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4224 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z4906 u86 86) u91 91),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R Z2291 u106 106),(R Z5503 u91 91),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3206 u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4494,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1698 65),(R (R Z5013 u106 106) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R (R Z5709 u106 106) u109 109),Z2649,Z2649⟩,⟨Z3546,(R (R Z7538 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R Z967 u91 91),Z4652,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z5150 u86 86) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R Z5835 u109 109),Z2753,Z2753⟩,⟨Z3789,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4089 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1213 96),(R Z4838 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),(R (R Z5421 u91 91) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),Z6809,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4336 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),(R Z4927 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u47 Z2403 47),(R Z5544 u106 106),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3355,(R Z7184 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u47 Z718 47),Z4544,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R Z1763 u106 106),(R Z5034 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2684,Z5735,Z2684,Z2684⟩,⟨Z3596,(R Z7619 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1004 68),Z4688,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z5172 u86 86),Z1963,Z1963⟩,⟨(R u117 Z2787 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),Z4712,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,(R Z5179 u86 86),Z1971,Z1971⟩,⟨(R u53 Z2810 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4101,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1231 u86 86),(R Z4846 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2157 u46 46),(R Z5427 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2974 121),(R Z6835 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z440,(R Z4344 u91 91),Z440,Z440⟩,⟨Z1496,Z4932,Z1496,Z1496⟩,⟨(R u63 (R u47 Z2409 47) 63),Z5552,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3376,(R Z7223 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4558 u106 106) u109 109),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1789,Z5040,Z1789,Z1789⟩,⟨Z2697,(R Z5754 u106 106),Z2697,Z2697⟩,⟨Z3633,(R Z7648 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1084,(R Z4746 u78 78),Z1084,Z1084⟩,⟨Z2010,(R Z5225 u106 106),Z2010,Z2010⟩,⟨(R Z2880 u64 64),(R (R Z6448 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4150 u86 86) u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u90 Z1330 90),(R Z4869 u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2230,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R (R Z6883 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4389 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u63 Z1566 63),Z4967,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5574,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3428,(R (R Z7319 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4582 u106 106),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u4 Z1827 4),(R Z5070 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2718,(R Z5784 u106 106),Z2718,Z2718⟩,⟨Z3707,(R (R Z7726 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3992 u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,(R (R Z4774 u78 78) u106 106),Z1153,Z1153⟩,⟨Z2052,(R (R Z5269 u106 106) u109 109),Z2052,Z2052⟩,⟨(R u57 Z2917 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z332,(R Z4182 u86 86),Z332,Z332⟩,⟨Z1363,(R Z4889 u78 78),Z1363,Z1363⟩,⟨Z2264,(R (R Z5484 u91 91) u109 109),Z2264,Z2264⟩,⟨(R Z3103 u128 128),(R (R Z6991 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4414,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z4999,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2608,(R Z5680 u109 109),Z2608,Z2608⟩,⟨Z3503,(R (R Z7387 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u90 Z905 90),(R Z4625 u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1863 68),(R Z5113 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R Z5820 u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3762,(R Z7772 u46 46),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4053,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,(R (R Z4810 u78 78) u91 91),Z1180,Z1180⟩,⟨Z2073,(R Z5289 u109 109),Z2073,Z2073⟩,⟨(R u121 Z2937 121),(R Z6727 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),Z4242,(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1447,(R Z4912 u86 86),Z1447,Z1447⟩,⟨(R u47 Z2310 47),Z5525,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7106 u64 64) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z658,Z4508,Z658,Z658⟩,⟨Z1724,(R Z5021 u109 109),Z1724,Z1724⟩,⟨Z2665,Z5719,Z2665,Z2665⟩,⟨Z3579,(R (R Z7577 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z976 4),Z4666,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1945 u46 46),(R (R Z5157 u86 86) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),Z5844,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z4724,Z1023,Z1023⟩,⟨Z1975,(R Z5208 u91 91),Z1975,Z1975⟩,⟨(R u63 (R u53 Z2820 53) 63),Z6188,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u65 Z213 65),Z4113,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1254 57),(R Z4854 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z5445 u91 91),Z2189,Z2189⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6846,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4354 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1500,(R Z4952 u91 91),Z1500,Z1500⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z5559 u109 109),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3386,(R Z7244 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z733 80),(R Z4565 u106 106),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1799,Z5048,Z1799,Z1799⟩,⟨Z2703,(R (R Z5763 u106 106) u109 109),Z2703,Z2703⟩,⟨Z3644,(R (R Z7666 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3885,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1091,(R (R (R Z4753 u78 78) u86 86) u91 91),Z1091,Z1091⟩,⟨Z2026,Z5231,Z2026,Z2026⟩,⟨Z2895,(R (R Z6490 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z302,(R (R Z4158 u86 86) u109 109),Z302,Z302⟩,⟨(R u90 Z1336 90),(R Z4874 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2238 u111 111),(R (R Z5470 u91 91) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3073 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4394,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u63 Z1572 63),(R Z4971 u109 109),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5653 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3445,(R Z7339 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z811,(R Z4591 u109 109),Z811,Z811⟩,⟨(R u4 Z1834 4),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z5792 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3725,(R Z7737 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4009 u78 78) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1160,(R Z4778 u78 78),Z1160,Z1160⟩,⟨Z2057,(R Z5274 u106 106),Z2057,Z2057⟩,⟨(R u57 Z2922 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4198,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1404,(R Z4894 u78 78),Z1404,Z1404⟩,⟨Z2275,(R Z5489 u91 91),Z2275,Z2275⟩,⟨Z3158,(R (R Z7008 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z609,(R Z4474 u106 106),Z609,Z609⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5004 u109 109),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2623,(R Z5685 u109 109),Z2623,Z2623⟩,⟨Z3531,(R (R Z7397 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z938,(R Z4637 u109 109),Z938,Z938⟩,⟨(R u53 Z1877 53),(R Z5131 u86 86),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2745 117),(R Z5825 u109 109),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3778,(R (R Z7790 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4064 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1185,(R Z4817 u78 78),Z1185,Z1185⟩,⟨Z2079,Z5295,Z2079,Z2079⟩,⟨(R u121 Z2942 121),(R Z6760 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1455,(R Z4917 u86 86),Z1455,Z1455⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5534 u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3333,(R Z7141 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4522 u109 109),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1736,Z5026,Z1736,Z1736⟩,⟨Z2671,(R Z5725 u109 109),Z2671,Z2671⟩,⟨Z3585,Z7588,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z984 4),Z4677,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1950 u46 46),(R Z5162 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2762 53),Z5850,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R Z4737 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1982 47),(R Z5213 u91 91),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2835 117),(R Z6220 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z225,(R (R Z4129 u86 86) u91 91),Z225,Z225⟩,⟨(R u121 Z1279 121),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z5452 u91 91),Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z6861,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,(R Z4362 u91 91),Z517,Z517⟩,⟨Z1520,(R Z4957 u91 91),Z1520,Z1520⟩,⟨(R u63 (R u47 Z2421 47) 63),(R Z5563 u109 109),(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3415,(R (R Z7256 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z739 80),(R Z4569 u106 106),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1808,Z5054,Z1808,Z1808⟩,⟨Z2707,(R Z5768 u106 106),Z2707,Z2707⟩,⟨Z3674,(R (R Z7681 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3942 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1100,Z1100⟩,⟨Z2030,Z5249,Z2030,Z2030⟩,⟨(R Z2906 u128 128),(R Z6520 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z315,(R Z4165 u86 86),Z315,Z315⟩,⟨(R u90 Z1340 90),(R (R Z4879 u78 78) u109 109),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2242,(R Z5475 u91 91),Z2242,Z2242⟩,⟨Z3088,(R (R Z6958 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),Z4400,(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u96 Z1582 96),Z4975,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2581,(R Z5666 u106 106),Z2581,Z2581⟩,⟨Z3456,Z7357,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),Z4600,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R Z5104 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z5799,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3732,(R Z7750 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4020 u78 78) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1166,(R (R Z4802 u78 78) u91 91),Z1166,Z1166⟩,⟨Z2061,Z5279,Z2061,Z2061⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6688 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z361 68),Z4220,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),(R Z4899 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2287,(R Z5494 u91 91),Z2287,Z2287⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7023 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z637,Z4488,Z637,Z637⟩,⟨(R u65 Z1689 65),Z5009,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z5702,Z2645,Z2645⟩,⟨Z3540,(R (R Z7521 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z956,(R Z4642 u109 109),Z956,Z956⟩,⟨(R u117 Z1900 117),(R Z5142 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R Z5830 u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3784,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4085,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1198,(R Z4822 u78 78),Z1198,Z1198⟩,⟨(R u57 Z2086 57),Z5305,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4330 u91 91) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),Z4923,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5539,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3341,(R Z7163 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z705,Z4532,Z705,Z705⟩,⟨(R Z1760 u106 106),(R Z5031 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2679,(R Z5730 u109 109),Z2679,Z2679⟩,⟨Z3593,(R Z7601 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z990 4),Z4683,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,(R (R Z5168 u86 86) u109 109),Z1959,Z1959⟩,⟨(R u117 Z2782 117),Z5866,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R Z4742 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1995 47),(R Z5217 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2848 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z249,(R Z4141 u86 86),Z249,Z249⟩,⟨(R u90 Z1319 90),(R (R Z4864 u78 78) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2219,(R Z5457 u91 91),Z2219,Z2219⟩,⟨(R u57 Z3014 57),(R Z6874 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z532,Z4378,Z532,Z532⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z4961 u91 91),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2491,Z5568,Z2491,Z2491⟩,⟨Z3422,(R (R Z7282 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4574 u106 106),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1817,(R (R Z5065 u86 86) u109 109),Z1817,Z1817⟩,⟨Z2714,(R Z5776 u106 106),Z2714,Z2714⟩,⟨Z3691,(R Z7693 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3976 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R (R Z4764 u78 78) u86 86),Z1135,Z1135⟩,⟨Z2041,(R Z5260 u109 109),Z2041,Z2041⟩,⟨(R Z2910 u128 128),(R (R Z6568 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z323,(R Z4174 u86 86),Z323,Z323⟩,⟨Z1347,(R Z4884 u78 78),Z1347,Z1347⟩,⟨Z2254,(R Z5479 u91 91),Z2254,Z2254⟩,⟨(R Z3099 u128 128),Z6972,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4409,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1634 96),(R Z4992 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2598,(R Z5670 u106 106),Z2598,Z2598⟩,⟨Z3493,(R (R Z7369 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z871,Z4613,Z871,Z871⟩,⟨(R u68 Z1857 68),(R Z5109 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z5812,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3738,(R (R Z7762 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4037 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1176,(R (R Z4806 u78 78) u91 91),Z1176,Z1176⟩,⟨Z2067,(R Z5285 u109 109),Z2067,Z2067⟩,⟨(R u121 Z2933 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),Z4228,(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z4907 u86 86),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2292 u106 106),(R Z5506 u91 91),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3207 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4497,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5014 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z5710 u106 106),Z2659,Z2659⟩,⟨Z3548,(R (R Z7556 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R Z968 u91 91),Z4656,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1913 117),(R (R Z5151 u86 86) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z5838,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3792,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4090 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R (R Z4839 u78 78) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),(R Z5422 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R Z6814 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4337 u91 91) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z4928,Z1476,Z1476⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z5545 u106 106),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3357,(R (R Z7187 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z719,Z4546,Z719,Z719⟩,⟨(R Z1764 u106 106),Z5036,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2691,Z5736,Z2691,Z2691⟩,⟨Z3610,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3610,Z3610⟩⟩,⟨⟨(R u68 Z1006 68),Z4701,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,(R Z5174 u86 86),Z1965,Z1965⟩,⟨Z2806,(R (R Z6028 u64 64) u128 128),Z2806,Z2806⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28253 ok28253)
