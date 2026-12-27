import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27931 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 3959808043) (lf 1135039056553410672) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 1144016568389894202) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 1153012774004375572) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1384593) (lf 16912523388) (lf 1384593) (lf 1384593)) (node (lf 101716973625493) (lf 119860458373196) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 9298239996915272777818) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001657) (lf 6936804522011184791584) (lf 17249001657) (lf 17249001657))) (node (node (lf 10403111059) (lf 963869285364187188) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 1144014369366392876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025162959) (lf 846766896543399972) (lf 123710025162959) (lf 123710025162959)) (node (lf 3383707) (lf 1153030368069730352) (lf 3383707) (lf 3383707))) (node (node (lf 12684894357) (lf 113255335444485) (lf 12684894357) (lf 12684894357)) (node (lf 918844288368394372) (lf 7600896326860307644468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1974501) (lf 140754334449752) (lf 1974501) (lf 1974501)) (lf 3227961))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 34637904994319) (lf 16107044908) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 1135019264605585484) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 1153030366190682132) (lf 2023669) (lf 2023669))) (node (node (lf 13624254603) (lf 113258757996588) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091763) (lf 14630469716) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509769) (lf 846753702403866636) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 972865486348484640) (lf 1024123) (lf 1024123))) (node (node (lf 10256777027746147745798) (lf 927841587856785462) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 138551150198964) (lf 138546787287084) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510338081) (lf 1022421580829409328) (lf 6510338081) (lf 6510338081)) (node (lf 3260687) (lf 1153025970828460092) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 119855827861588) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 9298122882434240004148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 1153022669072302092) (lf 1941707) (lf 1941707)) (lf 3260741))) (node (node (node (lf 1351813) (lf 9060384773) (lf 1351813) (lf 1351813)) (node (lf 131953274978448) (lf 113261777895476) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107619411) (lf 1135020364117213262) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 828744800177422358) (lf 2007157) (lf 2007157))) (node (node (lf 9961448974183116652550) (lf 138547525812268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076626847213796245654) (lf 131956025983066) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868826) (lf 846758100450377748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2089087) (lf 1153025969217847332) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 918836587625283642) (lf 5972893717) (lf 5972893717)) (node (lf 17047216314) (lf 1144013269854748718) (lf 17047216314) (lf 17047216314)) (node (lf 140752589668512) (lf 1022421581634715708) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178785) (lf 999917870841004112) (lf 3178785) (lf 3178785))) (node (node (lf 1026919682161262724) (lf 1026938371845161046) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107537483) (lf 8264979114614571089974) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 720654011073822734) (lf 8389501029) (lf 8389501029)) (lf 3490133))) (node (node (node (lf 335889) (lf 13691314252) (lf 335889) (lf 335889)) (node (lf 6863008549520194945170) (lf 138550679928886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 1135032458745249876) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 1153018271965249562) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 125353251864622) (lf 5436219409) (lf 5436219409)) (node (lf 32439015923739) (lf 139654889193596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 846761398985261082) (lf 1826911) (lf 1826911)) (node (lf 141304359002353) (lf 8191183127821809025072) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1270064574753816586) (lf 963882476215304197) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4765294659) (lf 1026940568519524398) (lf 4765294659) (lf 4765294659)) (node (lf 15906676901) (lf 124807723745348) (lf 15906676901) (lf 15906676901)) (lf 3375405)) (node (node (lf 3825541159) (lf 1144037459715145824) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 9371981917422762115126) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 140747018469390) (lf 7584211023) (lf 7584211023)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3441009) (lf 548871) (lf 548871)) (node (lf 26941055131661) (lf 1144052852877934716) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523106831) (lf 8855419042361449857082) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248952497) (lf 7231916391796985692180) (lf 17248952497) (lf 17248952497))) (node (node (lf 1646761) (lf 17046741118) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759972) (lf 131955086458956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 9298194964217533874272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105589) (lf 1153022670414479392) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 1026919680013271092) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 1026922976333217836) (lf 8389107771) (lf 8389107771)) (node (lf 140202699612375) (lf 140754334023716) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 1153043562209460272) (lf 3260681) (lf 3260681))) (node (node (lf 87971266199692) (lf 981897977524863054) (lf 87971266199692) (lf 87971266199692)) (node (lf 1026932878649892996) (lf 9371783757939645825076) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1974441) (lf 639588118269378572) (lf 1974441) (lf 1974441)) (lf 3440955))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 13690830894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412305) (lf 9298140910026889052236) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007219) (lf 6493974572352735019030) (lf 2007219) (lf 2007219))) (node (node (lf 11476885643) (lf 117653515894789) (lf 11476885643) (lf 11476885643)) (node (lf 135802505339063) (lf 16107044948) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 140752723214348) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 1153040262600785952) (lf 2072827) (lf 2072827))) (node (node (lf 819738705199775878) (lf 1008906381149601846) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341883) (lf 1135026961187029036) (lf 8523341883) (lf 8523341883)) (node (lf 6510288977) (lf 1022435874480783408) (lf 6510288977) (lf 6510288977)) (node (lf 3227925) (lf 140750105477180) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 126452897726548) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 9371927873127721943092) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 1153029266142167052) (lf 1958091) (lf 1958091)) (lf 3211591))) (node (node (node (lf 188423) (lf 1105964) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1080981565829988436) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 1153025968278323222) (lf 7852564565) (lf 7852564565))) (node (node (lf 927820697673220230) (lf 98964972404782) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825655861) (lf 126458870415456) (lf 3825655861) (lf 3825655861)) (node (lf 6510305365) (lf 1022435872601735188) (lf 6510305365) (lf 6510305365)) (node (lf 14093884496544365527102) (lf 1153018272770555942) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10268893333) (lf 1026922978548154426) (lf 10268893333) (lf 10268893333)) (node (lf 4228358177) (lf 1135009369000722478) (lf 4228358177) (lf 4228358177)) (node (lf 811075) (lf 1022425979681292348) (lf 811075) (lf 811075)) (lf 3326241)) (node (node (lf 88858040197222780681601030) (lf 1144031962157006934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 7896134305132256542774) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 747675608838094862) (lf 8389500973) (lf 8389500973)) (lf 3178841))) (node (node (node (lf 598057) (lf 14362402902) (lf 598057) (lf 598057)) (node (lf 31339638464533) (lf 12482936890) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1135039055815114836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 1153029267081691162) (lf 2089207) (lf 2089207))) (node (node (lf 10805715085) (lf 138547391594542) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 119852807602220) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001999) (lf 1022418281220735008) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304358904033) (lf 7305757426680649449520) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14698111123) (lf 981896874993221639) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 1144037459110920238) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 140754334285892) (lf 1892455) (lf 1892455)) (lf 3506477)) (node (node (lf 11342766245) (lf 1080989263955099748) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 918836584202731578) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 5903633724897170210836) (lf 7449927727) (lf 7449927727)) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 33538124849165) (lf 13690830892) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439695047) (lf 9298185936127558189114) (lf 122609439695047) (lf 122609439695047)) (node (lf 958547) (lf 7010591491709087449108) (lf 958547) (lf 958547))) (node (node (lf 1812045835) (lf 98964972404780) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424645268) (lf 117661569302606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 9372081019704308629600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007225) (lf 1153024869437767712) (lf 2007225) (lf 2007225))) (node (node (lf 10182981044251920580612) (lf 1080962875676033076) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094074925) (lf 981896874993221676) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926708973774) (lf 1022421580158320678) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195149) (lf 1153024871048380472) (lf 3195149) (lf 3195149))) (node (node (lf 103364831641740) (lf 1035941173053407310) (lf 103364831641740) (lf 103364831641740)) (node (lf 98531217785703672605851654) (lf 8855355988668131672116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 1153003977374351372) (lf 909411) (lf 909411)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703087) (lf 14630469678) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023603) (lf 1153011674626949142) (lf 2023603) (lf 2023603))) (node (node (lf 9887652990688889487364) (lf 123154362794028) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015642841255) (lf 123159664394326) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087579) (lf 1022421578547707918) (lf 6376087579) (lf 6376087579)) (node (lf 2072701) (lf 7010555471708161441828) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 1035927978913873974) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576148527) (lf 1135030259721961516) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738332016672) (lf 140754334122032) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211543) (lf 1153030369009254462) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 138547391594580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 9371972909123995729972) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 1153043559793541132) (lf 2056395) (lf 2056395)) (lf 3342663))) (node (node (node (lf 1237127) (lf 12080021509) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 102266795671606) (lf 12550840499) (lf 12550840499)) (node (lf 5973385237) (lf 1080983764853276756) (lf 5973385237) (lf 5973385237)) (node (lf 2007269) (lf 8191246163922941165590) (lf 2007269) (lf 2007269))) (node (node (lf 2214731791) (lf 102263507337262) (lf 2214731791) (lf 2214731791)) (node (lf 11511025036863824265240) (lf 131956697071716) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389353557) (lf 1022420479572934678) (lf 8389353557) (lf 8389353557)) (node (lf 140204310257855) (lf 1153024869840420902) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805780629) (lf 1080966174210916410) (lf 10805780629) (lf 10805780629)) (node (lf 4094107697) (lf 1080976068271767598) (lf 4094107697) (lf 4094107697)) (node (lf 1859779) (lf 1022435875286089788) (lf 1859779) (lf 1859779)) (lf 3260709)) (node (node (lf 819747502366670982) (lf 1080983764853276677) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893198019) (lf 1144014369366638646) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 8191147080333092323342) (lf 16175177933) (lf 16175177933)) (lf 3293529))) (node (node (node (lf 1253511) (lf 15301927012) (lf 1253511) (lf 1253511)) (node (lf 93091568025198314593222676) (lf 125356808634426) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 8412724223781565628506) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 1153011675298037792) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 819754097153851444) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 837768490630152236) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 1022424878290599968) (lf 69825364451415) (lf 69825364451415)) (node (lf 17248952545) (lf 855780691592855600) (lf 17248952545) (lf 17248952545))) (node (node (lf 981886983751221386) (lf 1026932874287022156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 1135039055815114798) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 140752723689542) (lf 16577781927) (lf 16577781927)) (lf 3457327)) (node (node (lf 11879653541) (lf 1144039658604183652) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 8855355991966666555450) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 1153006176934510612) (lf 17114734831) (lf 17114734831)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 14630469676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 999912930287337614) (lf 981896874993287244) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 974899) (lf 7969840197942238478356) (lf 974899) (lf 974899))) (node (node (lf 2885804043) (lf 102263641554988) (lf 2885804043) (lf 2885804043)) (node (lf 31339772698647) (lf 131955220676686) (lf 31339772698647) (lf 31339772698647)) (node (lf 103971162662587912732344344) (lf 138001326563388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248755897) (lf 882793493264105504) (lf 17248755897) (lf 17248755897))) (node (node (lf 12147957909) (lf 1144013270459334708) (lf 12147957909) (lf 12147957909)) (node (lf 12685107381) (lf 117653516222508) (lf 12685107381) (lf 12685107381)) (node (lf 1144036915530088654) (lf 140754334040102) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326221) (lf 140749837041720) (lf 3326221) (lf 3326221))) (node (node (lf 15100813457) (lf 117653516222469) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 1080962874132299828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 6936768482219049484300) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3547567))) (node (node (node (lf 303109) (lf 1105925) (lf 303109) (lf 303109)) (node (lf 16107577512) (lf 16912449582) (lf 16107577512) (lf 16107577512)) (node (lf 101553901350691461164236816) (lf 8855464088253328293964) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 6936768487716607623190) (lf 1859795) (lf 1859795))) (node (node (lf 13758472331) (lf 131948911886341) (lf 13758472331) (lf 13758472331)) (node (lf 135801968320663) (lf 139652339056726) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825607806998102042) (lf 140754333843470) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345131196) (lf 7010591500505180471332) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825410071) (lf 1135007170716205110) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866551) (lf 1135039055815114796) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441441) (lf 1022424879901212728) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162395) (lf 999907975236288582) (lf 3162395) (lf 3162395))) (node (node (lf 125906229436579) (lf 139646903238740) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646789) (lf 9372080995515052818484) (lf 1646789) (lf 1646789)) (node (lf 7584194661) (lf 8191029986742780477454) (lf 7584194661) (lf 7584194661)) (lf 3244369))) (node (node (node (lf 335879) (lf 12482723845) (lf 335879) (lf 335879)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (node (lf 7852433429) (lf 1080987063388209236) (lf 7852433429) (lf 7852433429)) (node (lf 16443547829) (lf 720660608143589402) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473613) (lf 8926167086) (lf 3288473613) (lf 3288473613)) (node (lf 12416639129) (lf 138553901154406) (lf 12416639129) (lf 12416639129)) (node (lf 8389402701) (lf 1022439171270885398) (lf 8389402701) (lf 8389402701)) (node (lf 9445881521099733975230) (lf 140748629082150) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14563942553) (lf 927853682484691020) (lf 14563942553) (lf 14563942553)) (node (lf 1441185969646010416) (lf 131948912214062) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 13134604257418382426180) (lf 140754334220348) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227943)) (node (node (lf 1035927981061849222) (lf 1026943869403299936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504331) (lf 9371927874227233570870) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399366860) (lf 7010609502809062080526) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3342685))) (node (node (node (lf 1253509) (lf 16107044869) (lf 1253509) (lf 1253509)) (node (lf 103915996995733) (lf 139650460008506) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 9371954915616207143002) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 7010555469509138186272) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 918833289090400308) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 1080962874132037676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913288357932669026382) (lf 140754333990944) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3195139) (lf 7969876242132420296752) (lf 3195139) (lf 3195139))) (node (node (lf 10403094669) (lf 1135019265209892940) (lf 10403094669) (lf 10403094669)) (node (lf 97926681079912863791333380) (lf 7896026217641687826484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 17181728848) (lf 1892581) (lf 1892581)) (lf 3473719)) (node (node (lf 1450153) (lf 1135033558995271782) (lf 1450153) (lf 1450153)) (node (lf 1062962225558880396) (lf 8855364999165921312826) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 6493992585651732906004) (lf 17114718415) (lf 17114718415)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 12550758563) (lf 1144046255673950320) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784587) (lf 8265105217603160948794) (lf 52232238784587) (lf 52232238784587)) (node (lf 1657386792661942320) (lf 6789194534027151147028) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1646737) (lf 16912449543) (lf 1646737) (lf 1646737)) (node (lf 134702591025301) (lf 123158993305676) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 9372026973210245202010) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023641) (lf 7010591498306157215776) (lf 2023641) (lf 2023641))) (node (node (lf 12013723795) (lf 1008905281503756340) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 918836583665713196) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 1022420480512458788) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178761) (lf 999895880608383024) (lf 3178761) (lf 3178761))) (node (node (lf 12684894349) (lf 113258758045774) (lf 12684894349) (lf 12684894349)) (node (lf 8412634141899923931268) (lf 7896044232040197341236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876169) (lf 140752723886174) (lf 1876169) (lf 1876169)) (lf 3277113))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 16912449580) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 1144026463994544204) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056437) (lf 140747421122580) (lf 2056437) (lf 2056437))) (node (node (lf 10403045515) (lf 5637505029) (lf 10403045515) (lf 10403045515)) (node (lf 101717107957911) (lf 15033172052) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272279) (lf 1022420478901846028) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 999887084515360800) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 100064484294710) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 139646433132588) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1022424879364341808) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326223) (lf 7969876248729490063420) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 123154362794068) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 9371909858729212428340) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 7010609501709550452748) (lf 1941675) (lf 1941675)) (lf 3293509))) (node (node (node (lf 1613957) (lf 131950455947269) (lf 1613957) (lf 1613957)) (node (lf 1466419) (lf 12080283700) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1144027563506171982) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 1153022669743390742) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593089371192508422) (lf 139646432804869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076653869361651826838) (lf 138553095848026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 1022420479438716948) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14093884496544902529118) (lf 1153029267752779812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825475609) (lf 927843786880041018) (lf 3825475609) (lf 3825475609)) (node (lf 17047216310) (lf 981884780365135918) (lf 17047216310) (lf 17047216310)) (node (lf 140752589619360) (lf 882808887701962812) (lf 140752589619360) (lf 140752589619360)) (node (lf 3211553) (lf 140751984590928) (lf 3211553) (lf 3211553))) (node (node (lf 1026919682362613892) (lf 1080981565829988357) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302214723) (lf 9371783759039157452854) (lf 5302214723) (lf 5302214723)) (node (lf 7315693645) (lf 8191075022739054264334) (lf 7315693645) (lf 7315693645)) (lf 3408215))) (node (node (node (lf 598033) (lf 13825531982) (lf 598033) (lf 598033)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1144039658134208596) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1153022670011826202) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731956877) (lf 126452763508782) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 98959536537644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034775) (lf 1022424877887946778) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304359002337) (lf 1153022671488221232) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1270064576834265106) (lf 963882479503720524) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 13356277955) (lf 1080983764853276718) (lf 13356277955) (lf 13356277955)) (node (lf 16443547813) (lf 1022435875822960708) (lf 16443547813) (lf 16443547813)) (lf 3391789)) (node (node (lf 3288670245) (lf 1035953267547095140) (lf 3288670245) (lf 3288670245)) (node (lf 5167996941) (lf 9372026953419035902006) (lf 5167996941) (lf 5167996941)) (node (lf 7584210991) (lf 8191327224318187470862) (lf 7584210991) (lf 7584210991)) (lf 3342687)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 33538393350181) (lf 376876) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784527) (lf 9371927876426256826426) (lf 52232238784527) (lf 52232238784527)) (node (lf 1153054011731837104) (lf 792714903646765076) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7379454317793767374980) (lf 17046757502) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002857885867424759956) (lf 138552156323916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 9371981940512506298464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985305) (lf 7010609512704666730528) (lf 17248985305) (lf 17248985305))) (node (node (lf 7748434236364146507923) (lf 1035926879268028468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504365) (lf 1080966172666970156) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612367) (lf 1022418281623388198) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293449) (lf 7010609525898806263864) (lf 3293449) (lf 3293449))) (node (node (lf 103364831690900) (lf 1008919575289135182) (lf 103364831690900) (lf 103364831690900)) (node (lf 47834057990211) (lf 7600977391653600460852) (lf 47834057990211) (lf 47834057990211)) (node (lf 1080990369708572840) (lf 1152999579327774732) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3473723))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 13825065006) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 9371927886321861476428) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 6789122477532624715798) (lf 2056439) (lf 2056439))) (node (node (lf 13624369291) (lf 117656804573228) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 16912449620) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272217) (lf 140754333827084) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 1153043561135718432) (lf 2089211) (lf 2089211))) (node (node (lf 963853893275631750) (lf 1026920777309929477) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309039) (lf 1144034160575987756) (lf 4228309039) (lf 4228309039)) (node (lf 6510288929) (lf 140749300326448) (lf 6510288929) (lf 6510288929)) (node (lf 3277077) (lf 1153040264479834172) (lf 3277077) (lf 3277077))) (node (node (lf 29140078338083) (lf 131948912214021) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416069) (lf 8855446060660679245876) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 1153030365653811212) (lf 1958059) (lf 1958059)) (lf 3227975))) (node (node (node (lf 319495) (lf 376837) (lf 319495) (lf 319495)) (node (lf 3959840803) (lf 131953475846196) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 1135024762163740756) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 882787995705966614) (lf 7852564533) (lf 7852564533))) (node (node (lf 113259362508934) (lf 98965106622510) (lf 113259362508934) (lf 113259362508934)) (node (lf 31339772813353) (lf 131956428636256) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510305357) (lf 140752723279892) (lf 6510305357) (lf 6510305357)) (node (lf 115457101795695841518534718) (lf 7010591501604692099110) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780631) (lf 1035930177802911802) (lf 10805780631) (lf 10805780631)) (node (lf 4228325425) (lf 1144016568389681198) (lf 4228325425) (lf 4228325425)) (node (lf 811043) (lf 103360737443900) (lf 811043) (lf 811043)) (lf 3178789)) (node (node (lf 88859811120682653817520134) (lf 1008926172358901850) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 8043708257722201391158) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 1153012773601722382) (lf 7315497005) (lf 7315497005)) (lf 3211609))) (node (node (node (lf 79791760605869320014184452) (lf 14630838362) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538661720085) (lf 117660227125306) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 1144046255204073556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023655) (lf 1153030366593335322) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 138547525812270) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 123151745138732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 846764697520144416) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249050865) (lf 846773492338098224) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 1008918475777507404) (lf 12550627467) (lf 12550627467)) (node (lf 14161600707) (lf 1080989262411497518) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 124807857963078) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3522861)) (node (node (lf 11879653543) (lf 1135032459349426276) (lf 11879653543) (lf 11879653543)) (node (lf 5436448781) (lf 8043699252721969889338) (lf 5436448781) (lf 5436448781)) (node (lf 8523735119) (lf 6789077440436839301140) (lf 8523735119) (lf 8523735119)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 13825065004) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813078204559) (lf 9372080998813587701818) (lf 113813078204559) (lf 113813078204559)) (node (lf 958515) (lf 1153022669609173012) (lf 958515) (lf 958515))) (node (node (lf 2885787659) (lf 100064484048940) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 119860592590926) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9371981942711529554020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 855771895499833376) (lf 16443449529) (lf 16443449529))) (node (node (lf 83418980840614172431630340) (lf 1135006071070359604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107765) (lf 1008918473160097836) (lf 8389107765) (lf 8389107765)) (node (lf 1144037465621479638) (lf 1022424878693253158) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244301) (lf 855785089639366712) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1080977169327194190) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 720652911562194956) (lf 909355) (lf 909355)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 62125695672361) (lf 15033172014) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 9298167931624653324364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 7305658333195195957270) (lf 2056419) (lf 2056419))) (node (node (lf 9887797105876965343236) (lf 125351036813317) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841239) (lf 126458199326806) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107586587) (lf 1022424877082640398) (lf 6107586587) (lf 6107586587)) (node (lf 14020088513050675347516) (lf 7231916400593078714404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1253401) (lf 1080963975053443126) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 1144037459110920236) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490649) (lf 846777891659677752) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227927) (lf 140750239694910) (lf 3227927) (lf 3227927))) (node (node (lf 88255274414891845003001860) (lf 138546787287047) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 9298194940028278063156) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1153002877996924942) (lf 1663147) (lf 1663147)) (lf 3490125))) (node (node (node (lf 1368199) (lf 12080685108) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 112162400469046) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1135026961187029076) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 999881586957221910) (lf 2007221) (lf 2007221))) (node (node (lf 3288473615) (lf 112159112134702) (lf 3288473615) (lf 3288473615)) (node (lf 101717107974297) (lf 138553766936676) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389353549) (lf 1022424877619511318) (lf 8389353549) (lf 8389353549)) (node (lf 140203773386943) (lf 855775194034716710) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393365) (lf 1135009369605242938) (lf 12416393365) (lf 12416393365)) (node (lf 4094107681) (lf 1144026463994478638) (lf 4094107681) (lf 4094107681)) (node (lf 1859747) (lf 999902478013808700) (lf 1859747) (lf 1859747)) (lf 3309861)) (node (node (lf 1035920284480454790) (lf 1080983766396960858) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698537163) (lf 8486466144289054965814) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 1153018271159943182) (lf 16980484325) (lf 16980484325)) (lf 3342681))) (node (node (node (lf 1384583) (lf 15435874309) (lf 1384583) (lf 1384583)) (node (lf 103916265447603) (lf 126456320278586) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881991) (lf 8486511200076538052698) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 1153012774809681952) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 837768495663366196) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 918833285130780716) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451407) (lf 124805307826208) (lf 69825364451407) (lf 69825364451407)) (node (lf 1157564759124345056) (lf 7969849220534656024624) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10805797013) (lf 1035940073541779532) (lf 10805797013) (lf 10805797013)) (node (lf 55531042054213) (lf 1144046255204073518) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 140754334302278) (lf 15503777959) (lf 15503777959)) (lf 3424565)) (node (node (lf 12416524453) (lf 1144039658738401380) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 9371864826031473524794) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 6789122476433113088020) (lf 16175194319) (lf 16175194319)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 15033172012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071970524325265550) (lf 1008918473160163404) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 1153024868632461332) (lf 811059) (lf 811059))) (node (node (lf 9597722763) (lf 112155286667269) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 138552290541646) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691760790363645214744) (lf 1022405085738827788) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1777849) (lf 891800692518862880) (lf 1777849) (lf 1777849))) (node (node (lf 810731505810817156) (lf 837769595174993974) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021045) (lf 119852807913516) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1022418282294476848) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 8191327247407931654200) (lf 3162383) (lf 3162383))) (node (node (lf 123156108083344) (lf 117656804573268) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486430125394151096454) (lf 1144013269855010868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 7231916387398939181068) (lf 1958125) (lf 1958125)) (lf 3178821))) (node (node (node (lf 565253) (lf 9060057093) (lf 565253) (lf 565253)) (node (lf 131953274978448) (lf 17046683694) (lf 131953274978448) (lf 131953274978448)) (node (lf 1728595) (lf 9371972922318135263308) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7010555464011580047382) (lf 1859763) (lf 1859763))) (node (node (lf 13758505101) (lf 131950321729580) (lf 13758505101) (lf 13758505101)) (node (lf 7010591510958326464662) (lf 123159932829786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 1022407285298987028) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609606975676) (lf 1153022670682914852) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5972893719) (lf 1144014369836744758) (lf 5972893719) (lf 5972893719)) (node (lf 12819316918) (lf 1144046255204073516) (lf 12819316918) (lf 12819316918)) (node (lf 140752589668568) (lf 140752723574840) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195163) (lf 140750776565830) (lf 3195163) (lf 3195163))) (node (node (lf 810740302977712260) (lf 139647037456468) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1777865) (lf 7527109351664846848054) (lf 1777865) (lf 1777865)) (node (lf 8389533805) (lf 1153003977508569102) (lf 8389533805) (lf 8389533805)) (lf 3260753))) (node (node (node (lf 598023) (lf 12483338298) (lf 598023) (lf 598023)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 1135030259721961556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 1153009475872096282) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 119852807602181) (lf 5435957261) (lf 5435957261)) (node (lf 12416622745) (lf 139653412798566) (lf 12416622745) (lf 12416622745)) (node (lf 8389304397) (lf 140752723296278) (lf 8389304397) (lf 8389304397)) (node (lf 9445881521099197104318) (lf 6936804530807277813808) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14564139161) (lf 112155823800325) (lf 14564139161) (lf 14564139161)) (node (lf 1441185969646010400) (lf 138546787287086) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 13134604257418382426148) (lf 140752723623998) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260711)) (node (node (lf 1384489) (lf 1080987064931844192) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1153024868229808142) (lf 1957999) (lf 1957999)) (lf 3162463))) (node (node (node (lf 1384581) (lf 16107217008) (lf 1384581) (lf 1384581)) (node (lf 99517816152213) (lf 113263388508236) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 8855464095949909688410) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 792721500716531744) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 927840488345157684) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 1144013269854748716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 1022408385884373028) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260675) (lf 1153029268558086192) (lf 3260675) (lf 3260675))) (node (node (lf 12684845205) (lf 1135019265344110668) (lf 12684845205) (lf 12684845205)) (node (lf 97926681115941660810297348) (lf 8486322028001467220020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974503) (lf 17181925456) (lf 1974503) (lf 1974503)) (lf 3522871)) (node (node (lf 1515689) (lf 1144040758115811430) (lf 1515689) (lf 1515689)) (node (lf 129756131049612) (lf 9298086856935755857978) (lf 129756131049612) (lf 129756131049612)) (node (lf 1974385) (lf 7010501419716539875348) (lf 1974385) (lf 1974385)) (lf 3539303))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 1144046255808168048) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 9298122885732774887482) (lf 44535523139599) (lf 44535523139599)) (node (lf 1657386792527724592) (lf 6936768486617095995412) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1384601) (lf 16912539772) (lf 1384601) (lf 1384601)) (node (lf 103915996881045) (lf 125358016593996) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 8855464099248444571744) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023609) (lf 828750297735561248) (lf 2023609) (lf 2023609))) (node (node (lf 14161207443) (lf 1008905281637974068) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 102260219002924) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862863) (lf 1022424878559035428) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 140749300170800) (lf 3211529) (lf 3211529))) (node (node (lf 12684796045) (lf 963883575726948357) (lf 12684796045) (lf 12684796045)) (node (lf 1026930679425286276) (lf 8043618184630142189620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876137) (lf 140754334498910) (lf 1876137) (lf 1876137)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 17046683692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434569) (lf 8265123241897275113548) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007267) (lf 1153043560330412052) (lf 2007267) (lf 2007267))) (node (node (lf 11476787339) (lf 8926167084) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 15301640276) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 1022424876948422668) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 140748226428960) (lf 1007707) (lf 1007707))) (node (node (lf 118209782161559) (lf 963870384875814966) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 1008926169741606956) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 882802292242808880) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 1153029269363392572) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 125351037140997) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 8265123228703135580212) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 1153024868095590412) (lf 1958115) (lf 1958115)) (lf 3342661))) (node (node (node (lf 1105927) (lf 360453) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 9298122896727891165262) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 1153024868766679062) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593105863934074886) (lf 139646903238700) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9076653868811560468630) (lf 139652607492186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 1022424877485293588) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 1153030367264423972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972959257) (lf 102263507550266) (lf 5972959257) (lf 5972959257)) (node (lf 4228358201) (lf 1144014369366392878) (lf 4228358201) (lf 4228358201)) (node (lf 827491) (lf 1022424880169648188) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 140752387293264) (lf 3244321) (lf 3244321))) (node (node (lf 1368103) (lf 1080981567373705302) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 8855355989767643299894) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 1153009475066789902) (lf 7315693613) (lf 7315693613)) (lf 3424599))) (node (node (node (lf 335897) (lf 1089620) (lf 335897) (lf 335897)) (node (lf 33538930286629) (lf 112162668904506) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641470535) (lf 1135033558256894036) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 1153024869035114522) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715087) (lf 131950321729582) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665754) (lf 112155286683692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034767) (lf 1022407286104293408) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249067249) (lf 7010609521500759752752) (lf 17249067249) (lf 17249067249))) (node (node (lf 1270064576834265098) (lf 981896874993221637) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13624713411) (lf 1144034160575987758) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 1022439174357893188) (lf 15369543845) (lf 15369543845)) (lf 3440941)) (node (node (lf 3825541157) (lf 1080989262411497477) (lf 3825541157) (lf 3825541157)) (node (lf 5436448837) (lf 9372080996614564446262) (lf 5436448837) (lf 5436448837)) (node (lf 8523735143) (lf 1153040261392826382) (lf 8523735143) (lf 8523735143)) (lf 3473761)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 12080021548) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534031) (lf 8855446063959214129210) (lf 52232104534031) (lf 52232104534031)) (node (lf 974965) (lf 7969786154746709934100) (lf 974965) (lf 974965))) (node (node (lf 1138699) (lf 8925855788) (lf 1138699) (lf 1138699)) (node (lf 9002839869819446395028) (lf 139651667968076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 9298240000213807661152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985273) (lf 846764696245076000) (lf 17248985273) (lf 17248985273))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 68723570860085) (lf 1144016568389681196) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579599) (lf 846767996055027750) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326217) (lf 846777890384609336) (lf 3326217) (lf 3326217))) (node (node (lf 103364831690892) (lf 1026933971449659397) (lf 103364831690892) (lf 103364831690892)) (node (lf 56630687948871) (lf 918833285667848244) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 6051198665889813790732) (lf 909421) (lf 909421)) (lf 3522875))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 3288719405) (lf 688174) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395921) (lf 8412724216084984234060) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023651) (lf 720658409120333846) (lf 2023651) (lf 2023651))) (node (node (lf 7453250302387237781643) (lf 119852807585797) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 17046683732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 846754801915494414) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 6789194542823244169252) (lf 2056411) (lf 2056411))) (node (node (lf 7896026202252887867526) (lf 1026920779524898870) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 1035951066443415596) (lf 8523341879) (lf 8523341879)) (node (lf 6510223393) (lf 140752723509296) (lf 6510223393) (lf 6510223393)) (node (lf 3326229) (lf 1153043563014766652) (lf 3326229) (lf 3326229))) (node (node (lf 29140078370853) (lf 131950321729620) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 9371954894725486215220) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 140746884251660) (lf 1859787) (lf 1859787)) (lf 3260743))) (node (node (node (lf 581639) (lf 1089582) (lf 581639) (lf 581639)) (node (lf 3959840787) (lf 138550545711156) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 1008926169741606996) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852433461) (lf 1153029266813255702) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187857) (lf 100064484048942) (lf 1187857) (lf 1187857)) (node (lf 3825655849) (lf 138553498501216) (lf 3825655849) (lf 3825655849)) (node (lf 8389402715) (lf 140754333892628) (lf 8389402715) (lf 8389402715)) (node (lf 141304358953151) (lf 828753596270444582) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12416393367) (lf 1080966172666970117) (lf 12416393367) (lf 12416393367)) (node (lf 4228325409) (lf 927853678659469358) (lf 4228325409) (lf 4228325409)) (node (lf 1876195) (lf 124807186874428) (lf 1876195) (lf 1876195)) (lf 3195173)) (node (node (lf 88859811120685952352403462) (lf 1026940568519524357) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698520779) (lf 8265069186607118663734) (lf 14698520779) (lf 14698520779)) (node (lf 16175177957) (lf 6936768483318561112078) (lf 16175177957) (lf 16175177957)) (lf 3227993))) (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 119859250413626) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 1144052852273938516) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023639) (lf 140747823775770) (lf 2023639) (lf 2023639))) (node (node (lf 11879587985) (lf 139646903238702) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559987) (lf 138546786975788) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701903) (lf 1022420480244023328) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249050849) (lf 8191201142220318539824) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111115) (lf 1026932871938015237) (lf 14698111115) (lf 14698111115)) (node (lf 14161633475) (lf 1135032458745249838) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 1022435875957178438) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359023)) (node (node (lf 12416524455) (lf 1135032459483644004) (lf 12416524455) (lf 12416524455)) (node (lf 5167947789) (lf 8265060181606887161914) (lf 5167947789) (lf 5167947789)) (node (lf 8523735087) (lf 675621313334919188) (lf 8523735087) (lf 8523735087)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 688172) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439662223) (lf 8043708269816829296716) (lf 122609439662223) (lf 122609439662223)) (node (lf 974947) (lf 7010609506107596963860) (lf 974947) (lf 974947))) (node (node (lf 5033271307) (lf 102258474057733) (lf 5033271307) (lf 5033271307)) (node (lf 34638441930791) (lf 123159127523406) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 9372081021903331885156) (lf 1777753) (lf 1777753)) (node (lf 2105561) (lf 1153025968949411872) (lf 2105561) (lf 2105561))) (node (node (lf 10182981059645284720644) (lf 1135006071204577332) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8389107757) (lf 1080976068271767596) (lf 8389107757) (lf 8389107757)) (node (lf 1144037465621479630) (lf 1022425978204897318) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260685) (lf 1153025970560024632) (lf 3260685) (lf 3260685))) (node (node (lf 1297089471455625232) (lf 1135020364855738446) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 113812943986883) (lf 9298086853637220974644) (lf 113812943986883) (lf 113812943986883)) (node (lf 811051) (lf 1153009474932572172) (lf 811051) (lf 811051)) (lf 3473729))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 7583703085) (lf 15435874350) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 9371954907919625748556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 747680006884605974) (lf 2056403) (lf 2056403))) (node (node (lf 9887797121270128132100) (lf 125353251864620) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 100617327796375) (lf 131955757547606) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107521051) (lf 1022439170734014478) (lf 6107521051) (lf 6107521051)) (node (lf 141304224653501) (lf 792723699739787300) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910037) (lf 1080963975187660854) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 1135032458745249836) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 1022420481854636088) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277079) (lf 140750642348100) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414894044026257412) (lf 138547525812308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646791) (lf 9371981916323250487348) (lf 1646791) (lf 1646791)) (node (lf 9224444023323630321834) (lf 7305586271203111387150) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3178833))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 113261912113206) (lf 12148170899) (lf 12148170899)) (node (lf 7852433477) (lf 1026943867054456916) (lf 7852433477) (lf 7852433477)) (node (lf 16980549861) (lf 140747555340310) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435957263) (lf 113258757996590) (lf 5435957263) (lf 5435957263)) (node (lf 12416639157) (lf 139653278580836) (lf 12416639157) (lf 12416639157)) (node (lf 6510256205) (lf 1022425977131155478) (lf 6510256205) (lf 6510256205)) (node (lf 9445881521099734106334) (lf 1153025969352065062) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14563877013) (lf 1135009369739460666) (lf 14563877013) (lf 14563877013)) (node (lf 4094042145) (lf 1144027563506122798) (lf 4094042145) (lf 4094042145)) (node (lf 1876069) (lf 140750105632828) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 8486322021408760414342) (lf 1135026961791287386) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 9298122883533751631926) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 828740402130911246) (lf 15906676941) (lf 15906676941)) (lf 3391835))) (node (node (node (lf 1646727) (lf 15436128358) (lf 1646727) (lf 1646727)) (node (lf 101716973740181) (lf 131953878499386) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 8855446081551400173658) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783927) (lf 6789194540624220913696) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111379) (lf 918833285130780677) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 98961684070444) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 1022435873407041568) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 1153025970023153712) (lf 3162371) (lf 3162371))) (node (node (lf 10805797005) (lf 1080976068271767557) (lf 10805797005) (lf 10805797005)) (node (lf 55531042086981) (lf 1144052852273938478) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 124809065988176) (lf 135805189808295) (lf 135805189808295)) (lf 3473717)) (node (node (lf 1384613) (lf 1080990363332509798) (lf 1384613) (lf 1384613)) (node (lf 129756131049668) (lf 8043708259921224646714) (lf 129756131049668) (lf 129756131049668)) (node (lf 17114718439) (lf 720657309608706068) (lf 17114718439) (lf 17114718439)) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 15301640236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071978770998050958) (lf 1026932871938080844) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 679987) (lf 1153025968144105492) (lf 679987) (lf 679987))) (node (node (lf 10403029131) (lf 112159112134700) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 139651802185806) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 1022413881831981068) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153056760913395896) (lf 8191246169420499304480) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1237015) (lf 918834388467810358) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 123151745450028) (lf 16980091067) (lf 16980091067)) (node (lf 6510338137) (lf 846773493613166640) (lf 6510338137) (lf 6510338137)) (node (lf 3211535) (lf 1153043562746331192) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 119852807913477) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 8043744285419708792884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 792710505600253964) (lf 1941731) (lf 1941731)) (lf 3195205))) (node (node (node (lf 1155205) (lf 98965106622469) (lf 1155205) (lf 1155205)) (node (lf 16107577488) (lf 102266661453876) (lf 16107577488) (lf 16107577488)) (node (lf 5839167571) (lf 9372026965513663807564) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 792716003158392854) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 131950455947308) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925158) (lf 125358956118106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 1022413882368851988) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606910140) (lf 7010609514903689986084) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2214797333) (lf 1144014369970962486) (lf 2214797333) (lf 2214797333)) (node (lf 139650796044470) (lf 1144052852273938476) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709958062240) (lf 140754334187576) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244315) (lf 8191327255104513048646) (lf 3244315) (lf 3244315))) (node (node (lf 1026913085091496068) (lf 981902372551442437) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 7600896327959819272246) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1153006176531857422) (lf 7584194637) (lf 7584194637)) (lf 3342673))) (node (node (node (lf 204805) (lf 12483354682) (lf 204805) (lf 204805)) (node (lf 12550824099) (lf 126456051843126) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1144037459110920276) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 7010555466210603302938) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 119855827861550) (lf 3288604689) (lf 3288604689)) (node (lf 833265998702641304) (lf 138554572243056) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1567305452923551820) (lf 140754333909014) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 9408965512754617893054) (lf 7010591507102250238000) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 112159112200268) (lf 1269787) (lf 1269787)) (node (lf 1441185969645944864) (lf 139646433132590) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 13134568224772871192612) (lf 140754334236734) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3309863)) (node (node (lf 2751782949) (lf 1135030260460388448) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 9371972910223507357750) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 1153029266276384782) (lf 7584211047) (lf 7584211047)) (lf 3244383))) (node (node (node (lf 1646725) (lf 16107233392) (lf 1646725) (lf 1646725)) (node (lf 103916265447589) (lf 13690896460) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 9371972930014716657754) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105591) (lf 8191147090228696973344) (lf 2105591) (lf 2105591))) (node (node (lf 12013707411) (lf 98961684070405) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 918834384642424876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195727) (lf 1022413883442593828) (lf 123710025195727) (lf 123710025195727)) (node (lf 3416479) (lf 891809488611885104) (lf 3416479) (lf 3416479))) (node (node (lf 12684845197) (lf 1144026463994478597) (lf 12684845197) (lf 12684845197)) (node (lf 125907840311491) (lf 9371765743541136310324) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892553) (lf 1022439175700070488) (lf 1892553) (lf 1892553)) (lf 3178809)) (node (node (lf 3154485291) (lf 1144040758250029158) (lf 3154485291) (lf 3154485291)) (node (lf 1062962225558880396) (lf 963872580610719802) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171728) (lf 7231862348601457147924) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3359083))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 102266058326154) (lf 1144052852743716988) (lf 102266058326154) (lf 102266058326154)) (node (lf 52232238784583) (lf 8265123232001670463546) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177905) (lf 7010555462912068419604) (lf 16175177905) (lf 16175177905))) (node (node (lf 1646745) (lf 17046683653) (lf 1646745) (lf 1646745)) (node (lf 6936804533563976614036) (lf 126457528238156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 9371972933313251541088) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577667257) (lf 8191183119025716002848) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013756563) (lf 1026919677798285317) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 981886979388424236) (lf 4094124077) (lf 4094124077)) (node (lf 122610245099727) (lf 140752723410980) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 1153040263674527792) (lf 3227913) (lf 3227913))) (node (node (lf 846764701211852940) (lf 963883579015348302) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1026932878448541828) (lf 8855274923874838855732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974473) (lf 5903597691702104670220) (lf 1974473) (lf 1974473)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 12482723886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 8855419052257054507084) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 693636811356061718) (lf 2007251) (lf 2007251))) (node (node (lf 13624270987) (lf 9060384812) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 15435874388) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384921) (lf 124803965648908) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 8191327234213792120864) (lf 1007675) (lf 1007675))) (node (node (lf 118209782145171) (lf 981884783385329718) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341807) (lf 1080983764853276716) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 124806381568048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 1153030368875036732) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 125353251864660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 8855419039062914973748) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 1153025967607234572) (lf 2056431) (lf 2056431)) (lf 3162439))) (node (node (node (lf 122887) (lf 1089580) (lf 122887) (lf 122887)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1026938369496236116) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 855766397941694486) (lf 8389566517) (lf 8389566517))) (node (node (lf 79174434898054) (lf 139647037456428) (lf 79174434898054) (lf 79174434898054)) (node (lf 1515577) (lf 125359358771296) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1022425976996937748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902398014) (lf 140748494864420) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5973155865) (lf 1026922976333217797) (lf 5973155865) (lf 5973155865)) (node (lf 4228358193) (lf 918836583665713198) (lf 4228358193) (lf 4228358193)) (node (lf 843875) (lf 891816086956720188) (lf 843875) (lf 843875)) (lf 3277089)) (node (node (lf 56628540203047) (lf 1135024762902249558) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214667) (lf 9371864823832450269238) (lf 5302214667) (lf 5302214667)) (node (lf 8389501005) (lf 1153011674090078222) (lf 8389501005) (lf 8389501005)) (lf 3473751))) (node (node (node (lf 598041) (lf 1106004) (lf 598041) (lf 598041)) (node (lf 33538930286613) (lf 113262180548666) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641372183) (lf 1144040757645852756) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 1153025968546758682) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456911) (lf 131950455947310) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550600218) (lf 5637521452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701915) (lf 1022413883174158368) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067233) (lf 7231970450385677025328) (lf 17249067233) (lf 17249067233))) (node (node (lf 12550627475) (lf 981896877879017548) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 1080987063388209198) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 140752723673156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457325)) (node (node (lf 3825606697) (lf 1080989263820882020) (lf 3825606697) (lf 3825606697)) (node (lf 59928820162629) (lf 7600977394952135344186) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927759) (lf 1153043559927758862) (lf 7449927759) (lf 7449927759)) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3539313) (lf 548875) (lf 548875)) (node (lf 33538393350157) (lf 12482723884) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104501263) (lf 9371954898024021098554) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 1153018271562596372) (lf 958563) (lf 958563))) (node (node (lf 1006739467) (lf 9060073516) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 13825114190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 9372026976508780085344) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007257) (lf 8191201133424225517600) (lf 2007257) (lf 2007257))) (node (node (lf 10182836929063844724740) (lf 1080962875541815348) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 112155823800364) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 1022420480646676518) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178765) (lf 8191201146618365050936) (lf 3178765) (lf 3178765))) (node (node (lf 103364428988556) (lf 1026933973798649934) (lf 103364428988556) (lf 103364428988556)) (node (lf 98530627489893313900199942) (lf 8265060178308352278580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 1153002877862707212) (lf 892971) (lf 892971)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 62125695688749) (lf 14362001454) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 8486511192379956658252) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 1153009475603660822) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 119855827861548) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 119861129461846) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1022420479036063758) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 6936768495413189017636) (lf 2056379) (lf 2056379))) (node (node (lf 963870386017198214) (lf 1035927978779656246) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523341871) (lf 1080987063388209196) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 140749300523056) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 1153029269497610302) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 131950455947348) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 8855464075059188760628) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 1153040261258608652) (lf 1859755) (lf 1859755)) (lf 3293511))) (node (node (node (lf 1171591) (lf 1105966) (lf 1171591) (lf 1171591)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (node (lf 5973385285) (lf 1035947767908483156) (lf 5973385285) (lf 5973385285)) (node (lf 2072821) (lf 891795194960723990) (lf 2072821) (lf 2072821))) (node (node (lf 1140973581) (lf 100064618266670) (lf 1140973581) (lf 1140973581)) (node (lf 3825639449) (lf 139653010145376) (lf 3825639449) (lf 3825639449)) (node (lf 6107603021) (lf 846759199962005526) (lf 6107603021) (lf 6107603021)) (node (lf 141304358756543) (lf 1153022670817132582) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14563877015) (lf 1080966174076698682) (lf 14563877015) (lf 14563877015)) (node (lf 4228259873) (lf 112155823800366) (lf 4228259873) (lf 4228259873)) (node (lf 1892579) (lf 972880880249536572) (lf 1892579) (lf 1892579)) (lf 3227941)) (node (node (lf 127005875298467) (lf 1035947770123173978) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980235) (lf 9298086854736732602422) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 792711605111881742) (lf 16980517101) (lf 16980517101)) (lf 3277145))) (node (node (node (lf 1187975) (lf 15301910628) (lf 1187975) (lf 1187975)) (node (lf 93091568025196665124454420) (lf 123157785346106) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 8265123247394833252438) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023607) (lf 738678305187987488) (lf 2023607) (lf 2023607))) (node (node (lf 792721505079378060) (lf 139647037456430) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105016045559979) (lf 139646432821292) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909938767) (lf 1022421579755667488) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304224686305) (lf 1153024870511509552) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14698373275) (lf 1026932874152804428) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 1144039658134208558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1022439174492110918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408175)) (node (node (lf 1384615) (lf 1144039658134208517) (lf 1384615) (lf 1384615)) (node (lf 100344827885064449117683724) (lf 8412634134196832010298) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 1153003977911222292) (lf 7449731119) (lf 7449731119)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 14362001452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978770998051014) (lf 8855365009061525962828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974931) (lf 7231970434992514236436) (lf 974931) (lf 974931))) (node (node (lf 1812062219) (lf 102263507337260) (lf 1812062219) (lf 1812062219)) (node (lf 34638441930775) (lf 126457662455886) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 9372081023002843512934) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105529) (lf 7305793446681575456800) (lf 2105529) (lf 2105529))) (node (node (lf 12147925139) (lf 1144013270325116980) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810925) (lf 1144026463994478636) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465621446862) (lf 140752723427366) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293453) (lf 1153030368606601272) (lf 3293453) (lf 3293453))) (node (node (lf 15100813465) (lf 1144027564110495822) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 963869282075836468) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 1153011673955860492) (lf 614443) (lf 614443)) (lf 3522881))) (node (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (node (lf 11879645328) (lf 16107044910) (lf 11879645328) (lf 11879645328)) (node (lf 101553901350691461298454544) (lf 8486529206778466173004) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056371) (lf 1153012774138593302) (lf 2056371) (lf 2056371))) (node (node (lf 9887797121270329483268) (lf 126452763508780) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 140752723230734) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153060609606975724) (lf 1153018272636338212) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214797335) (lf 1135007170581987382) (lf 2214797335) (lf 2214797335)) (node (lf 69823216672815) (lf 1144040757645852716) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490593) (lf 1022421581366280248) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326231) (lf 1153040265016705092) (lf 3326231) (lf 3326231))) (node (node (lf 88255274414894044227608580) (lf 139646433132549) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564270277) (lf 9372026952319524274228) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 675618014800035854) (lf 1941613) (lf 1941613)) (lf 3211601))) (node (node (node (lf 204807) (lf 12214919222) (lf 204807) (lf 204807)) (node (lf 12550856883) (lf 12214501430) (lf 12550856883) (lf 12550856883)) (node (lf 5704818709) (lf 1035951066443415636) (lf 5704818709) (lf 5704818709)) (node (lf 16980549813) (lf 6493974574551758274586) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731789) (lf 5637521413) (lf 2214731789) (lf 2214731789)) (node (lf 12416639145) (lf 131956831289446) (lf 12416639145) (lf 12416639145)) (node (lf 8389402709) (lf 1022435872735952918) (lf 8389402709) (lf 8389402709)) (node (lf 9445881521099734106302) (lf 1153030367398641702) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416458905) (lf 1144016568860000314) (lf 12416458905) (lf 12416458905)) (node (lf 3825606689) (lf 125351037141038) (lf 3825606689) (lf 3825606689)) (node (lf 64328745918533) (lf 140752723607612) (lf 64328745918533) (lf 64328745918533)) (lf 3211559)) (node (node (lf 1035927981128999046) (lf 1135026961925505114) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698504387) (lf 8265123229802647207990) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 1153022669206519822) (lf 16980484301) (lf 16980484301)) (lf 3195229))) (node (node (node (lf 1187973) (lf 15436144742) (lf 1187973) (lf 1187973)) (node (lf 103915996995749) (lf 138550948364346) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 9298167939321234718810) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 6936768493214165762080) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 918833288956182580) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 981883680853491756) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756520526) (lf 140752723378208) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3187075) (lf 882802289357127728) (lf 3187075) (lf 3187075))) (node (node (lf 12684894363) (lf 1080976069815566412) (lf 12684894363) (lf 12684894363)) (node (lf 97926090784102505085681668) (lf 7600878312461798129716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 124809468690512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567)) (node (node (lf 12416589993) (lf 1135033558861054054) (lf 12416589993) (lf 12416589993)) (node (lf 112713499443340) (lf 8265069188806141919290) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040911055) (lf 1153009475469443092) (lf 16040911055) (lf 16040911055)) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 15435874348) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770998018190) (lf 1080976068271833164) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111830139851395718072385586) (lf 1153029266679037972) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476770955) (lf 112159246352428) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 14362001492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210304249880) (lf 1022418279878557708) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056315) (lf 1153030366995988512) (lf 2056315) (lf 2056315))) (node (node (lf 10256632912558071889926) (lf 918834388602028086) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16980091061) (lf 131948912214060) (lf 16980091061) (lf 16980091061)) (node (lf 6510338129) (lf 1022420481317765168) (lf 6510338129) (lf 6510338129)) (node (lf 3244303) (lf 7231979464182001549372) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 119855693643860) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 8265105214304626065460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056429) (lf 1153018271025725452) (lf 2056429) (lf 2056429)) (lf 3227973))) (node (node (node (lf 1220741) (lf 100064618266629) (lf 1220741) (lf 1220741)) (node (lf 131953274978448) (lf 112162266251316) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107603027) (lf 9372081008709192351820) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1153018271696814102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171471) (lf 138547391594540) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 126458467762266) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 1022418280415428628) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1139548161054703804) (lf 1153024869706203172) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825410069) (lf 918836587491065914) (lf 3825410069) (lf 3825410069)) (node (lf 139650796044470) (lf 1080962874132037678) (lf 139650796044470) (lf 139650796044470)) (node (lf 1153045214564909216) (lf 855787289937690684) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277083) (lf 1153043563685855302) (lf 3277083) (lf 3277083))) (node (node (lf 8412526037914533249156) (lf 1008923973335646294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 7896044233139708969014) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 6493974567954688507918) (lf 7584194605) (lf 7584194605)) (lf 3424597))) (node (node (node (lf 204817) (lf 13691297868) (lf 204817) (lf 204817)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1080989262411497556) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 792718202181648410) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 125351036829701) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (node (lf 1567320846489043020) (lf 1022413882771505178) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 17249067261) (lf 828759093828583472) (lf 17249067261) (lf 17249067261))) (node (node (lf 1270046982567772170) (lf 112159246417996) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1597507) (lf 1008926169741606958) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1022425980218163268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326247)) (node (node (lf 3288670247) (lf 1144037459580928096) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 9298194941127789690934) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 1153030365788028942) (lf 8523751535) (lf 8523751535)) (lf 3277151))) (node (node (node (lf 1253521) (lf 16912449541) (lf 1253521) (lf 1253521)) (node (lf 103916265447573) (lf 117661435084876) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 9298194960918998990938) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249001689) (lf 1153018272367902752) (lf 17249001689) (lf 17249001689))) (node (node (lf 14161191059) (lf 98961684070407) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 1008906378532012076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862875) (lf 1022418281489170468) (lf 140202833862875) (lf 140202833862875)) (node (lf 3547567) (lf 8191246178216592326704) (lf 3547567) (lf 3547567))) (node (node (lf 10805747853) (lf 1144026464464650316) (lf 10805747853) (lf 10805747853)) (node (lf 125907840344261) (lf 7527109350565335220276) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892521) (lf 140752723837016) (lf 1892521) (lf 1892521)) (lf 3211577)) (node (node (lf 3959791659) (lf 1135039056419192944) (lf 3959791659) (lf 3959791659)) (node (lf 129756131000460) (lf 1080966172667183162) (lf 129756131000460) (lf 129756131000460)) (node (lf 1657386792662171696) (lf 1153011674492731412) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p27931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c631a805100aa18ac24789871b02118c6b9492780a23372492c5b1009e169c02a841b00a6014435686ab0c6e18ac311869d0582249466e8927053234f2493c0531a31249624a893d124e24c449085e509e64164251892508820e347e65059899a24a2384c70900d541560ca90590e65411662d81111f631f2c393c81f0e4d316e1d6849e98a7412c3824c33899a30ca626cc4d09b63092619c4d309a2306a614c0f3024130866148c211866133c62d4c218992132c6104c2998ee30a426a8c529abb053c09447119f621c425a4cd5d0d561abc8228c13065e2d22822c32920a91dde40d87769abb41146ae50638c96204e40d88130c3d418640c87cca0bf1d0482ec81d0e35416e3e6905990321d1282bd0390f153f3633184691f9a15aa82ac32716e941463db904b903e1c4261bc341057930460ac8b3581da022a584c4c91369263e2c0898f0d5e2cd46ac831506122c2259ac98f0d5e304459a83071ab1263e3158623186e1a74828898f02b233e24c7d0510b0e16242c08cf90b62169c3058d7b209603b40458f93009e35cc20d8cb90812263a829c52d1af5414661b86ab0d5e34f41a683411ab93ef63a68704986f169c61b860a8e131c2408888030e55315624f806b1f7a1f3a61bc69b1b02160461b8183030a33e42a18ccd0a56114462a4c378b02412c115857b0b0e0b1c18185b1186e0fec1c4504da09a1c1a827c7cd209b20643dc4c37995635ec35585b10d5e0fe46b483e9186e2fbc61d83291ea23fea825cd7b0b62010c01e83f91ad232ac1f4896ea09307dc11b474f90321d3a823c9f113e6022a822c6ab0d5e0d027a8cf5106b1410e0ad808aa08307fc18782e6a07f110c1b58398a07b1aac33885f50dad1b2635284e70d9140ee076819a8f8b206c3e2478d8f321e323bcc779207320343fc4fc98b323f243c54fc78d4e0ccc7e35037845a089a364c3290d9140d6416878520671a8c362861905c540c67bd8820a05f1a9c1928fc6a05b0224120502b871a35c22b7c5470add40a632e85e50d85409e07380c8a04b16b431c84c4a0470e342b55021862a08b41ae501f87920fd280ec3b901153fc63578f4b05fe3d3412e825f1fe11ce640e8738a0373ef40354f4b8d5e16cc10182051e951e0640c87808e031c043b050198bbe1b0a80bc8010b3140562f886d4a0271aec31384bea02319cc36a4fef8d5e18f412e825f1fde131a411c6af10461302807c6af02de130c26085b3104718f418046fd8dfa208a806c64320171c0441086b2a0131a8c36450078bd61b227bac6af1ee940161ae9003904620943c950018cc21b1a248c101026108f624b846a847308f4040823889171244317848a9fff17b43518661066e1b121e8c3d507a200c27fecfd31ff71a8c32e85e50d893fe62a785f7072e19dc2bb4ff79eae1b0a3fec7010ffa16627fac599104220bc3fe4ff38a9e154c0e94fdb8d5e3f6a3eac8250fa93fc61ec8fef87ae00c27f6c3cf079600c27f5c5bf105a1c044028fe9846a17fa3fbc7f710653f9e2a8855300613f9632f84f50d853f8e4118825100d1bde37b871b01853f867a788049fbf16fc7e785ff1fbb1db441788049fb70c7435f4fd98bbe3f5e35186c49fab08d43004fd39f8a20b23fbc81b0fed3f4610082249f9f07f411782248fff1ffc2cc456f871a15ba7e6c7f9101a1f1a7e5c0eb047d3f2640688009f8f092417142eb8402092417546c38d461b0a7e2c82f10411dc640687709f871dc440688349f8303e408d4fbf80a607427dec8030e113eee12d863f020a0afa7dcc36307353ede02081e9034206fa148c2a705b90a1e143862905213ed602981eb03a13ece3938fb1903e1d0a0b2c4430981058e0b2800b02c503f607f80fd0c7d3ebe12882f89f5b04a433d812a9f57093c15f4fa98a6e182a23ac46d08ea18fa7d3c109097611327d2c03f02a6022a7cac573076a3e527d1c1a1037a06ec32c828a9f4306840de4f9f8ca60a2a1b4c05506d20f241cc4e979d2e0e9c1d28e989d2f3a6c1d58e96882317542e8858a87430e84208839d06c60fd2208c3b107e90e8620883a09f3b17dc7cdc3c90b693e66007800108ae0dda7cac0531f293e5e1e685b49f2b0754017839c9f2701541da808a9f2339f43678e7e9f1f153c35586710c7d3e3616e8f8b8ca60a3a7c4c17302ee0a3a7c3c17f03060a3a3a6c81f0e993e0e0f48f829f0b055c0cd4f8380a606840ea4f81801e0014000806b071e1c0c3d3c81d0f4d3dfe409881b0f113da635684fd1ed13df603f84ac9ef720bc3c24f798d46092433082eb1eca1b127a4cf49098d3d762a2864b0b8a3d727bbc251051d3dd617d82fd0c52168c35f4f738e66206438f4f718cf618fa7b7c6ad079a13127b6c6a90bae0f3435f862709891e5e41b835d0dff1bfc3cb4f6b8d5a110c2838f6987a612fa7b3c6ad0886141c1e984c69ec3191c2e483170d651e1e3518f610e0220847ad87870dfa20c436386c90c1a16343594f5b85ca184c7ad4f6590623d8e41287869ec31a8c3c2882d05ca18643634f5f848e0b8a7aec1af0abd3d6e173858f0d653d6635185ed03fa1b147abc59910621ffe41287fe9eab0d8c1d8865107093d4e11685ed065e0d643628f518f223d3e417882c9e9b131431e82fe9e9713147a4c449089600c21d0c36907413d1e03f80850481) (q (ReplayFast.packedGroup 6 0x351466186c5046e347c34d822d1aa2114c452420783a218b42a788810a1e081c3bd87fb0ff223c446447fb86060c5482b88908ff301b403d8ff30a9e402c3fc8d17038e0c6448547f98a9e343c82b81c712151dee2c089d51ffa2424464890b122e1704321832f1f91081e0e8854f1102160428782071f521894316807904c601ec16e869d0b02153c3bd901512ce1fe418986c505e23d7a3fcc07900ee14d40cd46c5807e01046618d0304d234d2103c8810626191c0e8862d0a9e16042878ffd040e1b1419788e111c617047bf46c58626191c2a7886f0ff621d2103c9f111da01dc020807b046e23140d7822d19f9074644085810a1e081c69e87f90d8201b400c807b1f7224944ea81d1067a15ec76a86c511c2234447185c10c860c246bd46c58d8a0c244a581c712351b162f686a1195619840e386c513c620b42e0900c924b3ee43508909119223cc2e086430bda0c247e248f18632415a3fccd3d0b0241142bd87f9065a0cbc46647f980da01ec00c81d10ff2238447188c90b82190c82b83031af51fe6350803f00821fe4485892f0ca6094482b8661051a0c0c1638f53116d1fe62f6865d1ff620d440687f911e2415c181904c91e3242447881c71249415e01f80410ca63dda826cffb106a20343fc865d0bda32ac0e389251da20c644844cab925a190c655504593aa41142bd890aa08b34f44ea88c9065e160448486430b823f266bd8315112134f669e82090af616047e49035927623b44f889fb12ae15142f48665038e0c24100902f20ae15b269ec03f008234f4429500b807e01044788d3d8ca634f2104c9d510a5081e4408581040e15ec1048fa980f2098c03d82dd00da01ec00c81d10c8e0c4c7d488e1119a238c2e0832d1af53ea618986470d420cbc655866105923d4c76781c7116d32ae496892f0ff717046bd420980f6081c2bd858100f201dc28782090ef619a47d4477b927623b44f889fb0656091416485450bd219940e3829f0ef615b43cc87fa841301b403d8019040e07442bd807904c60b7428782091f9224ec19e88ed13f60cac6554fc98cd20cec4b34f5f807e00f40c44801840240ba2ccc2011ebd08262c0850f041219a44b3803f007a166417881888b3300fc01e8190841340d44f84207840e220432385810af6082447088b513c60c4c19785c91af508262e09045035e0c5c2a2807700f608dc32386a1007a010402186b31d86365c75b8829041208b440688e3100217942cc83ed077a0ff446942078a1e19bc7e4900b0b02081c4f8500b80f201dc03d8fa9a02a17c411b8fa90335081e13188810082143c2a285c120160c842bd8206a01719bc03b804100f63ff4476823720153f262c0886f0cde2204323826300ee01ec28785c1046e15ec8328321209a17042a28041040f081c18b81af1d7d081e00c8015040e1a844628897111a22dc2f883090402091c19385e90b6a0b8c1de8fc8a0cb01dc03d82370b82191c7fe9035209b411418b81af2099414e2f9860aa09b01047388eb7045a0d3c6bd88e2a08b191c44688b706260cbc6bd503580ee01ec11b804111da402e462822d035e3ada7fec33912cd3f161008fbd8d663f1481a4fb9865e0ca44684f7f9af60cbc4264ecb89e21b0a6c2d00b0f09360641586ff06b135ee3508ffd0d6535ce22990449ad311bc31f4cf9835e33e24eac65313a932ae0e382c91d951de63bc8caa9a7b094418c828e8fdf09b43bac7ef101a1dd2684c1ff060e40ba67cc64b0a8a171411681fd0622156c10b8cdd8fda206c3b2471b845a1c6a655c24505920a7a629c5ab0c152d263b8878a966b3dfc30f49d5807e010412789d48edb20bc3b649d585aa0a324cfc1af1a05263e629806a92cf17c436b495d9ef61e42492c5450ad91c6e0fe82248e0f01dc03d82368a1f143c01e80430b620ff4356871b0e0e275426789b08e0f1ab426d87068f9b20343f747499a6234241068caa8e3725e44b384d10e0f2574269899e8def011c37b456b8bca15aa34fc8190e0e01aa31bc7bd032a1e3c3a4462b886e169e826806a8a1f143c311862b0b0e16242d3860b131e2d244928fcd0af61a7c31b85fb19f21f3434d871b0116055466e8b351a7934660358fbd0361337632185c10a8a0a3414581a90606156c3598ccd8fda206c4134b358d5e0c8459a471b9a7a050c6bd80df01d6039c6558cb9011e011c061871b103a1d048298194966b0d4c6ac47cd9af6188c3158fcd19f2037c34e8d81075e051429784370f721ed440c881d0f9a1c6c24f849d08ba2cd41ce8363089e35a259acd73009a118c66e814d011603ac0738cab1972023c061450f8c4618ac2c385890b4e182c4c78b49124a3f342bd85fb080235ec67c80df0a1e1a746c083af028a14bc6c2839f1a3235cc073804d01163e940a68ccd166a33726c2cd7b1b020ebc20086350c56117424e87cd10321ee421c8d851a32123c073814d011536161ed839b1f7200a46b483e9195603ac05e450f9af6143c253808b01ce32e468c840b08e63612287cd7b08021ab4355839f1a3235cc073840701163614255850ea0b3416c24e4fcd9822249c34e4b3581e6118c24e81210f931f24397c81d0e5d24c6255808a924f055c59a49258b4e15ec2a285b1009e015420d89250d36249c68c893090232094408861e9a3335ec6b984091971) (ReplayFast.packedGroup 6 0x1b5a858c5c32161434e38a872aa19f406c86750d18f92126a867c7cf093542de33790b6a19b040409550cb85aa42f25fccbf908422fc2864c67506721b5a863c5ab060143161848824a187095c31f50b78ca642da860c1af0c96156a85fc30d0b3142f61278f9ea177193c34e50b984b2074a85bc2d50d3942d612782d5051142ce0d7826ca1630dd42af50af8686426a7d7c3191f5d426e18c909aa15b09447dc8faea1570bcc31f50a99f720bfa853c3c9210717dc84150a58cd21b62851c66b0aed42860a48128a13f094417f509d838e089284dc25105f53d362f78f4c847b10f411e509984920b9284bc14f025d4256128828aa127052c09450918e4e1c0a847c5d507093fc60b78ff0a11b05bc7b7508b860e07fc173508985e20cfa843c2510c7d169e2d38434a10b0f3425f5083872e105a840c367070141fe33885f50da941f62e483150d6541ee7e986b2a0f30d8c1cc50778d6640c4172507583de3efa839c65305b941c61bb87a500d541be2e986550d6d41b64088830a0d7028c06350698c9e0eec34e506786360cea832c101029a04a2826c64f200141160fd858aa0830c6417f4cab99563c227d1c5c31f4540fe37c871ca06b048c39786faa023028c808502781460322812c5a10d6d408e1e48416a02f19a436a50158bf23f92809c5d70d7940062eb86b69ffb17e428286d49fbf07e42c54fcf89f63e9e22184be9f470dd42ac4f798cd23d6e2fc86d49ea7039c0654f4d83fa1f8a20cc5a908313d261b1839c8ef7192c3bd40a7809a029a052c04f014930a61178fde924f1ab47a4482f80823e8a412c6a11eb5207e3518f52903b198c811481b8d5a404a1d0c055074120663578f4c902f0ccc7bc456d8a8e15b240ac6ab1ff916663538598901b0124614456b8a8e15aa405c1f7124d200e35390408523053414847f58bc63f3a175c33105d51fb635190008fd711b47d342e78d4e0b9a2acc5450ab1043e01b810e836b00e40da41b3807206ca0d8c03903610de601d837886ef00ec1bb437b80760dea05ac035016902c601a80b0816700d405940b7806a02da091c049024504860248120823f012408f4113806e044a060c0470181030e02380c2818b011c06241cb8096072a0e4c04b0391073602581cc822b00dc08a41b7807206da088c03702210e460268390872701341c9438f809a0e3a363c6a30d8d1d8e41287628fcf20943f547bb905e1fd2009c80300251e8640187a08eb7200c3ad475190061d4238ac8030e291c8640187208f5b200c3dd47ab90061eb23cfc8190f3d1d6640c87588e672064399472990321ca23ccc8190f551dae3cc876a8f831f9c3e047b38fce1eca3f1c80d202d1f86406880a8ee7206c3b947bf90361efa3edc81b0fd91e3e3c787e28fb31e3c3ec47a58f1e1e923e9c78f0fa51ef63c787bc8f631e3c3d8475d8fc21d723a9c7e10ea51be640f86f88faf207c3eb479d903e1e7239dc81f0e751bd640e86f48eab20743ed470d903a1d5230fc8170c3d1c2e40a861e80d71c3403547058e1601aa381c70500d51bee381806a80271bec00946f98df2004a803c6a3200d0b8e35382e285cb1a9c17242e98d4e0ba2365c6a30d9512e635284b88ab715142ad455d8a8a15722afc5450abd35760288d5c8d8b1aac36249678d56259a808c04f204d40362e890528a1f1aa4287500b80aa40fa7f9c6ab20293f9635590109f5b01447d64fc983d23efa7e0c03f1f81124602884909f8b17ac7f241658d5a05927d7c6af1f5d3e860f48fa09f2b07bc7ca41d380a6074a0eac05303a9076602981d8873b01541ce439b80aa0e6a1ccc05507310e7e02a839e8db31aac36c46d78d561b5a36dc6ab0db51b5635586d48dbb1aac36e41d780a6075a0dec0410379130e35684c289831ab426043018d5e0c02263c6ad098d12fe35684be898b1ab426246bb8d521aea0d3c553034d0dbe2a8836e8aef153c2bb412b80a204aa096c051025904c60288130825f014409740cb809e032a063c04f018d032602780c8817b00f405e411b807e046a094c051025106ee02081ba838701040e141bf808206fa0e0c04103810e0e02183828703010c1c0438780860e1a1c2c04307090e26021838885f31abc17c42fb8d5e0bea17ec6af05f90bfe35782fe9ec31a847b045678a9a159a35fc6a90d7d1af635486bc8d731aa435c46b78d521ada416c04110593d5635690249b2f014c7f94b7180863d52105c20f0416365a37ac6f5002518ae29a84ac814f0e9c31540a5818e029405385b496732ce4576c231046a2bb259ccb71045a2ce27dec39d0aa20dac31f410b8c7e042c7bf4fb98b5e0814101863f1f53111422380309eff16bc7bf4d73828200ec6b94f7f8b5a02b47f34f1d9d223c441ab8eee9d5706440c5809d017915b62f2856c9b0b17140d782169a7b01542454cab9e3a0d5c75542d785b20b5a4a5c543126312a44984925829e053434e48758be60f2420e42d785ae022a416c073004206fa162c05100a60b123fdc6a11b091fe62a385e90cca071c2b647858d423ef2380c7010f091dee2a287e90ab51d9e32185c10d671a8435946c58cd2259a104c80d0ecd081e75f8e1b04d23c420e8c8810b02143c0e882070d8a18b42a782090676259c81a8fb91ab51b1642681d1040e098c4408313064201dc01f804300f6))) (q (q (ReplayFast.packedGroup 6 0xcb45e04cbb997633fc69a826b197d481e1f480db016d4816133813f021d480e09a920181e6047a8ffc26b21cd47f607191fb8136031a8fcc0910161440e2a68553220532ee8fc8cc304ca32ea8fcc26704d2340a68cc19f1a3147de3818727022947d638f80c2a3e700dc01d8cc4a3bb0ecc8ee51f18e6a04826b9c0f51ae547be3f1878b05d147b609087c9093147ae3888194a3a715342a991d2a3d304dc0904cf5809a012466a4cf3a3ce33cc67a51e78a5a14ac6ba51e58a9a154c0e051e39ace114c6bf51e18a9a15441c251df8a9a153c8228fdf1af947762a7855108e60e723bcc2c706b11996332832b0ff2071c3bc51db9afe35e42978cf699e714a467942e590623d8c17251d98a9a153c03a80730b15475e0e982c0a3ab13d454a51d383e606fa6beccf71a760d5c6964cd99ade35f42318cd8a39f07ac0e950d183f60b7265cc54d0a9e021c042858a9367195435f48ff82da05a4018448785ba0a4c868812280b7012402d8dba8227053c23d812c80b7121c329848700b61a3c6f2405b9f8236cc0258dcb00b60aac6eb848711fe114c0898ddc91ff012c6e588ff04d2371c2bac6511f6d044e243804d16e2377a02dc487009a377c02d8b711bb9016e8e78db3009a377c2ba847b1bca120c6f3845d090e012c6e5845300b623fc0898cb90aaa3edc6e382690d22375a089c5231bc1016e229845d0012001c02b805b04c6195c08989b30e561cb43d087d306ee136424c51cf890e194c7e051c986c60e1265cc00900ae016c24c837b0f421f3a2bac04b1b9601347ca8dde890f012c6e5804d1bbe32e465b8487029e11ec1d991c9025a00b48b785750739472602882b9056a15cc7de51c787a61072243d1c91b8a012c6e5804d1bbe471c2b9804b1b9601346ef8cb9196e424c016802b0206075424380890739471e02591c71b9547260268ddf197232dc8e791c9090f1204243863ea39f012c6e591cf009a377c15a81a523a315cc0ea51cf83d607b48e6cdd306ae375a8e5c7430e4e043a8e4c04b1b9601346ef8f95238f0ae4155869ca38b07b40ea512f9f5a44bc0944fc182923f028e1c1a1037541d683a8576a38307d42b351bf81ca41aa8dec3cd09853fbe31e8feea37716cc1018205124d46e63308fd6a36f1c8439f51b58cde0afa8d9d07b0d8520762a3881ca363052c09551af8c7a12ec8d6cf4b06013f8e83e8fe31fd146ae0158fbea353193c36f90009d2739ec749834b1d09469e0a6812e9fdf131c1ec8fee8913110c24451a5872e19dc2444ecb8cbe3b2a861c66f21853e762a78f9ca1871abc86151a38f1a20dc7eb51a189f605928cfc3d3082d46761968fd6a33717747f4519983e208da8cbc4fb210946567eb859305c5464e11a82169fd316fc7f4519187c60862385c7e30e15463e27f86d4a31b07d40e1518b87720e228c4c5df0652442a8c3c32903fe441a4aec95d06b1461635586752307093c31f5181846a0d628bfc1ff05c545f633c863ea2f718c414447e78fce201a8bcc255022e0a2a8bbc66f05aa3eaa8bac647061a1aca856c16f1653110c7b74b1d8d5e42b2159d173029e04ac6ae8471056645c258dcb1d16522c6c2668b209653132426b8b28966316240e8808a963b2c7459284d1166145ce081810522e31a3c341863ea2df0414081863e8e471ec4391516d804e45ae07280c6a2d3053c23d812aa2cf03cc0895165a146162a1ffc3ff0b420fda31bc0df0c6e10ca8b1c3a506c204448a38376a2c31d140ca4f9b870a0e042ea8f9a8df700d406d86faa2bf168c2d983faa2bb0a0408d515b8cb2159a20fc7b10e6d106620c841ea2b30cbc193832b1785455e1bb87a50e31455604480850959454e08f8011039145468a38110a29f05640cd514d83f208fa8a5c3b5073d45262cd85a907f5451e3d2872ca28b3bd477783451dc545068a09143846a08c45055141a27e450237bc0970ded4506784851f1e0944fe2fd8238a27b16ec32383130d6544ee1279100a273195c35f42c383ca00e4024813920350aee1618631057544de1c48381095a008c2c2893098af038c62b5135820e18fa899c0f30221158e2b181bea2630abc151863ea25f0ad431f47178ea61c5a896d0d3022144ae2b28384a25303d408851278e6244963938110a247002c059512181e6447e08887250e5e203288ec1b32237072c386874aa2330d8c7a485790709444e04791128e3b412c38e5117821e4324090511586c6124a889c0c322261c7239ec0f702c20484399873ca227412c059511182c21ce4387510f8136038c06450339e9e3dec819510d8c7618b4160510b8d4e44243f1878b106a40ca884c6150c36441e7eb91059eca0b8a881c1f1037d09b612282c904d9440633782bca1ff03b47c2501d80864072639c5650711315e04d80bc989f31cc62b84cd189d31ce26b84d118e51236221848ca1fb113431f50fb999a156287cc0f7023d43de06980d11cf543d604b80c2a1e7037c06a8dbe9bfb00dc01d80391bf943c62288110a1df0a9c09750ed8b92191435950eb8f1e1cda874c201044d3d261d88f48a1cf067c0d850e58caa438e1c283f4a1c3039c11b50df862a0c241898af0a1bb1abc12b8f70a1b7052c09750d981ca032a86bc5f7039e15da86ac10f21931c9c39850c784ae0ce486390c885fb0bec17e86310b56) (ReplayFast.packedGroup 6 0x53c0954b73846a08b45b9436d86da1132411c8230b66130a97dc23115dd26ce18e89b2a5f328ec1958a62a5ef29841958a38a5eb16fc10c4fed87fe0fec0218feca5e700a422651bba3763fbc18052f18ace47040dd52ef8dce2b828dcc32d23714bb67f492eb8ffa2012974c1c5044945ee310917aa5cf1d9c4108f7b1e9e190c2e0907705ce18642c98fd6a5cb1704321855aa597178c96552e3a5be23fc26084c308964b861ec8030a5bf11241eb84bea57700bc1b592baa5bb045c0c551ef8d4e47ba619c5df062208d461952db862208b40fe8d84a5b30c241008767206240ba96bc6e70cd21b5a96ac3090d6620847bd83290cc240bc2c9907aa56f20842c992b6a5a70ed41cc51978886465a968c5ed04621e5c804481b8d7a168440d52cf8ed620aa83dd07b1fad45d68ba9031217d4b36123830b22fd2cc62c38b30a26f0edc89b50a98d5e42a27abc6a31ead02ae2d880aaa0b7051482d449b8282126a05ac1dd01690a0e0a98282a42704f490950e58bae43927dcc6af1f713ef602a8fbc9f8f19847e352ad819e4ab2965c5bb25393d461838f50a0ab03dc82a4fbf9b2e3efa93ac0d524e9491e06b9246a59304dc0ca51098b224422614c5e3185120be0f4882ea57b092495e52bb8bea4aea8dcc5df2371087609f821ca46b035491a523981aa48e238bc13b0e2d47fe0ee91fea58f04f40885113819e444a88cc3b922314ace07592b2a563053c95841bf83ea06fa89cc31f2271158e0fa8562a58b0524154523b877248ea8e8c1ef23a145760a9915ca2770b5489d481d8bce207286bc67921ad4b0e0f881bca1ef035487b50f381c243ca877c14d21dd15b632e856c901b04d4406456b8cba15aa175c6a705d51fae1b387eaa58307dc7e548158cea205295fc6ed2099016e023805aa3930ec48e451a3876e478283cc3b120f1143e2cf850e9f9306847e44fa180823e827e3c33323463f1a95ec1ff06660b8a95dc67120e93d5e2a38f571ff502ae89a80ab02e14ae6182823125714a8e18982311b0244f212ac25525453ec60a08fb0a5730c9c4ae90149fe719a47f952b79ef60b8a2c7c58d0b1e441a95ac6790aed410e0fb9042a56707c412052b188fa04b2639c3b918e506fe2b281bea1e303d40a090f086ef051c34f400980761e7c34f800906ed000e073906a800300040018160a55f412c94352ad87da444a955c02307094aa63368492815302ac05485b4a54f0f6c93252a583de074a951c25300614a862f983c90ba216d27f9c6e51fe5421e3579086a53f05ac0b38fe6a53b08c42ff529b8c4e18bc34e44ef95722a742778ac49ee743d407b8f72a533417439780c30016047a113c5e3044d26ce2e989b2a52f20dc8045295898613142218516a527423c1fd43f787ee0fec2ea91c88ab316e42ac529181ca409a79ec4430a1212fa40bc201102d378e6f18f4108123cf2893c0f3224d4a3e1d58361080e492a899c13522654a367d6921d0c7d4a2e241812a9e930534153812886d310647a4926506d217dc20e5135821244d2944c3eb250f023c06780b2a4b30d8492c5285880e4962941c51f096213da940c025018d49fe01d83ab203549f620090f4a4f70ecc0455279872249de200910ea46b025c91a527587d6444a939c6870d2603f2938d1eb016549be20a910ea23f114488f526da03648b63a381948cff1a2c33f916e8c570ecc0ac84730c55263e04880db131e49828bec3e522c5107e20f83929ee73dcc08f512582b248b27dfc02b1f7e074c12d917c8937126c89287caa397472c0ca526b87720e12934c3b50739499e016835f025611741c7526586c60ec41c05263876e12b2930c0db07d202ca92fc0db24bb0fac059525b812202ca926c13d24991436339850d244d49661d3838ea4af12c455d5055826e4154090525582b203940cd5201895e1442893c135224e4802929c08f019e030a928d16f02551b1637286c4a49f0ecc1cc524d81e6484a925c467071d0aa607c812a85430aa4150863ea49307d47c95247a0961e74923488991162224045524787da0ddc00780b2a48b005c00f808aa487005400e808aa4830e9c2038432a47f0fb4059427380fe0204150827305b90a0e08d8275050618fa050c13d2251027e04f80a10b6948f623b922ea47715941c152398816030a895c3b9225548de11180c0a38707a48e152358812030a7dac2b71f6948ce0408089017a00a41c04709806e1c22918c03702820ebc384522f829e4332916c03d01d2022a915c73d02c248a602f873f0e2a02ca913c5f90db947ee20c83c9082e47ec8a45015860a0c9c2cc4f51865207fc8194c4d8a1a4052619c661065a0b247a88fd698430d9c1c34c199866308462684d709b23062619cc331841458e07a90e788ae458a38bc463024102d605a871721cd087607a8269021d085610a858f0439416e2958451032a416c24c5225829e11dc0955223826e03dc82a811ea44303d490fc14108a23ec60888fb10931487623f81050255486e0808d5ca43310541cc4f7d81063df290bc1dd033e06ca90ac415204d448609a9120a42706547d98110a4230ec420a9078a41f00ec1d6901aa41b025c0604d1fa41a347c1ab8d34a41b0d4c1aa8d1aa417028c7f351d385aa474a904c05100a64432528ca5114f20c945314a5186520cb45284cbf8652)) (q (ReplayFast.packedGroup 6 0x6bc3f753c189fe4fbc35b93c10c4216a48c753ef89fe166c2d0918f0c5e12fa9f6c5a9097d4fae1fd83ff079649aa9f4c33b0db147be2f091ee8caf0c7c32b53e78dc641ba9f2c5d326b94f8e2d086bea7c3025c39e5117826a03cc88b53df9ec64f4e10082e28cef19dc9e953dd9e3214b474453db8be6106a300c4270c014f6621585bd0c0147b609d91eca7af1ec41c846578cae1aea5d7c5c5175d4f562769006a7a70e5c24950258982130c3139024a7a317ac27a86caa79f13f42a053cd81f64c0a9e5c5df0bd62a6240bc5ed102d429e28090a6a7930524096539588864212984d39526dd19662e6865926114f0e2c7907aa7834f0435b534584a24d129bac01f27854c4e28583d326264dd29e3c627278b168426253c380e2046a9e0c627097d4efe0ff8fc6a77b053409653bb83fe0c3c9d0903105c53dd618e8f74a77319dc1cb91a52436124a0ebc1ef03ad4ede32b831b16393b2e2ef8ecaa76b3e8416053b399ba36129d8c5d70d7d441e19a85ed0402441a86ec44321b91c2e35185470bca1c2a9d7cf7b0fd14eb632b831f0d714eae7b192cca7531b5c36c85f90a214b8696f92e1097d4e9e0b683d9098d4e962788ab0a7470cd49c253a1861e43b29cfc18b032202740b840c981ca032212dc25904b51e1e1948786a73b3cf42d4936ea7374ddc9b782f1272b16a49ca53998ce618fa9cbcf510ec14e462e786e10d6d200e8188802a71f17ac9be53158b964e3a984d35d261109de13b863e8c373d8c30d87fea13b07f4116909c9eeb05bc7ba93150d9e1aec313862927214e562218509098d4bee0b7825125f54e4e7a78760a72305bc17f85b309890a3e020803f051d4e3e2f583bf22154e362859226a7173dec9665389872e19dc2fb9074a70f0cbc9c24f578bca3d5a5b3caeb165e08b45b3461f8d46187a7eac5bf1fa94e162f68fd6a3ab475455853838bbe16ec83d51958f12465230fd1090c3e204c3c6919590664652884c59522114e065678abb09e62a529bfcf2b1e4a114c70d537d8b920c5483d537b83d608da7b6c31d02de3db29bcc3cd1e794dde33985090db140b6041902ca6eb142c7ad5373863a1af29b8c16f1e954dbe2848fe4a6db0c9c519536b8ba24c82575c23504622baa9a4c0f3026a4d229b4c29b10254d9e213911285a7093c08c82d305154d96118930a87130edc1c453618462178c300535d808601042b35309a6124c8a162c6f105894d3e0378030a66f0f341fd53318b9241f411681fd266e20a27dcc67b1f714be639487b8a5e3136c2688c2aa5df16b431f42c58dce0b1456f52e98cda194c1288fb9208146b612a863e8553194c12782d522ee0a3408c82a8a2eb1914350843d2661186e2ca861b05c5231e1e984c2858b1b9c16288c71ebf0c9c51d48c7918e4bbc2dd82c50dce28ec8ba8a4e978f1bd438748c7918e4bbc32285bb058a0c2435988290ee20b7c3738341147644ec10082310bc64ba2463d2ef0dce0b1418486450b761acc4108a631ef640bc1008a3a891b128c336848c858b0b143738a78858b231c19186e7178e403c0b785371ebe4be43378257058a46b284fcbd906562d925e3d2ef0dce13445624b558ca24bc2463c6e714f22f1c97786e726ba13f42dd864502de231c35988290fc2427c9658b550bc23fa284fd2cb15dd231e1818315269e427c82b88c71e954d7697786e70c8a13449ae504184a2410284fc303213e4d3a9aecb2b20fa20a43f092cb16c94d3e189831515f51bde06a84330dee1ed2114c04b008e08a25e3d2ef0dce191426d84d1178e4d945b24bc7978e4d74118866f0b764d3c359882b0dfe0d641ae82c7032614f42518a8d210a46f431e816f245e0d0415f4bc7a6c22d9453c816f237a4c545e38b17063246041648b92a6cb2d2c9a98b52a6c70b241ac5361a6ba0d0c8078a78a69f0c0c18a934f16194d762dd935d0d664d7e41487e125954d7618a8b2aa6b740c483e475b80a601542bb41c983921d6c39a5359a6b228825b1cb27045a2d8a9acc22d146d41468288432a6af068416041d38342074a9aac3191fe1460683e900323014d4e0b791bca6a305bc8d0534f82de4c529a6d05f03294d2e09b8636a4e3024406b9270a693435408f51cb81ea04f48e54fb39f6606529a3c7b90f3e0de28c0c31523014d1632c90a89853071461453318a8e4cc29a1c15d26830f4c27e84c2a62319242de93111f452cd635382491a12199c59a50b58ca642d299fc32704020b9a99ec4430c7d122627d848886fb00bc1be92f084b7096c018533b82ba0ba299cc5d722714cde104821892bb0c1c4ae92cca66b178c999c7e11fd14cc63318812a65f1f842ff532d81f6046a995c3b707014ca611a835ca5e74bcc0b8532787be1802992c4ff23794c8e8ad83b907014c861e483faa63f00b40b8531da26a05c298dca77060e288a7cbc5d11f2d4c6607580bca62f04047a453158982130c31e85b305fd4c4e31784c68b6b2b6453081c714710fc61f883f30b693a0e7858edd06aa3a0a988c7e70bfd4c3e2cd85a907e90e1e1b28386a61b0edc1c2530b8bc617fa755c19101d63aaa984c1b900614c1e11a8a24a60b0d941c052fb86860bea779c06b0f7a10ca5b9ce0708a23bca59dcb7325f62cea977c6ed25dd4c0e0aa811aa60316a426352ff8b72466c3f390c0a5fb) (ReplayFast.packedGroup 6 0x16741fc8d791952359c0b58633a3c6332a085c1170216474c16a8b3106422cf486f863296630c8460983150c671a5c6ab410b822e042c2d6859d07f61a5c0c9869b0a86479c15ecc91186a136c62e416b87d2308a085ca25022e16bc31d810b05fe059c0b582bd0c66412464d8ced041e339a319c16702d60af408b8c870c76189431991d31f110af62a9855100ee4d3a085ca25022e321c2d7863b06320af40bb8301054e18cc03b806f021518ce0ab854d0b3a07ec34b85871662411c48c8cf911dd0af608b869719ed042e31686390c7618cc2ce86250302042c07280cb20921a5c82941178a9a51dc952811719d218ec3128c872412179c14682bd015e30dc01e91df1afa2cf43789488986f0c0c61b8c9d192a33e45ba4c9d9ec2191c41493310f9a43045b74c3797622ee45a0864326610af6a3b863b0c4a482495281170bce0a345128c9f057a33f465e8269149d179e67485ad0b3a00fc0c291df0bce2cf459584d307f62c5a2f3c5ad0b3a327c15e8c9d07f6349c1f58c3f25e2308a15ec3570bce339208bd2a5190e045c15e860919ed0af6a3e83530c1234ea08bd477241218b431d8625057a0c84a17828d02f6045c0c28f7f284e30da15ec707221a4a9490482bd03f208dc87080eb1efe03e40c442bda41218b431d82f1253e0af403b937aa8fb18246ab4c138a9a2cf46098bb8a54b4a9407681f9046d4a962a78553254a51f49048c870c5a16b431d859d0582052c378819b00ee03a48ef83fb183151f66438d038b4a16743054c9f9a3633fc1068c9e9827304ca3e8d02a9132ccc2668b2aa90f0c5499854838a9e154423d839c9b0336043b3547fa0fa4b3c96d51cfa53e0bfa886c54f0aa6473c8864d038616340aa3ecc95035e2cf27fac5ad0b3a3fd2983c3bb22c9477e2a9855128f9321e2a6854f190e411434d869705aa0ee46bf8d670a9a153c227946a9b07167431286b6990f18b43128cb91fbe5214643869d0776360c0cd91dea4d3341c696820d1951360e2a785510c5a189434e84a324d216942d686391afa14d425f841709de360a643cfdf28fe1bb42ce86250d7e1a5456f8c87260e520a643c54d0a9e2ccc6438c8b25fe0c7c5d654858a9a153c04180810b15520e69485291a4d51fe379947f0a9e153456f82c51646318c6338643290317747f1547f858a31b27efc54f0a9a07e47ef8083048151f647f8f549a3f0c745394ce99a3e33b4674835119cd51ee2a68553258551e61628c6aa8ef15342a99432a8eb1a741dd8fdea417040490554738d3a51c61dd858a99df34dc690835719dd51be16286f2a56b17dc1cb92b4963b194c1478b1c9ce3140c36c4d959ce236541068e7ea8db0cbc1188ef4a8d72e6c6338b2318d64bfc63154699e0a3b1c1068dac9e8714b42958f42a8cf08b411a88e4a8cb09fc16e4f7184b63dc2a31c5870b12022aa30cde1081e3cea79fcf451e7e10246f352a980aa014422192a8a8bf01d4256545d8ce6110ca29545b80ea01c425654598be6015402794578792106a338c5f50ce21d6aa09c5c928254926020924882270ecc089847b28ab00b41cc503783fa40daa29c05100aa124aa28cab509d62b2aa27d2c5219540fe81f80c2a89b05bc9a0544b87d6102c889544986aa0d3c79050a181f2428293dc05524f54ee622193b8a88f0534866544590623d8ca21c32925991c0680a870125b54f5e9eb806aa86b17a4a1a4785861e07fc19a85ed0f09510627f92e2a5df184c359456f8cc615ba8d6c6530d5a16b41ec91ac898f1ab497784c68c3f10f432f861e8d971974365543f8c5e12ec36a543d839e4ad27fac0b907f91fee2a285c11fea1d9a174c7fb05d150ee80a93f326c94b5632192d4a20b07fc18783290f0b1e14a1d8613220950ee7eb860d0f0950e62dd86b2a86f173c9d65435866220040e38b49044950ce0fa81bc84bb097410183008bcf083464d456f8bce15baa18c1ef05754a8e19592a2a7870274018533d8bda0cbc36552b78d5a4cf230bc30705c5184630e86170c220c242c7c3290b1e4f0c95b86b2a85f194c020803f051950b621585bd26c150ae81893d2a04303ac11b4f239c32115c7914d1980963462801d07d20064082a11c545284550a61e683f48b6716cc1fa542781ce4dea83dc309065241ea5fac4ed17e94e3e196938ea84b0cbc51654238b8a3d32a10c32f1461507e2ef85ed16b150762f6832f2011506e7e99008a82707f43ff50d79ff629ca093c677072e420c86b812707a11ba63749412a1ab03cc09a90d4a83313cc80352e786524b9aa0bc5df2011089e1178226a82b142c1e984c69007200c9d054138be2463aa08c2491021503e1d9839ca81b0f4c28584be815302a498e540b814605c2a04c6ed20dd50062e79400a80f19a436f8f5aa80b1b7c35b540389d6406632f9018a803193ca0052d1865e4b42a00c6eb0d6d4ffe118835ca33b19848ce53fd85924a8a36ec6690db934660ee8d18a2a71ccc3ac9152a7f7023c06053f9825e04a4336916ea7ef193c35b53f5869e3c529b8d37110314fce3f0878aa7e3174430553e381e61c229add35b1a110df62ea837c9f2f1ab47cb53d18cbe4f42858c6492161123627d848c9f4719247d150c18b8a43029e0c6e32781206618e816f05fe18a49f18818890f04ec24351ef877e47ba3f7c5c52182)))) (q (q (q (ReplayFast.packedGroup 6 0x98c5b7401181e601246b08a631a7204fc01b854f0aa21c94395872f20360e8c1d38d5f073a117409182930532076468940079ac2298c69c813f006e01443be8b750e5624f40038cb3008e1c0c82581b11a0a09a410e810f19c603c400885530aa200f49e141b19ac224f401b877d14c634e409f80071966011c381904b16ea1cac02885530aa201048f28263021e03c407a803119c60274008cca518264a1a003cb750e5601445318d39027e15342a980071a0a01049058ce301ea043c13181c0800f2dd43958b7d1a46358449e877d00a2298c69c813f006e09a410e810f19c6001c008920b0e0600f43a68ca5041a06c25beca631a7251ec682821d0006338a5bacb371ac21df45318d39027e00dc80d804b1a262dd40448d9696eb00dc6b0877d14c634e409f901b008e32cc0268d5f000e153c2a8839b073a520c20a845d1ac63594291921e8efb0e8c1d783a70efa358a5b7c269038234125a5c08f01612d061f580b68f9b03d43e64b379ac224f606a80db196624f46524b0d819e4fea580c0df03292bee682947b1a452bbe22e854f0aa211842338d63281e357a531c6971acd267e00680b08efb520c6af470d8e1a1df4168493d8b5a16741fa8c568f9b04f408745e7811e48e46b0416b8f2e3fea085c59d0c4a1afa03fc10b00fe0cac51d410b8216298a03fc59d0c4a01fc35b810b0a9a05ac5ee8be50f9a179c03f86430a9e2f846818be329022c023e6c07f021605ac49d893d0b3a189418186b915f62f922f3c07f1aae01fc085854d02d62f74a3d8d5b1a0e2bbc19e407f821615340b58bdd161a2f944cf83030ece20a43e692e5035224f403f863b0c4a2c0430490c116fa0a340c085e6961b267c085816b0a9a2f742a98b01286618245868b3719f92c360b5810b160208d43758be28c1318247ef499f821605ac49e854d17ba01fc31d85530c4a2c04a19828916fa2c344cf4b37835e0c7c5be4aef86322bba57dc30902a62f0a577cb01035e2df24fdc62d0a9a153c31294749233190c9ad42d9a85e245a145c03f0aa6154405180fb006105ae0b5828b05b20c64577854d16de01fc2a981c113f62d0216cc16b05b22dd42a68b6f0c862d2c9ad8aee85b30a2c18f816b00fe15342a981c105b233fc48c8b6f035e2bba48cc2d900fe24643758d3a923301fc57d8bb7046a3f7c68d42d98516153c16c82c917690b662ce86250d6e0b2418e82d883b3153c2a981d8851724646a0828b02160cf216ccb8915f63424375878b176e1f848cd428b923201fc69a8b3702160a2c164891702a50a2e31d8d350a9e1894144828b1f060b6259bc05100a62f6a48cc07f0a9a2cdc5d8801f00e220b448c811b19752ec659b8b0d961a245c57d830702a62e22586c311060a23140a98b0c966f05ac477863b02d616bc59b82ff17620c245a54bb18c4a167435f816b16e92cde312859d166e1afc5ba4b3780fe18eca178309253e2d2a16cd0a117b505ae085854f0aa607640b5833d1a22071c5e882d91a820c1c59b42d98a9e154c08581d902d60cf468881c700fe34dc1648bb505b20c7c64b42d98a9e042c2a981d902d60cf4688854d038e324c96c8bd082d7319c0b5947b05b2071c2a7854d192618ec2d782ff00fe0c645da8b3713f70b240d78cfe85b318ec2d7816b05fe0c0c633822b0a9e154c08581d900fe153468582c9063a0c6457d8bb517622ee40fe85e9044a0b643b7416b8a9e154c08581d918ba042c2a7816b038e27ec94f4c6780fe042c6338c87068633bc69091bf043e32c2643c10b0b5e18ec1a1830098cf153c2a9810b03b231761a18d1097b7334414c8d0e97a329cc0e38b4a96d3113c22b8cc8968b153c2a991c4939316b42ce83f48ccb3d5460c416b927a27f40e388ee80ff042c0fd869b0d2e199403f91d91972521480e82dd02d60a044e4863b0c4a3e1c2a149c98b5a16741fc82411af2359c654926907d22c5a0b5c16b03f6042c03f8cb90a9a154c31d81bd1f1905ae0fd810b00fe32e416e91d9290a407434b869b04fe2724960816a939301fc8ec948503f632e480e810b05ba09fc13e82630d2e15342a7904507461a6c2a981d51a0e27246bc8d2d23e603846bf8d171996050411a8d18939301fc8ec948503f632e480e869b0d2e18cc63542f99ae6337a0a9c5af0c76473a03fc6970d3601fc31685a50b5a18e42a78051009e01544fe841b091e265c81589c880ff1a5c2a7810b0aa607ec0ea8d1700fe054c34b869b0a9a15449358b6882a71a5c0fd810b0b5e18ec2ce862502a6519435c8343168a2bbc5ba82f9062a2d2c1928d4080ff1a5c0fd810b0b5e18ec5ed807f17a251941a182f918b92f4634d86970a9e042c2a6855124d618cc5e84bdb8a9e042c2c381fb1f4a2f6c5e8cc67038e2f425edc6970d3615342a8926b0c651996332810b068519963328bdb0d2e042c2d78faf18bb45646ad4bdb8cca1a5c08585af168a3ebc5a583251ab5045e34b81fb0c5a15342a78625208a3f3408b46658d2e1a6c2a7810b03f60b740ab91db0cc92da63198b5c8ccb2eb46458b690cca2f6a61bd0c1275e4b32085c10b190e1894375859d0d6d304e65283eb1ac10b6637e8766822f16942ce86970c15042e0858117190e16942ce86970c16321c2c382d903f603ac4444b3d85aa0c82598cca31a8a0fa46a6416b8b5a) (ReplayFast.packedGroup 6 0x1dc03d823f10be26c434a8451051d0dce82c8194851f010c22b8ef884530fac77b4225848e441a109c06d03fa17b447b893f1b0a0cd481987608067217c0368599065e0a3c0fe85ed045a24bc9c388350ee208944f18229206e1c1c01f803d0066010402188b70dd60c0c75b8e0f1df6367c695881f03ca084c067808f027e3d641f080b30e261ca43a7869f022a0dcc90b49e3922615ec4ea89f7038e24da497c65d0cc216642bd890b13aa24ba2ccc28f00da08b442f85990cba331463b870700821bac2bd8eb7035e278a662c57b13ed1666036828f06220cbc2fd885f270e20d441882091ec64b6c2cc8c95198a236618e88b6851f0a3c42f88bf116f173c32788d8851f217c14788be912709a4707428f863e2244181806d065e15ec45b8ffb10623d8c2cc831d112d01b642f88e9112601b41478cef8b9e194c46cc6eb0d710a3e42f88e9063e224a036c89311b2217c47488e50bbe2234147831b11a24efc036428f9126223447285df11b2194c01f8041051e3ddc46693bf11a12366329803f00820c0c7bb88d1060e2232449c8c911260c4444648939126239442f88e918ee23840218cef11b21bac79283752026234a677c85f11d20c74464885f11d231dc470888d035e171446894430ef73dec3bd489391b217ec464885f11d231dc4708077007e0104021807b047e22340d782351d66115c6fc485f90be00f402183fe90cb22347ff889290bf217c26d88648cb3136c46c406d93aa233200ac06d002e005400d865899db275448d4ce78ba22272672c5810af6278a671c5d103a1337e45f8c77116933661638d8099af1baca1b4cd58082010c2ea856699a7177c2ff4cc98bbe3fa2662c9eb0b0227fa49ec049127932ce2ef8fe91fc246e2479c31d11e532c60249034994b15148314c9f8b6e17042dd935d13cd32761f492869937091c83b4c978636415a16cc917049e0b6264ac94918ee254a649c92d18ee24da648c5450ffa1d846c24c8ba1820c2c9d94c898dda4fda643c67b0ca6093c95b4c7f86ea3d7263bc65527c931c618f828f8ca6093c1474c6790d213d44314c5d90c613cc4354c4fa50e10248284c2d817a0622609cf5b20fe0e7a5f2c59d07ea2cda5f1c453224d2f862d6859d07f92f762278a7c883f107c406406380be018c5ee81208393072408f4bdd8e6a1eac1c74bdb89622a825e8d0d324b52f0e07a921297630e9c80d45e79762179c67a4bb981ea1c225dbc1fb20392ed61d78433209e1262003c0070a9a15449354bb1809a012c68a4b8f962630c45c78c2d25fe30ba5c4d34d24192dd607b91ec96df098c7e0409b8136039c0634b4583f63e92592c535229d2bbe20084ed270124f609a93e28efb12c4233873c8e3b052c0cd437787520dda2f3c2ab16890e862e086431af500460088d77081235ba145ccd90516117c2308cd4851735b42338cd68217052c86640118816103c6b54007800e33140858ce3002205cc6784011874235940858ce3051632cc0038cc501a205ec0bc8d45194a004404785e70e3a02c21d0c007198a042c67181791279042e08583a10efa0a2c6598d65096218e42d6815d098a16946b0841d08162a4a49ecca5051632cc08591dd1ac2304c6af840922250a2e1d0810b051635943bec5331acd0a2e6b0893d164a334c577804f000e33141458ce30742146c82a877d19e12c966b0804f000e331408583a10a3600fc07c8afb1fce3594046809b194a304c06d80b30e321ef49208d5f0766520a0d8c1210e6e1f4c24e410b9ac61df467881450742146c0038cc51ac2037c0858ce3036205e46598ca5182647ac943410b8b3a16b41fa8639000e33140ae84c5164a06140858b37966e2dbc55584d315412dbe26784db15852cde5458a8109a229f2592c3a10efa33c46b181450a36329460992708efb0e840038cc50b5a18e42d7863b0b3a05fc0b98181098a0ff46718d4502160bfc6098a8b1ace14dc6b284b106122faa1d0c007198a1df407c814907422dd45be803f23be2dba3bec3a116ea2df42d6859d0c4a334c5928b3716ea358c0038cc507422df4592877d19e214ac22e817b030a338c65280d720a92df6316863900a201542474b758d2a359a3bec5ad0b3a18943be4b6f807e16747f3811b1fea44e460c4b378d7e0fd460c4a63989e322463284c918fd0e861d08007198a055453143a1800e33149628cd3007e358c1d091df1eaa01540b98d5f19e2118c2958ab094c7001c662803f14c6517c8ef4a6394c6144c2d6859d0c4a0fd4a028c188743001c66285ad0b3a18941d0877d19e10e860038cc5258a334c6b18a630b3a153c2958aa315762ac4267846315060e846af4b25800e331401f91de8efb05fc0c083fd0ef92bee07c922494c735945318ce3096216b431c84bf000e33142a6859d0aa6189457d91390d7e07040c08d0519e214845924afb8b5a167457d83fd0c7212fc60c4b2598e22e940d78b2495f735945318ce3096216b431c84bf000e33142d7863b0b3a18940bf818519e2351417f86bf0a42301c1848c7694c7001c6628a6302f23292531c007198a16b431c84bf0b3a189405783fd02f61df635f8c1883b3148496441b1809e0a2a008c211041e2bea003c00714c634e40f381e515f5001e5318d39027e001c66980f30362043c59b80108363298c69c854d0aa6)) (q (ReplayFast.packedGroup 6 0x53490e9131025204bc242916e8bfb1004577938109ca2b122fac0d117850e3e0688b8881871c843d580c3001e0e3a2e6c361074a0dea2ccc1590a6a12b4343927308da0a0a15fc2bb21720afa2c5c4f5155d0f8e10880b487c3035c92d43df8bc21f8421185fc86b3318c3808b5c85b3079c09f8bb880fb192c18581ff19161fbc1a58c3680f701ec74a834b1d1101ee1ab93f480f332fc5674077829a41cc9fc404382760482020c42b08462fda019c01503f2022a00dc14108c212743e4880c802f00ec1f483ab20e100561f1801b0ca60104021801511a20f84466801711c2456c2e683df111a239468485790f16238c3f085dd0b31005e1f1801511a20f8446680170c864d6c4464015806600541f1801b13aa01ea019c03307be0c9c00b83090402006c3298c9f00f21d9c35986130c8a4f4c3c587e1135a269c2f18598806700cc1f1889680670f8c00d8033064e0cac6764033806608b400b831507c601dc4a486431b0201f44a785e31fc501f600d82c7285e093c00a83e300f70cec3624077806607f41168017062a006c03b80790ece279c4ea892d067a339203cc01b104220ac7bd86ff05c60d6412182c7285d01de0fe8017062a172400d807723021acc1638821285e3dec12182e280ef00cc00b86450c86269a019c077064e00ca03bc0410086006c329915b0b9a33540fe822d002e0c542e483e30d42253c49f85e30b323f8c403860f0ec64644a0940338082010c00d915b0b9a08b400b83150b9200cc03b935b0d6624cc415824f0dfe1de4a1740778082010c00d915b0b9a184c9e9878b13aa15e481c89330ff227d2019c01b0ca608b400b831500f100561f180170036194c01988ed12ae0c24193807707b6231411682d913e2005450180798bc616647f188070c264f7a03bc03311da006c329807900ee01ec03e897f19aa411c16c822d11890b6601988ed07c6255c19380170612006c131858b19b20b622c5c01707c600cc4ab88ed25b224ea1f1c8f100350f7ea3383df11750f864ea801a802f005c440426d9d6e383c1358eee83a34d7c89e401b802e2204429801b227a20a43f092cb1099006e00d887a807f19a43738ffc8037005c00d89130d422324019891700861604372857b1212074448586430ba2181c2f488f7112207f4116831526621fec1f08efa8037005c01985810036281c47489eb0d8a192c45f870125b606bc18889530eca0ce43b9826d126d006e2c0803300f201dc03d807d007e23b4823801b118900fe2c0886f007e196436283e309b622921f1c3130c8e1c0496d81af09b625143b283390ee609b4491403f802e1b940e885d10d8a191c2c08ce711a625bc189870125b606bc49f876506721dcc1368017006624ec48e86e519c500f696681af0ef5006e323947e802f01dc03d801707c608fa00bc03f07c6519c00b801b007a01041feceef1b3e084475b43e3803622da01fc01b007e22dc45d403f8036010444686b119be005c01f82310b723bbc7078eb726ca09ac40488910fb64ce444e8fa31149005e36f801680370c7c00d43dfa8ce08c4446433d840250d2147c20d1d75006e18e885318ee216c42688470e0221ba00cc64b2165005e019801713be31dc4f888ed118a1c1c116801b003206bc48b933918e233bc82b897f067a4564501842b1de1006e01988c518ee27c4476831f063a245c3808956803300cc47688c5045a1c1c0208eaf060e0c444ab8c97122d005e37680170b9e4fda00bc033002e23b450185e312f24afc4bf85c3051e1bb43278077007a010c03d86bb0606231411d81fd045e366c69283e31922195c48b401780f631dc03e864f0dda4f04334858b1ffa005c00c801b00fa17d483f903d0a0611341cc8f8f20ea0ac42bb428f806625fc1ba89b884271714648406d8be613f48cf403380da00cc487885f10ca27541098cdf112216e4a1d421380da00cc10082df121e08c41478c770bda16fc1838f5123121d8440283bd25ea4d841ef83fd042625ba1fec03d00860ff2432c03300da243c1478c770bda217c4328805120622d44978c92920716e49b24865806601b42f68f4f1ea22192019c06d121e0a3c2f68033192e275444b891b1fd63ffa019c033108d23ce32789b0806701b44878231051e193c03b807b006608fc479830306224ec448189b18dda1aea481c8f7007a0104481842b1b3a084475a48f3921e16fc03681fd046201dc03d8033047e0a3c2f686a3007a010402188f31d5e36647738d1d136206bc97683bd07c223dc1fec5d707f926c6147897998ee21ba479c28f10be23cc4bc831d192923ce479828e92f333e4036490f80660a3c63b806d13ce25e44a78c97121e33e445d4979851e31dc01989e700da25e44878701117525e6019806d0bda275445d8933125f0c1c9df481f8b720cbc2f6929d1fc23fea147c81f006601dc020807b125e08fc1478eb6925f217c01989ff046201b240fc85f006627fc0368231051e217c4978913103e22fa497c07700f600cc11f806d10be27fca3686c113aa23c419e481f851e217c01989ff00da17b43518077007a010c03d81fd0b7e06bc11d89eb1df6367c69586510b323354403897907c21ffa2ccd35d0b6e17fa147c85f006627fc036807700f608fc118828f1362010c01f8e090d2a113c706428f90be00cc4ff806d0462) (ReplayFast.packedGroup 6 0x49e33c85f70eb6049a138c5711f05086e117930a842b0fbc10d821504e213444d288a3062a2332138c58109a226aa10ac8730bba00d401c8271062a08d410a876b101e3fa2138c4d1114509be0f982dc84370fbc2ac821b133a191401a88db290e22b210dc87304de2164138835b119a086c2ae86450c8e21044db845b12fe1b9c9f7802f03724c8a10dc55f006a00e42e481ff20fa4b3c10d455f9146136c44d455d934a136c4b6445b91fa136c47a435b8cba1794194835b20f64df42e3889a86b73fec4188f6308b509c6138865d0bca0ca47fd8833106220dc3df8f630dfa1bfc412835b08b7184c32282e303fe228a1adc15d237a13847b7861106524df4474845b06b61bc445c445b807600dc24a845b11450d6e94d82c706b6064c2a1427184e2221c992845f02ba21e4425933f206250e2138d1970072190c3228647108223f44cc89b7134a25fc373803f09fe06e44c08687071a3b12137c8391276157426d8851108a19140b78035007200ec01b85c921da20a441382090f7e1dcc10a821b04de09c42c9861d0c320b1c1a5845b26fa1254162929b211a130427f897c8abb00d445188fd0c8e521c46b455986060c5418488ad107624bc44a445f8cd21ba21f7c87310fe0fbc2ac92bf007200ec01b8c890b42174c44d88b30c92133c85888ad0fd21fc49e08fcf1e9e1eec3e088c3115240a422f856a8ab3228c1f7c7e7280215642af9409135600d401c8235042a1d943b087690fb61ecc2ae83ef1e9e263401f89ef0cba4e1c46f455fa57e256a2acd4010abe4afc2e28975046a15643f3c30311e5156637692bf006a00e401d82150eca1f6c2ac906f12d9171626788f3006a00e418185c50fce42c43f9876b042a08d44e8884312a625323f3c6ed27ee168c83789cd1032251a2e2c3030b961bb401a803903fe086c3b287610ed21f6c7bd87b32162342483786ed139a279449583ef216e241a2afc55f0b8a50044d545c58dda1f9c83789a48abf128c24a92bf007200ec01b89d70c9217142af87f10f661f0422d843b087a10fc4b089bd28023da44e183ef1309275e95f940907125004376803b13ca08d477d8035007200ec76192b31b511f9e2ae87e7233515762dc855c8ab319242ac49d5865a3fea1f7c03500760efc2de842307dd1fde40e87f71f89122607e930288cb19b4244445f88be119422d4907920e2634123933b2681157601c803b0ab923362e08767199a00e401d86430abd088611088cc93730a649a449b1a3fe09ac3a889ad8e56002200ac015253d054e00a8152822f005408b49a7802a477a4d0c01528c525fe00a944092f300548d6496f802a49ea4abc0151ee1049e00a812692a700549b8494f802a4d1212dc01504b5252e00a92e0929300549db4945802a3ee249fc01525d124ee00a9354926f00547554933802a4b8a12ac01504a924c600a9042925f00547f848ff802a23fa496c015235d249e00a8fee9247005489b491d802a42a248dc0151f51245e00a894a85af005416b4913802a24c2487c0151821202e00a880a921700547a543d1802a0f42484c015124d240e00a8f9280630054018408b802a022a114c90307da08a2481cd9d07ca366a47bceeb1dd210246e648f19b4a083475f48ed8d564e622b7c56f0fee4f42325c6f10a7509162a2864b048a2042474d41b2871217e026885e80370ebc00d41d981ae07621bbc04d06ed23961288b1c91c7170496a48e18d822bba46ec5072771234e3298f88801304d400448d181ea4812466c0d1241923263398e7085a7194c16948c58ca6425245fc653210d22ee3299178916b194c8c242898ca60a22452c50928b9158e32985628c47188c31286270c420a0a44ec5d127d51c2e32e870a912f0c6497d4891a3c23e6a446c6531f0d222e2df9192815716b4055410f802a0eec0fc8c10802f48e4293934c801303cc087400587d2002438980b3000a003c00b488186ce49aa43dc57510df15cc7de4865a43a44ba2bac6530ae9217e06f8bb090b704d40798467018647c200dc5230035215698d884986120c5450747fb9d220d34788458f8cbe163a350c01502de46bc8dd45138bae3e7211dc04f00aa1a8420c888b0476144c436886900aa013c1e9841b0be621f4a0188351062213c3f0942d10c21c1c3fd88851ec63db489c832f10922174966885484771a847b5823b10da2184265886a90a7193c7ed484d8c9e1afa11dc86d0d423dac11d884d099a2c22426c9a109ae275a11dc04f00aa1a84383802300ea0f249fb90e50d7e0feca2c8f6b111601bc0398185063a08ec1a086950fde219c2648b7313a608c446e401d80de007405e47078b36168420d46a1911621b4350886109aa219a350c6a110da1c1c3fd88848e0f1c1c0118075079a175c87146a18d42211e43687fb89ae219a3f7c32f109d1a86436870700e201bc02a804f10c613b4442906f03361fbc28b86a10a561fe634a8de28fdf41bc02a8051088619b434a848e8f57015402884430f551f262e991388f5719b4247477b88c6378a383c70710d91de672884091ca51c86038806f03351c1e43584c910cd1a8602a804f1d46370c2048e9c8d1b14a47514687a10a46f48cb907920160ecc1ff81750a791a06811841923fa4522146c65305191966346868122dd183e0a2852b0329181e0728f84890b))) (q (q (ReplayFast.packedGroup 6 0x3446c449bd9dbe0d3477849b7896213724b6c96d01be03446e48dd5137236da4d5c143026e37aa4d2c04f01c6022a302d0f721e6373a301c1970332022a2c6c6050b1a180a4cfc52d1e0926767718e7f069a3bd24ccce7f1e0a14b46e98e7f1c1e17d4730498f846a08c4574498d8b3e16c41fd49858ece190c87d41c9839208c4572422b84563c741aa83511d11260678c83571d4925fe0698dc0914724f47168e27027a228a4bec0550762022a106c14d055604b205bc20d016d25e60238db492eb03cc091496d827a3ecc08a4961846a08c4447494d86a23a32428c4830261212e428884a928f05649314945901a1cc488b873b061a058a47ec3ab131d23c61d583610b25216e7438e7d06a23a3a13dc65304f618fa303cecf03be3b8a1b5c2a727790a96133826b1d710a3e8a385cc84e7053c4b7422984ae2512006c21f0019069e16a906681970e9c203885a815b25341f583e51b5100fe36f864f0cd202b435b859b0daa14d434e81fb02ae0b1c2ce86a90a0622b496b86bb20de4e4495f803f0cae06640c1817703020c7416e824112060a4c15080cb1842069c114894d01c2251c1f588f0834f069c139893f1e0909ce0e48a10834f2e2c5a68be72572305a056c6df0cd2193c35488fd051e055c9c886b720de1aec2cd859d0b42168c2eb81830daa1b5c87f84850c0e066c05686570302020c040806f019a09cc0e182dd0c7e0a4c1528c21034e246c2c7916506d60e642008947142251a40e4895b9b3e49d46e94947928e253679a83ed1b59251e4a383e51bba39a470f8e4d02823dca4a3cdaf07d23cda49fcdd308123c02495cf3f0816101c6ef428f851e1b7c32786690d3a1adc83785d7071123f636f87f38c9e1fca147c6df0c9e19a414788f58dae166c35b48f19b1610246d5428f8dbe193c334869d02b21adc83786bb0bae40ec0cd8183063e060404081c3051e3cd46d68ec71c4651a478c826907da2bca147c6df20de193c35b86690d3a05640cd80810d760c7c0e180e5019a0c740c086a90b3a0acc0c1903b0bae0c8c47888fd051e241c49f820d1bfe38c449588f4927f1b7c14789071c1e3bec49f813f000924fe36f86690c9e1adc2cd86d50d760c0c2eb859d272241a434e81930d52163c30a84750082090c0ff82e31ef61e44495820d06b924ae22b8ec2851f0a3c771490783ca079c75b48fd87d62842002c3ab000923d649e913307561cac6ee8715251123c66c88d8f1b3e36846d481e70756115c49e43fd9bae0d446ed420b87fa082c47847759b663884712840f1c2636cc6f88def1c0204e43ba48ed8d4e08042f192eb26c12386177833a91bf0c3c0ff85c925de0b8a3c2c23515cd09de3298276836f17243c241b580121cac38a8751036e06d4030899e91bb0f941d580db08661ee43db879f20963e6491f48db874e492a0d8c0f7075e06c246bc5ad0b4a106a466c409246a1c8c1c848c387564d1c21948b98aca3e82459c0df07d607643a087430e5e412c89191e8915b45bc8d8449b88c603cc24d458f82b212b22b3c247060a191c2c741a38a9a159c5aa802b034643f20d7c1af1b0a33748584261804e09820eac1a503a922a65238a6f143630dc56348a39c7a393c7258ded01ba01341d28bb89137172c01e48958cc2197432f8bd2910f039c045477585323dca1adc35b0eea2b3a43cc56523190aee028805305750986012826090eb014c0f7808a90b3068c0e048418a362102428c85109ce13ac5ce4851974a13c45cf484b975a2ea42718ba28eeb4e9455d401980321dd47ae404180822fe4606404180822fb42138be686b32e6c591835918010d6e425835b1589212e27584e7155d21161998a3a853f198414f4843a3aa13b42758a9089df3174277484191c2139c549483b863a23ca41cc5d710a5209e75e8f0b04d23852129c2530379209622188ec8fe705dc35d47f187ae25e23f3c24f05aa0a323e0c24700f91efe2de842b0c091eee2ef81ff046a0ca41838f510ab2442c40293268c3f1934123861e8f6719a44b3903d28e51dce0fa81fb05191da6383860a8ec3091c652475b898a03fc08d475981e64812365c0e524291a1e09d83a908c6127233cc5bd0fc24c9c3f141b1827606c230ec0db24b5049e2218f670a0e049c46e46158dbe31322c9d26107d2455a10bc0f702c1072611a822d16a106b62a686510c7d06ae12b865f0cba196c43b8ab30b26187456c81ab06260c0c5248653123906ae32e861d15b2164c51a85ed0cbe2acc43b81c90cc2185430686a3127e287c52485c920fa07f4801822d290e20a441087fd01ae025410487711e9e085c38d9037201206b40d581cb081a1d648fa461d8cba164c32f8ab310ee095c32d864f063a24722c9c65d02de2afc553861d15b20c742c9461d8cba17162688aa68b27193c9d88571899e2a1a0e4c65d065e28d2060c24f051100360ef91530e3e0304005800d039115ae0aa92628abf033c9a68b0c8abb1794365455983fe177c11a939725e9116e43a91fd26d50fbe309943887ab138427283d507de41fc22d86df099a2a6a22dc4e109c6073c2669407156d0fbe27083d509ca2a5c266940715b10f561ea84e715b5074e0f481d287ab0f5427384e515390f5627084e7039e0d6e2718ab8813f027c05e41cf8cf217dc3ad92b5039e049c48d83d52105) (ReplayFast.packedGroup 6 0x7548378ada804f19a40e486ab0776163c34a8511275217e422680268bb3215478e444d87760ffc8af86d115d2224203ec6690d1e1aac89a82f5067245c495d844c804f19a434a93a90a2217e434781c90d5617ec1dd84ad197244d42c79155247a1b445748605015205c49cf926b089a009c8b882431e8e17640de81a710ae51a4056807c90af02b450846d185e20642302c68f0a9a15e489a940b0a222ba4054940f0e0d15fe81e9431157110965518acd09b62a0a1f8c6530c9e0c8217ecb09137909ce8a486d6842b02b41058a10839313840e4827309fe141429a83f105fa1b443558bad042a443c34788570911085610a86ab175a19c4347857f0912244c05d8856842b1aac5d685fb042a1a3c0fc84891f96215a10ad2c5073e08543558bad09524afc0aa86950d361a3c2448857017621d447080d312f2146c16b8605032a1d043a3905d11ee244c0ed926d10be109473590f51bbd23de433886b09a22212470c69b01a63e446e28e891c5e2a1c739485781fa0ffc0c682790c7e0d9c22642fd84e60fc4962850503921a5481e839f0a6a146c1ed85fb257e4b5c8a491fd030a0bf411c914310aa3bac7748e771c7223dc1d3934a834717541be81a2838f21dc0e3885687e309cc25584a903924afc33485350d2a1aac1f89225212e48740168103035a0e144e488b512fd0fc62fd823904e614d4270850518c60724887851b19221b4c88786950316034c35591431a5a26647c88e3f1cc22b9491183f105262382648c6950a3640f41cf914301a639fc71f8e611ba63c0478292c920be48d2645d1a307e10f2e1ff85d720de0fec1e5838498c709cc29a81888f9b04d409f8e428e532934506830f147909ce34d85fb1efa455411f914f03921a548268c6323fa09cc2888f6f0892493c54b91431e0a24fc4cc8a9b09ae2a52139d14f0bf608fc06984010bf20f2420d827312de04cc0aa91430e3f39fc7308ee31c1e38fc6e98f7321ea1c7c16487290f99318e7be914f18c6072263bcf6f07fe4cdc22483b7211d31c6572899898c70ffc2b5818892ff4b1484b90c712fd2d2e5a58e0304ca37e24bfc3210315181609b81431c85034e302897e801b3c1476c8f191caa378406981390019253614e82991e290a567248e37052a390a0e4c94d039213fc4798b36929b17ec8aa8f7d047e072434a89df129930b650c8a1b099228524a6c1c91832142c7be914f0d362532019c0eb1f9601cc01949df8c9e1aea115c22b13bd2ec60758032973b14b493641c9839219a434a86ab173a13fc59b8d8304c12e760e48a9782aa22a61dd84ac80fb28fc54b8a1100fa2992130c64f063e12220e4c695039213fc2828535095212ac4548261031217d6075801d00650986a04851b2316062488782611d4a450c6e78e0b1cbe3bdc22b85f484c30984572823514322c362678a1095cb383c22b8efa91530724211c4ff166d0986547842314f907262fd91551efa090434a91551efa2ec43348ae526264ea42fc84010d56318c01f93f720de0c7c18e8189173a16846168c57083600a4012896f089a04cc8b88261052622a40e48f0491530c8c586852d11512c3687981c9161a36fa631c69515ca4c4c60c4bb18bf6153c2a69470973b48940a783bb24892b962fd8f7d22aa090434a8b9d16121a6c16b48a39cf625fc57288a309aa2baa18dcb0905ad07262fd8aeb131e132c0e441a78636069c5d8409f8b5203ac04f42d793023c1212dc2d704b621d41604b0d9c523dcc72b48a39d2e37d458688a298bb15fc0454c1789ae13245614c11862a29325fcc4d714292f9e1ff915f07920edc4488363082d2f4e2eb83fa950f04e454341b986762ee43f3824f0372475a05ec09d01792ee618c8bb186761f9c12793b4975b468c4e443cf87fe00a41e792929747135c5474b9f846a2c6a56dcb0915b6296c53084d914a52e767be914e97170d2c73b42539f3e094c1434b8984aa3e7a5b9c0f927912d2e5a5826b04ce3ab24a6c94d1613275c584842315292a1e14c800c92f301244bc46cd876e4c12263c6cd0c76169426382f10db91b36355863f0d9a0bcc98086dc93df07e444348d7a3ba235a4a6ca87129926ae4d589ee873f0ecc1cf4b51a48a490c0b84b4d87a2106a5a5ceaf1db609a47024b1d941e0c3451149bd9d2626f41ab834f1e252c3674281e51cdd25e6026897893df27bc6f481391be52c264eb8a8295df00dc01c80351b192ba6014931e95cb37d474c8e591d3627bc8b14adb95b63c4c72382991da52b6e56d8e41052a38d256dc297053a3b322d9c5a30b652ae633a82be9567037c024813724fe48b2543ca871e1a0d5476f494d9cf625347424a7b809229ea302c0dd0c0925fe4bf8604935704f44d546cd8d561b34176863e92ff03844bf41c190b207042a9863e952f2a142158ac6950f0d4c1ab8eea94f701340258e3294931d340d94a1f81ca1c72503c62f244d280e8668e6093ff10ac213895893ef036c0678de093eb00dc8fb49f1811e48e22c9c3ab0b2527be09f813d026a38aa4f5c3ab06f5279e6d68b4b1bc1279690380b1011e3772443c04f110d278e92180bc9233286c5668a6f158e246452d49df9cfe3bbc1a98ee293a30a6416849cd916a4fa24e1c9c313a227324ebc42b084e29ea4e8c0db01aa361a4e6cd93019e37024e1c0d701be)) (q (ReplayFast.packedGroup 6 0x66c22184c50b421a549fb419b80f6306434a82b081570d0417e407b8cda17ec22e8bad131a0ffc0558c77266e4e549bc85d708ee1bcc85681770642321c13b833f00f502ae8a484a5015649540cd83c907ee106a0cdc3ff131a2eb433684a705e2066c23881c306421a3c86193f88387194c13993f883371a5417884a70156066c037925507fe263425283cf22922eb433682f30daa15fc2ec84450aca0df40e18b1b2702147ca3442f38d2a02ac0bb898d22922eb4336846d0da21b5c17982ed22e10bce8a4866d0d2a02ac0bb86d10dae0bc41ff898d175a0c84139833a85e31a5482640ab8d1e02aa0b8c521270102ae2fd8bad229212941e7898d0156062417983ff0cda117489a817106320bc4217887908e201ea179c66d0d161bcc89a817105e20bcc23a86dc815719b432785d707f60c7405581888f67450c1cd407b80f60e6e75b839b11263b8a3bac321116a0cea3a4ca6909ae29ba38fca33145a132451846d188da3dbc28a439f973e0e7c78246938b364fda207cc71130214b420744939b061aa413042858d1e124a13ccfc108e2194c14282790c7e1d2458d4493a2e209e42444445a61a472422284928c0b420493284928bb319b413b828d0c7a445412a459fa7ee166c2d0841c8aff19b43138b71092515a635493f70b3a45c22b0c07b13390e6e71f91171c1d0df62bc837d0735141620c8d69089b16b42d2841c885f1abc855442396561324591440fa39a08c41ab838f1cc50e7e49f839e842f025c10b43fda64245242cf8be6873f26ac069871e85b33a7c6fb8e891d4a396c1d382d885ef14b458042b184a602b41ff8a7d05ee2842136c0db17a1094e83783b707960e220e1c4111b62379c93a8f4482133f647f08cd2804f07c401340338b7216fc50e402784a6070a006c695004e3de42fd8239001a009c34a810902fe00ca084c00d02121a54136817b06cd09b600681730213009c34a90170b364fdc2d484c322922cda054c20b23f10036054800d029e1a5401386ab0cd2405c095802d020a040c0d6930d261d02a60068695004e405c917859b0b524fdc2618c1901521502006c00d0d2a009c7bc81090067443c83f839f1ef215042089141152900362fd82390d361a5408480e902b2060c2078175004e0f6c8a786691ef2405c2548c13221e4c3c15884a910ea0034495851b10f209b448981db08460e9c01983fd1ba5108e78b8f2706a23c02136c96104da23ea208c92b28c23cfa207c109004e05d434a80a887e315045cf436d81aa03846e94033925603543ba803712f21dd421987b90f9a1a7a006c03300190d9e34d822a85ef08d457241b981b2036c78241098d36009c34a810903720ac686588c506764292139c2770fcd06e633480270d2a405c2d281090ca609cc8a481b884ef09dc1b3912a84e71aac0a792508373042434a8027063242940dc82d5067506e60848695004e0eec18c8653202e16942cd90a50cd241fc4e68bb9037242048e0425b880e236a084c0270d2a405c8a4913f0211085651c8a2909b628b20eacb091e0904260138695202e166c9fb81d5004e1a54852810903220bc419041d58776163c08480270d2a405c0ac859b02ee066449181d5231a08520eac58516aa008430141c9815a3c647118f3b1e6a04fc8734109821206220d1c40f1b9d042634a80270153405c2d484c3007e2cda04ecb4921d1009e0e4802702f202740e4802701f6055408d80a90ad60ffa054c66909fe12a41ff83cf175a1fac45f8170813b009c0e48695152e108c0bd89de8067395476c82991e31009e0e4923d004e13fc054803315d21aac334809d02e2041c084801f095612a42fd91710b4a521496b825b067500ce34d81c9004e13fc05481d502fa14d433486ab0d1e231495f8695095612a42fd80331e3a09cc36982f71916450c0d1918d169630445064273839205f42fd8695095612a401991432289075634a802709fe02a40e4817d13be2cda054c027095213fc33481c90d5602a4349827303aa2eb41e7931c83ab009c0e4827301521a4c33486950d560ac41b68d83067644d40ea82a086db009c34a8535015209cc1588191167a0cea158c4ff05624b5a139c0270a6a06440e4869509fe0bc496b859b229209ca158c59b04e74fdc59b40a9804e02a434a859b27ee452421140a9804e14d40c881c9004e4b5c17883f1004e14d40c88695004e14d42fd80a913f635f2054c027039213fc96b82f115d212a433486ab226a17ec2558505249e02a411c8027039213fc57484a902e20f3c9958535281612ac28d923d0d2a03bc43a80ad142208d46ca8ee31d6e383c572826912d902a60fa8b51290a02a42b08fa1260d02f60ad84ac80fb034406b8d8a804f1a540138f7d039202f4826817d0bf60eec2568cb90b1e1a6c7a382b104e601f2158d04d02fa19a49d4827382de176203ec6d30cd21a3c3559135013a0eec288817105ea01f48fe91711f7a0db420d41d589764bca013c68f03921aac2fd83bb095a32e434d923d0b1e26ac7be91550d2a009c25d850b097a45c481389c303aa1b4c17a827323524cdc1ff83f70baa104498693071e8e15a41af82b11f422bbc4bc891927ba241c22682d7084e10bc9eb444d9e020d5c74f4273877612b401386950d36163c28585fb1e8e0c6a0eac50b0cd240f4139857f0f66) (ReplayFast.packedGroup 6 0x27e1f480ee80f3027c01e80d304c201e2055c9ef0c15027e01e85ad088a3cf403cc23b134d00f601e9401015500f601e8aa3007a027c055826100f242b415e8279159a07047e9828484f3027c9548278850b1384814857b159109e604f80ab04c201e40b784430d5a249c8b842618a123fca03cc03d15460c0c336803d01560c84329809f190e4adc12182790b0215ec1428a6f00f20982142cc0f166601e603c93ba84f300f45664261943a2bfc596832d0741069e3c69296813f09e4055403d807a0c740d3403d8cda069c06984430d5e00f40b78f6b073e098428492950b420a1404f4261834e05bc0b241a785da02ac2178ff30dca17c49b7866d08ee160435582610dca259c19181a7209a0ff45348a15148629f444d8aa487fb1b944b38323083e13241fe442f85da19b405586e512ce3fcc236877485db02aca0082ec883f135453243fd95022af450c889b14890fc62f9945685db02ac176832101a6321c2c085690cda0bb406984d7110a0ff428384a7083d0bb62498aac834b01cc037823682db29d419a8a36815708e401ec66d007a1aac0b681a507e217c437289671fe64dbc17684750c9e02aa0d2c03d07e20694217444d899e2a0a217c03d0aba0fc60b68017159505b6217831d085e00f4355866d02da1b944b38ff305da11b48b8416d885e00f400b844d02da0fc4634444d8cda110c284939b0d16131a0b6c01702d910be01e842f089a06962f881a4889b113400b8aa8889b00f421786df273a10bca008017089910be01e8017085e1574554442f807a10bc2aecff308da1b94336877512cd10be26b801715b90ff622183210fe23e9a0b6c4d707f900f601e940102da10bc2ae8aa3215a2aac2bfc4d914f915760b6855d154515a65348aab14ae238c552455d885e3dac0b68aad14d22aac547832909da401c4188f630dfa237c50a416d807a50040b6450586520cbc51341c18606136c8768b1282db05b4212842f215a141401e816d085e110c356866d06064e54270857b14de2b3456483290c2219142a383a103822b1c12181ac8a0b2b3c0b6c16d09ae107a0b6c493085e00f40b690ad09ae129e53b8a9b065213b480388311ec62ca40ae908b1445124e26b8ae088cb0cbc515442f807a09e6a0080d283831a8c32e906d2051069637585cf0c1505b634a900c80830c9c9e9403d802e10bc01e831d08c900f634a842f0cda005c18184650d520c7c327803d08863dac95b86b720de166c2d08389038208ec7d384c509c211cc0ae817d02d205b41b7803112ae069452f857715ae2b7c13c855d10623d8c84c804128d22c2a01ec017007a316460f84cb18a100f600b831f092614146048c27164e2e9c19485cb288600f43c68c7b106e3fec2534505863e10fc2648c0d18622eac59783290782091c32685cb03fe00f43858c85094f15e456b449398d630f426a8c8e88cb2b2c56e84d9151110be34a842e889b1324560442f802e413422690ad085d11368268017060611349ca8b2909c2057456e8adf0f0e29d2226d04d088b005c217c42f088a0fc462c444589a2135c63a442f991a0ff4634441f89aa2a2a20ec5c11439106e54484211531103e2c092ab13410ff62648c8087e31334628409f8a2a0624368809f25290e7e0ac903a866f19cc36c40178bf608e400b427984f20cdc513439b874e107a1bec3a711990cf61b083a507250cc629381948637494c6e942fd8e821d0c397904b22460482179c23106790bc62fe938110822a7216cc9a71831001606d800485af177c47440ef874e03ba06cc0db168102de06c80b6856317044c242798662211210dc5bf043509de2de87ba84e713cc2c5425386124b9a0eac13522cd072646b844c838704d44ba419b894611920b8c5e3265d03be06d8c4e81a701ec055cacd1576028e2688aa280f7305c55084cd1555005e34d866d002e05ec03d86ad08863d54142407b802e061400b8695030235f4336801703021a54249807b0d563134142846d1fca45241f881d480f7005c34a81811afa19b400b86950926060403d80a3166e0ffc1fe8445163615946ca81711955028e336849308da30644c6828480f719b400b8695092609e200bc07b02fa028c0b280171832028c34a866d27ee166c36a807b002e315c2cf81830155005e05181650d2a01ec0c1866d209a034c31386350c7a03bc00b40d38d2a1294253866d00f6060c051816528a6034c1e480bb23f6022c23d8585088a4c3c8fe841c81a7413400bd10f01a62c6c11a8e611e123c147718e7f1ba6050c04b801681df47f428240ab863a02aa051c07b030611b434a80a31ed605f47b7831a814701ec0be869508ee11cc236807b0146306403d846d08e611dc34a80a30306129c252845d01de3134887839e81df028c0c1823b0176022c43a81f514f60b5c1cd80e115d64f741ab8c1705b1028e0c189ab209a4fdc837856918ae462c3838b09063e216420788a280f701ec0cd84431ed6028c260869502ee0c6a051c0a303363dac221807b0bf6142423986f301de05dc26286cd161239b471180f5039103be2fd86f30635028e0cd8f6b08861ab433684a7094a17ec22e864f03861a549ce8d8327ee094c8378569047644d42cd85a1097e11cc23b836f014605dc07740a3a04e028c0408031034a4592077c23b01de022c0fa87b28387))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256203cc625000e0dc407780ab0b3a272403c82790d7d03be07780ab16fa01540288015000e0dc429b89c9022d03be0558015000e0dc431685af0c761674312869d27ee03bc03c8be1030605fc0ba827c81df005428d80ab00aa013c0a9817f01dd054e0038371139202ac0a9895f07ca35e213cc015015606040c1815304f2257a13ec2ff0c7602ac03985530a9a06f47c5807100a2001c7c6830b052635446618be319a1045e14588e2815702ac4d3859d000e0dc44e4884d166d02ae055800706e2167434a89c927ee1822055c0ab0c4a18b42ee80ab002a202c0768157134240b2055c0150302045c055863b28ee0a3208bc0150302001c1b889c90a9a045c13c8153183a2e345878cf9169d054e5b48006822f060c00a40ab914600542a78553022e1a5c1da85e70156098c13f90b704fa471424d40ab83f61a5c00a81170b3a05dc0c093f706420a441d1401585f21a5400a83f90a9a154c2fa863b01564b0c14440ef800e0dc46bc8d71195202b40778cb6815702ac17c801f26060fe488185f505f202ac02781c9002a001c1b88cbb11f6054c48282d9139223e216cc4211af1054e05582f9009e072447d854f121a0154251902b120102ae00a80ab000e0dc44e4859d0c4a1ae416c40ab87f218942fa82f9077627ec00a859d0d72169431d854f0aa2146c25184ab281e02aca3d8bb10512236c0a9830a80f3001c2a6855d00f117d634d82f8802b001c1b880150dba005417c83f90cca00f43198f7d22aa17d2332c2f90cca16b431c86ed0a6612fc59b4665802a05ec46b401585f22eb417c803d07f200547be915528b60b642fad401048100561fc80150de208e200ac2f9007a199417c83f90bea062425584a913de16749fb854f0aa200f4a07869b039251ec31d828d000e153c00a88e304f2257c4ac897308ae0e346634015802a0c822fac4a9095617d236ec18517c11996a2d859d27ee0b62319c17b0cc90fe617c869b07f118264d38b36807b128c01e43f98d2a35f217cccf305f218cc0038371139223a413c8a8285f3189431683f90d3a18241fc8ce90c66001c1b889c91eaa0be436e831f18311b763198cf3000e0dc44e48f550a9a153c48c42f98c6633cc003837113923d540c28c1905f250045b345dd8c121a721fcc5dd0c66001c1b8854d0b3a0fe40bd89c919e6213447b43f98bba18cc00383710b5a15342ce854f0dba0fe46798f55031a09fc48ccc1904f250045c746dd8bba18cc00383710b3a27247aa81850db923de03c82d885f30be400345dd8c66001c1b889c919e61774474827916d2306a474c0070a9a01e44d3859d02fa1b764268c188bbb18cc003837113923d5460c8d830dd6167489c85dc852316bc31d831905220c022eec54d0a9e2b2c5638ac90dba2a0c2ee8aeb2621238e003854d12c6266c1ba89c091c309fc9ba48d79b06235a46dc00706e22cc46a68ca3195e03bc6a448d79eaa2cda17ccd2905f232f2319c5430de2476437686329147001c1d583ad1ae918ce4d386328e0f113c62d4633800e0dc42d68be48937001c1b88d7f0c6635e46968ccb0282038438389f487470ed41d1800706e235fc3198d711996126c66d427383ea0a22008c01104e632d2383c1e303be33ea2d3c4090b4d106e8a19358853b106c4514297a192075214ac295052e0a72303c7070c0d145628a8b290a2d234676a894d1c91233679585291e511886310862f278a1ada451cb091595005e00b800c913719b425190ba912719b432786bd007a1a7214ec29d1d9d2246336929b091d21d62d18c5290b7381c76e82691d6115f60a3813f1c310a962be8c5c84cb0a946fd82651c210cd61de8212834f0cd40d393d290b31a8c2f6885783fa3fda2d3c3a70b4d1c6e19793851f861c6a2f4c32f065a2d0a195c32b0bd24272422c5bf045e07f410c46ef8b9e1bbc35b4841a31202bc1de83fa8ff71bbca3c47f1a7e64d823e6c201066a442a3ddc65f17a91ee60d482888f670b249514797845a0cbc9c381930f2d1dd69c992da8ec33cac72284611e590f7e2de83de85cb0ca417290088e531fec790435590b60d5478783571dd91c2e01b909111a11c1e0f081e71d9101f603e80cf1b891b765548a15154e290c97f8aa48daf24b426246d186c648ea366c1f30375106e4eb841a8d1b024404b8d8a86170c2c394455d8aba26d42ae84d512f5157626b84d912bd0ff62ae83fc86ab0d541a98ee08d0b1a44342863e868b0d147458b8b1d011a2ea248eef06923bd233ec217236e43d2185cb1d06160c5c53b463581e647b2308ca6f159e2b3450d81b7146517f6791844f08a2385a174c647048e0ba22ecc6890cfa18fa2cfc2590b1719bc0d642bf8cde0afa2bfc653230510762e4841c8ad30a248bd863d0fe213122aec4d70afd147632f94450d8d141e58c82771891131e3538760894f29e41838a24892729ac55a8a7f04ee285a222d44f083d10be50a84d51421107e12782d5216a19bc9da439f8c8a50e21a3c5bb0bbe4412176c39f05d90d1620f8347068a39d220fce8306a239e2207cf431d5214a475242ed85da1a3475343fd95161354555439f8a3a148428f8ea085db14ac2968f40857b161c20742858b4216a43054279800e0fb41f28ca684c30edc1ff4079934627641ba896a807b01e401e86951b05070626484d5184d) (ReplayFast.packedGroup 6 0x398407b80430e5e05fc3018d9f03b61bea005cd9f028a14ac06b81950e86076477d800b1cc22094782400b82f6002c71f90a1258a19ec23f888c83b30eb42279246801705146cf80d7032a1d1483086871e021d0482e83b106c6002c22e90792432100418d400b828a367c06b81950e8a41843438f010e86412c3a0872f05fa010c1ed800a81633c1c295814503263c2429f889b1c7e118455886850916383c0bd81791b3e035c0ec80ef0e821d0c17e83ad0e5e412c1ed8efb23d2002e368800b041602c244dcf070a5634c4080889b1c1e05e485092c50292367c33d845d01ae03bc1d48f01090215fc08d489b832614fc78388918a56224244ace3f08c21a12449c3af074e0eac7838f011df61054239907891231144551488d9a6242842bf8fc08c47037c78242a39a6205140a18137027a3c1c7718e3f1c1e428407c92c5055e0a8c311847107f9021e98b868a810b01c404280870c0521ee09a80f3127a04440ed872d12fa1f4c62d8efa83f707ec481477993ee279c4fb89e4845f1de46dc4171845e05c2370c5cf0dc24eb2432c2bd0d622cda3d5c5890f56161c30184a30de2150a3d5c4a3057a1eac25ec86110ce133c43543f5935213444e742bd90ca12f42c385890de20af4317866d0d06150c0ba853b0c063dbca2c8518857b12f41fa85870b121604378887b057a150c301819700a2008402a8891091e50cc868863d11190af643d8865097a161c2c485d10de2150c29d80e90c06065ca2c8519057a50a243dc4bd0ba212ac43d942901760af243dc4bd0b1221ec05d891290f7219425e85890b0e12ac4d284a30de2516428c886300aa1042432c6f10d7317c49f884bd0b1240821fac3f5097b160444e43f58cde16042e892bf0de2143c35c886500a2008c00f80530a86150434d868f261a0b041fa8257049e122419084bc90cb1ae42c486f10176245a35cc5870b12180c37880710d724fc407482bd261d1ae60748589046d11be0759198879311bc221846d007a128c20b85a107921ae460c482587d649c2411c451093120669ce80d29017372c14c8dba8ff717e4989943f281918c6251800c897b4e7c25e818a8b372494304433781e6115c0884297852e2032150c0511a79045e31e86310c521aac36f8fe5066e4fa42cd82a1022d0276193809d00811f9e55187870dbe29bc3e6831f148e286c9b68c3720de2b1a3e6c6df13bd1e1e36f8f75209a113455d46bf82aa074c3f345158a2a46f225cc66d0b390b8617084b8873f0c241cf428b862a07fc32294391052082444588211ef6200c35f9181259a050c1f081e50e261e04168411d823a0c744798a83051618fe2648a7c8517047453f828b0c7e1bbc32f8fd9106a1f846648b108ddf20642d188528517047418e88b712ee254c613883b1862132460f411d8516047437747758ab606a485a46ef94fe1dd421e86ef063e1aa489c87c90b9e30e458a85450c922cd45e282d3162a29fc21e8c390c92151459a865917891dd6377831f116e307a11ec6ed0cad047653f865f0c7e3f6441888330f8a20d43f0828b0dde0c7c3518cc9161e10f44798b1309d608f408e87c9083e287457e85450c925042377c63f14fe197c377940117223f6441a87e119922bca377c63f14fe0c1430f865f044a2d3a145c63f14fe2d1c32f86ef16fe0c7c47988b717d22fb45f8843d09d6500c41987c5047a047418f8be90d461f245f78b03083e1514324828b26d22eea377c64f0cbe1e1c5f694090dde2fbc5f88b030eea3f623c3c5ed0cbe13ac99e883504121dc43f0940116062fc418885bf206e4d849b388448c7f0cbc51441318262040c31f43ef9ec61bf41f780408f0b0ca4615471b8b921aca36ec36d01b61b5e8fe8d9e8d7f0c5483e82352009030e06a840901851a460698f6f00f11a1609d80f3223d19fe96281868ccb471c20c85f7281d196633786530c12107a323c66f0ca618248bb463fa142469c7cf43d18bee420c8d28397287a111c1e8463b8c8e290a2a7c66d1236153a31cc98f16c518ce19483050c3d18b611887848c4b13cc54d4007800e1a1213dc00704f5176600385d88aff001c2bf4609800e49422fac0071159179e00388248913001c24445dd800e219203bc00700ed121600384848b5f001c32c45ad800e44c22ccc0070b3116960038c868b3b001c95b455d800e4fe22acc00721b9154e0038f968aa3001c950454f800e22fa2a6c0070cfd0a8600382a08507001c1414537800e4a32277c00722dd126e00388b488eb001c8b942b3800e0aca052c007014903f600380fc884b001c7dd4421800e11d21fec0070c7d00be1b08392805300a401783d712110fe60038bcf190e2e521d1cab709e22b0a1b9c32914d90c3650b84f514250bfe322938285d32a341748aac85f322547eb42e989b62b8216cc0070d221212148c30d05d10a362f687cc834f17b40d3428b8bda1c6a13ec6d71045045e08b889284f31b8c3fd407d815e01f20e4c3090f0d005609c801482a70c1c2ac41178dda226a077c14506e502ae01b88fc80ff0ed443d407987fa109200ac1e113a100461f28438800f00540558079000e14e43904007800e01e4055806f00ea005431686390b1e2c94a294007800e0dc44e480ab009e01e40e48055002a16942d68639094614d425f901709de01fc6bb801107ca)) (q (ReplayFast.packedGroup 6 0x50c09e8ee31c1e03e4065808501c639fc0a18ee3000238fc09e8e0f01f20dac7e0827f0d15038e0498e610a6a3c242588f05010a019c09980011c7e146c071845d234211ec780840709ee2a4c3ee86810f324964933932b1df5038e0498e611e1212c40428133000238fc095812f01e20414260810c8127038c0498e7e81c70a8c04240cb88fa030e2388282812702140008e3f02e646fc0ba8e0f1ba6367c0a08f07247a3c24a258f04810b000471f80931e0e030c730923d010a1502061c0851cfe024c78380011c7e146c7828541104a11dc6cf80c30802053c095910f005a493c49f40c3810a39fc78282f70e82417428d88251b3e037c87a815e810b024c7838f050a6a3c240008e3f019611ec7808407074e013425080510a3602142588e6102e604547079291006e374c1b680e308663bcc3db81db209644949448d9e810b024c78380011c7e032c23d845d010a030c7304115a37e1062061cf050a6a3c247808407074e000471f814f0a3613dc3ee87df0f32030c92c92671ba63bec072902723f64caa042c0931e0e3c1429a8f09000238fc065847b1e02101c1d384a108ba053c0ae91a125062a4c3ee86810f32496404240cb81263c1c29a8f09000238fc0a780510216398425880cb1c1e03d48d8812f005624cc086c0011c7e04147828d31111a367c0c18eef021a291432985ad117504361888a18819700049628e3e8127000471f80931c1e4b140008e3f0126383c24a831a812712542a184950a76000471f8093029a114428d8d31090a3c141d780cb1cc203d4910845d236204bc01582ab1d92012c36e870903ba158c75b40cb9e0a000471f809308a2511c086850103b1024e2288ee3012643c4730811501950766948836c822b045413381771ddd04360008e3f021611740a581010a364a2c2808f05252224fc5da80e387d6038a065c4950a85024e28d87270e86024c73f86230329024e06580011c7e052c77180931b3e146c39687d30e561eb401b84951a623c1429d83af1046117408591b1025e3984016810d00b6406c3038907056e15d415c8424821b146c887926f030610047808eef086601348be870b07b63bec91d89068197024c6cf8f0523fa0db2049c72d0fa61cac38a8495000238fc28d8f050a860ebc1f5814b1046187422e8a02810b499c1c08efa800300040428e0f019606e404940cb8a36032c0868f07010a383c7828e6103b23c041cc817f1b3e0244059871320c21a1a1ccc3eb0125076628d80cb021a3c1c29d80851c1e0de41ce8efb1e0a0ec41b18f07075e398428d81d924ca48641cc83db1ba6100437b439d9e0a0ebc31a8e6086f33c141d78e6108ba118c780817f1b3e06e404883eb01661c3c38c905d0f7a0de42198efb0802113c2c9835f25a504360428e0f0196398407b8f050a6a3c24258888d012705fc6cf408581963984782808508a23c1c29a8f0901263c042038467250643ac40640938196398407b8f05010a114478385351e1212c44468d9f021a2b9428d926507b6024c22e880d0e621f5c26f894503063bba049c36323920edc2bc839c810b032c730813501ee3c1428d81110e4a1cac82e871501263c1c29d83af1f6211742318f0106f23bec1f2861d1b3e03a4937836d010a21ea1bcd21120f2374c1b6927c812704d40658e6101ee044439687d91e0a146c29a8f09224226dc23383db07ca024a065c0cb04df05cc70740cb9e0a0de46e980cb026a03cc137437981963c1428d81752522367c20081730372383c09a80f306f23c041d383eb08664be4088437982ea4a4420983791df60ec41fb9264819746fc0b98e0f08a23c1c29a8f091e0a374c1b680cb1e020de477d81731c1e114478383b70a6a0d8c21c845d06d2493a21cc1731c1e374c782880d0e62412c94480e286f30dc40b98ae502e6383c07981351e0a146c1bc817511ba367a1bcc4012522374c137c0e302b744b494440e382ea367a000c0010a850256924820a81273bec9328f00800339fc09b8f050a820bdc3a087430e5e412c39380011cc2024c6e992891b3e05e40be8e0f1dde03cc0049203240a098c13582931dc63adc0ad826e812704dc17b87470f5a1d0c3eb904b01be146c6978d2b1126038c8878d9f07d6036417e80b30c6e10e422e8095012600342f085bf0ffe1ff428c8831104212bc0b78fc509ba137c9d08a7881c7224c09b82f70e8e1eb406f851b080210cc1f586d6800339fc09b8f050a82138428d815d104a00046cf84b50966038c0afd1fd1ba5038e06f90552446199c22e80f7026e0bdc3a1879d0e821ce482e84951a5e34ac91a8097071e43d4780846902be17bc1008401076641e41cc87c70f86092477d835f0fc620441f283ab0aae0de2000ce7f026e3c1417b87410e72146c73080df104a367c3a385410092085c0008dd3009e038c449901b03b6245a446c1b901221b461f5853fa22202ca0ecc53b063638fc783845d0a023c142a183af03b205cc7808e6101ee010c39887352096030c6e980c9221e02346cf81b924b90c6e69880f902923f04329831b2142093c29b431b9f82195c329814901f2014429f8173212606047d6824f1dde247442a41d99e0a0ebc2418e3f08ba146c18d8e0f02e607647308efb0c6b113c5ba431b88a218d20ecc3b11e0a0ebc2418e3f0276012402a845d02e6) (ReplayFast.packedGroup 6 0x371c041882c822b01446dd8d8b00121cac38a877881bb08444d8408380a236ec01080730aaa020c09540c5851e0442058c02100e6031409580c500a236ec09b80551bbe014c6e5803903ba4dd46d980b1022a1caa062c26300a236ec06e8db300121cac3d0807d1bae01546ef80230246371c8958ddd030a155406285cc830b008403981bc8247098c0288dbb01ba36cc004872b006e04dc02a8ddf00a6372c0ee811590be378206ec0d100a6372c03e8dd70502371c0ee803900a236ec09b80551bbe016c6f083a71739034606e81a50001032e03e8dd700a6372c01080cb0d3607746f28dc708a606d2065c0551bbe01446dd813500fa375c02d901b075202e203ec05300a236ec4058115033a01f40658db280fb06146c58035022a01546ef802300ea048c6e2807d03620e946ee8381225649ac1ed8dc70aaa160406841b1822a014c0288dcb1b7604e406480f706a636f40bd8dda8247362c08a805300a2202c6e581e11b7604e402a8ddf00e2016c0c081731bb636f407180f71bce048c3978351000240ec29a8de11bca0ebc37d418582fe06140d88dc4836b06fc6ee41b186a6376a08ac115033b098c010807326ea36cc134812b8376371a08ac11500a236ec0298dcb02561e0c00a412b80aa377c6f083a700a60144405883f1b76119c6f384631bca372c0f0813900b6217c80d8dc50a6a24a42148431085a248449a83f1123d04566f080551bbe014402982c71b76119c6f384631bca372c0f081390cde00541608783049e20f442f8dc50a6a1c82068c0531b9601446dd806f00e6202c0688db326ea098c90b874f0e2602dc11f800081a309a4065d0d5038503260f082991961031622980b98d363792058c26b0011020e108826b0369004e14091c280170c441898a228003002c73f80831c7e004c783813b019602c470780b91e1203142318f0108a2000473081750d96367c6e9815b1e0900060058e7f010638fc0098f070276032c0588e0f08a20444392873920ba03142318f0108ba02e4784800101a214442578161042e02340648dd281a3105409540c58162383c0058e7f00263c1c04186851c7d02e60588e0f00263c1c0058e7f01062252058cf05001639fc0b98e6100263c1c0418e3f0a5204540d883791e11004e05c800b1cfe000400980b11e0a147c78483eb018a11cc0688dd3127e444a068c00b1cfe000492a40c5801639fc05c80011f0a00047be40b99dc602e4777800b1cfe020c71f8001018a383c1338759269226e439582931d921c5478280d11b3e05a6074914e81a302bc06c8fc9041503160058e7f01963b8c1dd80831c7e04e40588159000205fc0b98d9f1cc2024406284cb095a11740908731209606e405940c58002002c73f817f1b3e05cc73080910196020c71f81390e7a058422e873f0ad61c5477d92611e0902e60058e7f010638fc77181390162002c73f80010302060c92a8e0f1b3e032c0bb8f051ba6056c73084c9111902c67828001001639fc0418e3f0d363b8c0588eef017205fc7078267269226e452382931d923f2414340b99dde002c73f80011b3e0fac541915f20262b3450d8317061e291c53788c502e64102058c00b1cfe00040658177030639846cf888d07d612bc54182610796034a009cd9f01d23e12005c00b1e0e1a6c78280131b3e002c78381930002267c1f58a8304c20ffc1e58371159a08ac18182b1158e175499b80d2802747f405c80b1002639840bc81690802383c6e980d100163c1c782899f081624fc784847322d241e471f8ae5249902c60098e6102fa002c7838001018a3c242908a9501624b7c7b58664818b004c7308dd301a2002c78382a3000248f471f80b902de3c144cf82f7152a29bc3a087fb20ba4a645678817018902e60098e6102fa0004058c9df01a5004e31180b102ba002c78382a30326000469880131b3e06240c680871c7e03dc05c8efb007a15aa05cc091247e0fb438792710e7213240b040138162002c783801320de41341c48ae5030a277a009d1fd1ba6025c02d8623016205740058f070546000406980790d2212bc59480b90896112497e945b006238fc0ce80f727c219f410b84010e7e1cec92787431e0206541c584d710fe004a058c001133e2a8a043c155258a428407c8fc11f5a11c42bf400b8c46002c70780871cc203d429584512425021e137800b1c1e188c0ec852b08a249340438e3e801702c400582751cc1002e058862303b21254151800102ba002c295860f10da1d144ef90610e0e3bec03c869101764a6c4408583168909d60bc800a84df07640c9822a83b3188c13a826f03b239840c28e0f0a562f0a13ac26f030a1144707426f83b202c40c9800b03110766000817b1122383a058cf090a4a0a8c0ec845d0c4606543a1872708c238fc9628e0f092a02c48788e6083b31254784852500022ac478480010162059492b8e6082bf4a2438882f6825f04dc87c412b9ba6100487a836d1e090456230852303610436131829681c702443be40cb810638fc07b80f304de3982049c03d0b1d020e0a58001143e1c740418f05012603a44ad40939ba61004205893f1e124a2c2419454810b17a484f4001800238fc04280cb1e0e050470780f9028e3b8c0a28e7f012604cc08d81810cae09d47a48eef05f62152065c085000238fc69880e31cfe))) (q (q (ReplayFast.packedGroup 6 0x13c02a93db07a6516425e401d8d82007415e823a803b00f400e804f00aa028e2f981a50ed10076051940112f600f40118075003a0e0405640a384521eac2bd8323014620d481c822f09b626a44c187f7133508be53f8973103a2562114c6c10475028e8149007132100f6051803d108d028e0518884841f01c4037807300ea2222051c03d0dbe08ea01ec03d0146083c37686f110fa22142dd84e1205220d43f085e512c217fa107c6e7041d028e37880a3007a138437386ed045208bc4c889f909fa0fd2117c05500a619ac2bb85f71326265446a832f25963f84a0b422980aa014c4cb89fd0bee428a051c0a310ed08460d58a72814700f429984e1014506e67a888051991028e338805500a61bb4378866b0aee176c2bc8697041e028c0dc821111ce233c659888e84230cbc80388350fc24b2c49a89e90cc2190c9be88bc837328044f68939065a23ac2dc866104620422051c05500a6014415d82c1064618f41278257200e123c41a88310fc23d8c37e80a312aa23ac80a89148147028c4e289510ace2442051d2cb227a232a01ec1b90dce013c02a841910c606e401e80b10ce201544358877114a21a4274838d1e72109c372887c807b00f427280b0807b015402787f9007a06e410880a300aa00f40288495091613344e342118146013c02a8051045e11741088427001a1dec79c4211814613347f98a008147028c4ee41b9807a06e444284d110cd06e601e888510ce08ec435820f00aa013c26d84190372319c8cb88608373136c0dc91bd10c106e60ae816f039221720d1c9872552262201ec6ed007a1bac02780550832068c36f899683471b7c4f08a05084e28140378055009e01cc477823f04623bf40d181b8807b1bb4027805508320144108898313161bac4c9803d091608a424b8986807b193c4c1945b007a4aa49d88989099e2562114c04f00aa1064028848b130e13aca018f41106227fc7b185d72672214c47d88a12886250a108c6eb0c9e0844114825525520a8401e93b1114e22bc267889e84ab013c02a8051045e01c403a84ad1bc622c412a84271e72118c4554229842201bc02a805100e609040dc8229092a122c130823513b5098611a8255938a125c4d7422980de01cc1208211037201540278de328b608d495489db135e13244e9421189da13d427989bf2552272a0dcc055009e06e477f420f858a26ea100c5e10c0106b622186ad0cda06b20ecc18d279a06420e1c5f7038619dc0a781cf0d1e105c2d8855c838717dc34a8627079106ee15083d0837337442048f02836b0c944ae41b18ca609541fe419d88560f0447641858b7a10ac3f89014830313fc26184c10b5218bc8c7412b898e20ca091c57507f9045e2df81ff060e21040a940e38ca64104114831905a61abc32c82d506321abc85a866f05a6194c12b894f0c120b042bc81d281a308d405a40cb8c9e4ddc2f393090a120bd408b40c3a8561aca058c0c30162500456540b1818602c43f38ace8163032c0588a6f0652177c7eb88350fc2332450d40cb81962b3c061865d159215ec56580b114de286c0ff830704ee054c2df9189150602bc1de8bd281971f9c061caa3159a02c45378a330402030c0658ac901a20c2407186e5159616ec118839f05e6136c414820914360a2c10c40e3816229bc51980c301962b2406880e3148e045405c8aca822b194c33486ab0d8a3fcc19d82d5049e42dc2c382b308420b0435f84ac81c72b345518247217e1e243c6917510562ac489e8acb0dca2062068ca3301620c9c53740cb946602c45378327159a02c453780cb0f1620a446f8a1a819728cc5668a1b0b9205c42bd8aca81871844058caa301861e1c05840c390da2b3c0658acb0186254c55d8aa3063a193c9d8844c81972364058c0b1159a2a8c18183191436032c56780c3159643b441482091436291c2c08ac725b628ca065c319148e2b3443680d300f205bc48583cd237a09f436983230672154c5198a5b27fa2b2a058c86d0161030e2fd86c10de628cc05cc231016b08e400040b1925e034a049c1012125020e2b2888104f501f607c812d2562030a010c0211bb601f40c08db301260a4c041409380aa377c0108ddb0306362c0bb8dbd00a236ec0c08db3026a038c6f38075224e11446f28535012501f60108ddb00fa375c6e280d1016223846d940b180a236ec0798037026e020c14991272692047c13180cb0e69020e03e8dd700aa377c0288dbb00e201cc16e8263222e118c05c4021816a0c2405a8315004202c46e2808302ea01bc0398899208208dc000896110ea22f205ac0b11b8a020c010865702ea01bc03980b512aa410411b887501bb2ce400040b5860e008432b88c0804302c46e2808302fe36cc0298dcb00a236ec0108073016a26c409540b581623714041817f1b660c0c03e8dd700e201bc010807300ea1b344f18dc7202609ac18a89148107020c9ba8d8b0162371404180b51bba0fb40b98dbd0d1a01f46eb80531b96098c14083e31b8d02d60588dc5010605cc6de868d1b1601f46eb80531b96008c03a80dd04c60a046e3838104220f6c05a40dda6ea020e6c58db30106008c03a83851b6601446dd80531b9603742b28dc6810701446dd80531b96362c06e8dc700de0084039808304c6045410781bd00021604120408380a236ec0298dcb01ba) (ReplayFast.packedGroup 6 0xaac6998067198215242a3845d08f6351c17d8d43074a0e4c3d4807d8f3a115c03e42fb876e04ec140c34b1a3904ee0f5805482670adc69f82ab069a34ca091c0df1a95031e64c81e103ca343468082b50572048a04fd12919c101fe0ef810f1a3901f62a4854513d6352a033cfc100ce0174699829300ae152c2a3826300fa343438681ca80fb326415c857f08e24b12033c05d1a66053c64c81db03ce07840f28d1d1a1a340415a82b91f82020c1dd827b1a96350c028888708e203ac7be8cad00fe328428d809f1a8d019606f833080bb0a9c155913b1f81015e2a5854700ca015c675813d028604dc6608d33199e017414982ab1f82343488d80c680bb015c6758137199e04f466081431a6605146a78133193201f202bc06700ae024c667813502e6330202bc06700ae34cc09f813919824284667405799c2015c66081410d36353a02bc06700be017402b854b0a9205fc65080912142333c07b86f50e1e0bea063c54b0a8a031a033c05f00ca152c2a3829300ce353c0a0813b028e33046678d3302e60aac6708d0d03961d5c8258308818f098c14080c6861305fc650809105f702cc1f58d4a80cf019c667813905eb1a6c69942f381220b760bf8ca08577025c080c17319c1031e0d98d0080cf0a4c02e805700ca152c2a48547018e32b403380f1020203e46708cc1012e04fc37c8d330eae0aac0e58d0c80cf0a4c0338065026632642a585490a8e46c48b48fad08ba11c46a3857f07261ebc3ae81cb0575031e0338065026632642a4854701ca4a048d891691f5a11742388d470afe0e4c3d7875d018e0aee68682ab1a663f0409f8cc0818f152c2a381cb0526031c0128d5c802f1b7c01f87cd002e103a159c4b101ea0ac604880db0da10a8e19481ff060e4c5213cc2a318d906be13c81af16a633e458b4279899e09e40d784af0aaa0a8c63681d116b909e613c8a7d0562134c63642b184f2155425782a384260d6213cc2a3099e30f40d784af04f2219461f4279987a173c13c9373162e1f045f942a3899e132461a41af9726133c5cd401983fe091c1ba8c7f035e00643f4834b2715084e10988d915510a1e36f828a8427084c55089b3143a193c06886ed15460a1c15d8a7c850f146c1514213856217ec10986df050d084e55082b3164608d45ae85e303fa0b746119339164607f42f182350aaa17ec35286a928d62e6c18892db04261d941e287db18863d7428983710b650b762dc85450d4a0f0497593d885672a8415982b085770c749d842b3856620d418e85df0fc2193c31693d9276229f2159c4e7283a28b2158c83b15450abe27380b0854b110c9d3801c8547132c2678aa2854313840e7835a833b06745ae4185830a2d9214cc4cb14f9093e1278653258a18241578f9e851f19ec2bf428b8bf60a1e31680b48507128c29e427f8a0619cc37186930da906e62ef81b8822b15ec08a42758b760c24193823104ea1e4c403835d04fb14b49b0427586120fba137c6130c1a0c1c8c341bb8a0206ec135c50103870e5c0e142678bb20ed4344857309023ef20d3c247060a069a068c5fb01a1032e36f904d019629f40d8c4cb1541007600e81b081c700740714261803a153a014c01d0051095600e8b4c84830074152423f803a09f211dc01d0ad108de00e8fec845f00745c44229803a2ec210fc01d0c05083e00e8bb6838f007435041a5803a4492087c01d021d068e00e8b44833f00744a540c9803a2522061c01d1275029e00e8932814700744984099803a24ba045c01d11fd01d600e88e480e7007480e4071803a2472037c01d122d015600e890e80a700744854031803a00c2028c01d0115013e37286b8808b1b0419f403d8bae045a011d3ab100d008676882991e21007e09c80c8803b00f400e802100de01cc120801e804301bc0398241117a000411688e6803f2584000401d807a0074061801f0d8a015402780a3132e0cbc46a401f818600742fd803d00aa008c027807500423ccc79883a7003e387402983db07ca0e04797401f808a098c00e803d1e66015479883a7009e008406a80511c92007c06185fb00121cac3d6843709b210d2022c01d007a3ccc00f80c30bf61604022405381aa10d43da87b720ba412c87a92871cce05e46d34045905a3b040298ed503ba00e402a8f31009e00840288e49008a01c49ba8e1c80e3035409a80a709b2169a00fc0c3003a17ec01e807100aa014c022801f0046013c0288075004222142e793ad0d8a41bc08d882d070a37f40d18e491e663b547988e1d1d823cbc06a83a701e604d40cf81dd06c21c2403587030b4e1be43d883dd06ea0f9c04c83911eae27ca0d1c6c50fde083a061c01d007a08a4027802100aa030c111884e81873ccc2048f30803b00f402a804f003a138420c84111fe6265c061898b09ce13ac0d140c389c23fcc4cb87ab18cd007601e801d018606942f8806f00e6071c2e882370c15071e01e80c30b020c8c0e3897b12e2227c2e793ad11b223e461b8940838f01c4037807500e6278c0118383007a02b20d2d4011411030e00e807100de01cc03a8889034a00f40278021064619a42c088630452071c18488710b82190c10f8d81058e0b7c191805300a20cec42782c10486030a10fc21f109d071e114857b10ba20540e3884e8453013c010805500a63b5c2048ed8834b)) (q (ReplayFast.packedGroup 6 0x333c024803701e6006c6a9806108ba118c0178d47195a41e406a840100ce023c04b8ca102ea3382033c54b0a9240fa030c007199e0ebc40687370fa614a4033401b800e006c667402b9a96037c297802b19821144003924d199d00be0098d43000e333c22e84632422351a015cd4b0a5e037c1d780131a86001c6678057032a1d043d3802b1a8e49941ed8637080241e422e905505fa00bc670402b8a92151c2318392802700ac6a785450a92004c063404b9a6604cc68040478cda12b2015c6951aa9004e023801319d6048c01d87a50056353c0038ccf0092015c035804b00c23472025c007199e012402b87a5007601ac0ed802b1a9e01cc66081551a96012c65683bb110d012e0158d4f00e633040aa879f0e261e6c3d3803b00ee351c02580eb193a328203bc5490a8e10241c840738f4a1cb40038ccf00ae0cda030c1e705e900be0bc8ca08057004c675879d0f96015c227852b18b5004e3cd803b005e004c6a7845300563302009c0470f4a1e6c01d8007199e012402b854b0a92018406680ed01ca03a40358d1d195a328403f81e703c6023c6868d331a021bd400980f3198101866a58159008e1e6c3d3803b000e333c0258d47251e2c946a9404b8f4a001c667804900ae0ecc4b781db00d603540708cad13de3472023c3ab1a9500be3d2872d000e333c0179133198100be3cd803b0057001c66780490a9615240bf81731942338404880f70de9001e030809b00c200ac0498ce101ea001c6a180570a8e436c22e802f0f520cf46a3847b1a9e114c8a881ea805f001c03e8d42805733ac03090a10056353c90d818a805700ac03090a11982001c6a18057075a114c046879d0f4a1f2c396849901421174039402b80c2428466080071a86151c0158d4f075a1494229808d1aa61e6c3d287a70e5a02849638ce101e21244428845d005e351a015c061193201dc6ae400780c242840238d1d015e436c849810300961d44012802b005a330464c80071a6608bc0f38133037e3402025c061015e424c0818025005600b486d804b19c242846608c990e56001c699822f037e08746804007888e001a057c0471a3a3264675834f06ae34fc6998d550b5e3d22025c0612142330401b80471a3a352c07080570126419490d849119d634cc6a7845d0a5e079c1d780670fa21f3c3a9885f203604cc6a3804b1a0234340d091d0813f1c9c878409ba142330203bc54d1aa901ce2488ce080cf015c24e404780ee01cc023845d19d6352c6a7852f075e037c6a780ef19d5011e04d8cad008e01845b98cc1006e01dc6758d4b00e6353c29783af01be019c699805722c2015c34f81e503c2340445c8d0c8137027c04d8ca0813f01845b98077015e12440c340739a96018464c814f076e07e44f78073195a03ac650809f08ea04b204fc54908ba11dc23d8d531a8e27c4391928480ef03b40a583b903f20142033c061193207dc03b406180ae019c6a780611a1a03040a682a71a7e027c6a1812503b6077c68e807301da039c0758d4b19d632b4650852f0446157a092c0671a9e04941d78d4a824b0a4c2a5854700c234340e580c1024a1d746608037013e350c0a6804b00ae1c14066820e824b03040308d0d0526152c2a3854501f23f048ae82631a02077488e409f81820184686809f198203e409281dd22ba340204fc0671a9e0eb406082a71a7e0184686829300ae152c2a38453011a1e8c3d2875d0e5a072c0e681df0446347465680e720d6027a060c0611a1a019c6a782930a96151c69981e103961d5c3ce80c1198206cc6a181eb875a02320d9cd3300c234340f082930a96151c0e587570e9a030466081331a0242f443c41338a96151413481b2818334cc0308d0d03c232640928d431f8203043378082824b0a4c2a5854700c234340e587570f3a019c6a785490a8a031e1d6844f06f502362a4854508a60dea030c2b71a7e0aac69982810266352c03084811a8e023406a80db018d01860338d4f026604946a583af08ba01840f782b71a7e0aac69982b9056a32642a585490a8e151414783fd1f8215d46608d0104d206cc3a587a70726351c1a6890301da33aa099c061055634cc15c82b50526015c64c854b0a8a04cc1fe857f0aea3f046808cc104d206cc3a6877f05a104ce15c82b51932189c099808d1a8e0ed44374133857232646a580df0bea33aa063cca123fa32b2046c0671a9e0ea40268061055634cc02b854b0a8a02346a188b9018234047e0803919821c0c1348a48811b019c6a783a9009a0a4c02b85490a8a00ec907806b0f061e941bd845305a22dbc6604061855634cc0f28d01018e32640f38d1d1172350c313806105720ad40338d4f0d3a099c6a381a103de20bc0de81490b0615242a289ef00a2352c65680ed01d610246758ca10a5e0fa4461406780ce02340998d0d055634cc85e81e523863402099c08d03c20bd2046c133011a019c917818a82670a4c2a58547026634340e5875f0f6215240f5408d8526152c2a381331a1a072c3af87b10a9202340f5c45d08ee11ec6a98d47250a352a046c2930a96151c0998d0d03961d5c0258067198200dc2a4810b19c203d437c808d012e45ac656413385560adc6998d3f026633ac17d810b19c2053c2a48547069634746aa80ed03d614e44b78a1f1a8e352c1be8cac85f704cc67582b71a7e) (ReplayFast.packedGroup 6 0x386c7948035002a0fa4792803900c21c2201ac0351e223cac0a3937f0072484403092651bb61c0c1ed92ae80b300ac7328091006a01747888f2b028e00140a5921d1ab201341d4805906ee406c389872b01660f6c03580731c364dfc10e8c731d7d01ce9628073214101ae02e8f111e56051c1d48035009a016480d872b005639948948e1b258a117403e405980563994048805d1e2201ac02c407d9e560ea402680351e22051c867402b80ba3c44002810b247a05cc22e84831e5615f470d8f2702ea36948df8ddb019e11447958f29119a0fac0158bb480b33ca4030805880ef0354794405d9ab20b6202ccf2526fe23c2002ce91000a01642958f2a80b32bec91e818a800b01dc748805500fe3c9c002944721de399479080590106376c03e813d1c3601745b9407d832a0e3c3a0822320ba3b4487a82ab0802044a02cce9100ee0014a238e6521de3c8403f8f2700aa3cac0a281950e82417402c8ddb012e088491b8eef1da207dc15591ab0419016620a910f0cfd001603f8f2700ee3a4402a8f11028602347958067011e1054908910f258a3c949bf8f291b4a01f402c8004811f023479580671d2201dc02a805b258a01f2046ce911e22050c03f8f2700ee015491e8e65032a1d0482e80831bb643d4200924f005a45a2041c3b3243200b4912407f81063c4403f923d1cca2bec70d8e91027a053c02a91cb032a081c3a0905d1e520eec0fa923500a20d5c6ed80e71ddd020e34d807f80ee4b1479583a91d220514026807700aa386c03e94471cca065404f874280fb386c795807d26fe01fc030cf1103ca018203fcf2b1c3600dc748814524d901f674880371e220d5c777814518aa3c440f081e51da23afc0d08fb50e5101860308ebe80ef01dc70d84771e56120c79383a91d22117402a905a80ef052407c847f1ab204a4039c28f1f8101ae0a480f91ab207840f28ed11d7e15d42ee4067875e3ca2032ce451d223c440a182c9023d018678881e111723b4201cc04d00b64844793401f827201240f28039035205cc0bf8e651b4a03dc02b801f0e063b44825813b0151015e06d8f28809700e41db804b1d220154024813700ae15ac28d869b1e2207949364057876e012c74880550d36386c0d48f11040e0b0c4d6405581be3ca2025c5350b1d00be22e8f2d02e639940bf80f702ca277c6d284b1183202440b0873d07b648a2015c40108124a446ed402581e215d41b881f11ab203b40878f2b075a00ac70d937f004a3c440ab81fb1e4e00bc2778e4508c60434243402f855a09c2015c57503e2356407f8fbe804b0b1c012802d045e470a00dc3af021e3caa00ac26d2251004e0f88054800f004c6a18c990a8e006c6a78007006e00e44398cc11a0219ac34780830911001e6a5802b19d6037c00d8d4f0026350c0038ccf00ae152400a8d530a4e00bc66080f3032a1d043a187a70e5e1d3412d91e91a8e1174025402f9a9600ac67580151aa6019465080131a86006c6a78007199e22cc22e856b0d2a150200ac065194201840178d4b005633ac0098d430036353c0038ccf00ae1fac1f582f70e8a06443c080fb26061a6c13180671a66005468e94271a19019e00d8d4f19321d0c82580b71a021a0c13d40659a9600ac675802f0026350c030852d0036353c0bc8cc1000e333c079805705ee1d043a1872f0e9a47a422e80651a8e012e1b1907924ca10041ed863700d244ac34d804a80c300bc65680611982001c66780f3005633ac6568d4b0026350c02b82f70e821e9c39791e908ba019c88c8d4680cf0e9c03b4061805633ac6a5805702f2057c650402f9a96001c6678ce101ee00bc656809700cd00be0158ceb000e333c6708d4b01be004c6a180570b22165401780911942018439d852d20aa0bdc911845d0e821d540328d47242241e46a98401096213e47e3816280cb352c0158ceb00ae0bdc3a087a70a92151c1d3927880c300ac6758007199e03dc6a580df0036353c0098d430092015c3a1873123d204bc22e80651aa648446aa8d470d320e9c69982cd0e0500be0038ccf01ee01242a585490df21d0c0158ceb1a96015c17b402b8026350c00d8d4f076e352c0038ccf0092015c2a5854902b200ac67080f7005e328401a80db01221be437a870f00c232b4072805103b61c0c1d3925b254e351a030c007199e03dc033402f805e05fc660402f8026350c00d8d4f076e069491980131a86006c6a783b7034a03a40158ce102b2151c1f9802f00c214d42c78b29109a090453140619a96001c66780571aa612c440693e10e6e32b43c79277250500be0098d43076e001c667845d0b1e14d46a984671a8e16148e4402b8026350c00d8d4f076e001c667802b08ba163c29a8d5308ce351c8e4926520f217540ba93208057001c66780131a8605cc66080f3006e352c024854b0a92203439886f90056351c8e492650baa05d46509321011e4a44656402b8a92151c1cd401b805633ac6a5801b1982001c667802f01ee0402017cd4b005633ac00d8cc100c232b4017806b02e60bcc670402f800e333c230802f1aa501ae0038ccf0092152c2a480430e6201ac37c40619a9600ac675801b19820184033806b806a0b72033c0d50026350c0038ccf0092015c2a585490df2019c3988401081204846a3845d20f1018600d82bb1981006e0098d43000e)))) (q (q (q (ReplayFast.packedGroup 6 0x1472280111c3603cc024800f002648c47944013800a39140088e1b01e604d400781110e5a1f4c0048f2b00d2127a007c0091e56001472284631e4e1174008911926fd00260028e450022386c09a80130a36003c7488055003606543a087430e5e1c9c901800905961a6c788401b8026003c74880550a36001472280111c3604d401b804924da3ca4009800f1d22015428d80051c8a004470d8135074e3c9c0ca87410e5e2034901845d0055003e00985351e5a3ca40ac80051c8a004470d8135006e012400787250e561cbc39c87550e2a203490184671e4e0ecc0cc821f03b600740ba8da501b6036480d801b012900761498f2d0a3600440028e451cca063c258821702c6376c16f910f08020c9427c80451e41003e00985351e5a3ca40ac80051c8a004470d80f3026a044419b81991e4a0edc02881db003a399400f8f27074e1df42038467001e018c7c0401f8022386c00985351e5a3ca400e8e65056612c422c9265202646f45618a19290e28c200ec0130a6a3cb479481751b4a512c8df8dda8027001472280111c3603cc09a801d02223ca400f8f2d000a391405885271d2200840088e1b0e4a1cac397880d08ce13a42758f2707661a6c0098a411ef2293a010c0051c8a007c796801d0022386c13181d5052e1c9422e84670e5e3c9c90182930041007e00e8f29000a39140088e1b01e604d400f8027237e05d46ed815b1b49009e7948e9101be00740028e450022386c079852d2425007e00e8f29000a39140088e1b01e604d408887250e724174890845d1cca063c8fe8ddb01aa43d410b8401240100760088e1b003a0edc013401d9e52001472280111c3603cc09a801d0b1e117409087350d36445c009c263000a39140088e1b026a012478882070026000407081e724fe21e4792401d9e52001472280111c3603cc09a8e9105ee1d043a1872f0e4e2034004845d017a0192008cf29003e0014722804d1cca03dc00e8011005a14d40bf856b1b4a3c941ff80ad012249843878739016218fc0b0402d800a39140268e6501ee004479684b102fe0ac46d2401f80723cac1d78da501b60fac466804d1cca496c38c87bd086610040028e450e261ccc07b801d0e2e3c9c83c8f2507fe2f7200ec01102e600147228e6501ee007c00e8f2508ba00440bf8da501223cac0028e4500861cc48258057247d009620e91b2803f129400881731cca0074792803b08ba001472280491ab205fc6d283ed005a3cb42cc802500ae3c4400f925b02723afc389869f0026079c000402d812203dc258922a803b117400880051c8a012c0b98e6501ee007428d85351e523cb401684791e4e101c94187dd0fbe1e6439987ad250a04841af805f26560f6c920402d8022012c0b98e65076e007429a8f2d096200147228f2901ee18140bf83db1b4a024406d853e803b3564008804b076e05cc0a880051c8a011c4ef802f02fe11b400e802d06ca4c0c262827b021e082c58d401d82fe0edc986932b0ca212241e7801c809b05cc008404b800a391400881731cca03dc01c8da51e56117402187312096024492f8f28807305fc0084025875a0e9479584731e4d00460088f2b1d22009429580b0804b150c008c0111e4a0edc0aa8025031a1a6c114822a804b0044792804d00b23ca40bc87eb03b2009434180051c8a356413d91191d7e3c9c1d3804a804b3ca40bc8da507d63a4402a851b08ba00e2008ce9100b2015428d80051c8a009422e90551cca05e4008402580b23ca41f283ab1d22015428d8155000a391409b801102f2399491186371566076c0158f27081200946ed401180b23ca474880550a3636940c683e5075600147228137032a18dc55987430e8e100482587ad240e4a240088ddb04664044777405982aa22a47488f2901be01640028e4508ba415473281791b4a0fac01c40599d2214b4794404d9d223cb42908541016100e60028e45026e065482a82fd1cca05e46d2402b8526001472280218d363e54010402788ae3c92012c3bb134900562288e1a800b005474880051e5a148405880050a8200560028f2d1e520054200840b21b2376a00ac02502e6399400a8f2b1e520ebc0028f2d0a4605fc6d283eb01b6414492d4025802a3cac70d81411e520ebc0028f2d0a46009c22e849d0f96412c0128e6502ea46fc6d292891bb500960ae8e1b1cca3cac796815d02ca0092013c0151e560014796810b1cca46c496281051c361304012c45117b500560028f2d002a042c73284b1212e46c4962802d0206041470d84c11ab22a8422b8f250b164c3200ac4a3000a3cb4058851f1e510016002805d1e2200ac73280150a6a11dc57d92251c3604fc3158f27009a3ca4012802702d23692012cf1103c2079c0f280611da23bbc75f80251e49009e05589471e49005600a8027006b015c6d24027802a00d40138f26806b49bc03b8dda804f009c792800500ba3c44015817f1cca386c795814722fa3ca2013c005002a009c777814b1e5203546ed83b913dd009e0708f28802b3cac00280151b4a05fc70d84510056399470d80f500ba3c440a380351e4e01341d4870903ce07940308eef1d7e3c940138555018900d60158e6501ea0014074805d1e22051c0a5926f00ce016c38481db1205005602e8f111e56051c0158e65000a052c02c8f270906019c94592c501e2) (ReplayFast.packedGroup 6 0x1db4a0b840d044d024e0fe832f0a8a16fc2ef86a3012620d4a0b840308161ffc3b79036812707f43b89423080a089a047c08f007a0cbc2ef8061188a197c0368fd680c30a4c2fd80d10d821bcc0fe832f046a177c351805b106a505c03083f91f9e0c4419a408f8bf6034436086f3007a207c04781bb15b1023e01e832f046a16fc6698cf902122024306865f0fb61dd45d0403d811e024c56985fb0d8208e4197803d046a0c547728341007a026455e809589a22a92049c08f007a2db41a38a2701322d842688b56811f06e40478a710dde084c2678abc811f00f432793b1150900f6047803d15a5023e2ef8fe30c8a2a9201ec6c1063a2874538803d011d02460448065812208d480a85e300ca1e2a048cb5d09922d9203ed06f0472000411a807c811f2a1413b8ad4811b0b240da408b8dbe0342044c6df280241bc5688011002d021e19992bd1eca1fb2040c213180101fe08e8bf280fb08b45b5403f8472006620d80008023004413f803f001a1bb432b801127ce193c95f8669280220ec47a83230032277c181807e807f1bb4008803f0a8500665c88bf1187230dc58a4011a57e08f400c940900fa00440438081280220ec50e8c3903722fba043d2bf280220ec5798b9103722dfa040c83b257e01f450887c114c901f611e8019095e502437686b10006133c109827900fa020432f844109e2021c1458bfe810f021c5cc8c5f163e131c3c49442810f0ca413b9417143a04ac57a4083955229a413b8a1480fb006425784cf042601f2040c50717f901fe0458a4a80fb29a4251823d2812006425786b104f21bb429d8501142a0a8c5474019a57e01f4a0486ed0cae23cc41d83031542291450c8a6d1502006455e407da80201f4040808309f601fa041c6ed204a05dc40d407f8dda1fcc95f811d28121bb403f818301061adc2d084c5184202b2041c627010e1312040c07d0dda020c04481890a861bb403f8303204a138495f91a1023a1bbca0480810926022c32f85df0d8612a42558c89106608a42d08001098a08d421d8a1d098e283a045caa914422b4400c8a748113502403e92bf011213ec376811d0a860e244ef817d01590226376854081071bb432b86a901064cb408d86210c9e03f2043c3870159020e0aa854281031bbc3768657147a1bb432b9401191216847e792bf023a283413b8a4a80ff1aec9e386bc80fb1bb44ef830300fe01f437686570dde50241ac8a2514f20064527407fa8122b5203ed2bf151901de3808b6480e708e431c800080df0b143738aac80db20d402dc7e11991015e8d084fb00b6015a035c3290bbe40cc40285fe80d309dc01e811c80cf1bbc10940658b7e4cba031c6df17510186561862515c1017e191900e80bb169402c405b8c7a0964083819e80b3123427d91a10126486c29e40578cf6167202ac2c706060d4c1a2404d868a3a0c1a4834f1db5009e28280268097169412740498a0206ec1cb826b271210648b6853c808b0224040877300a2068c139404382e6234c0f98f9e80770b6c08c88c4805b07b40f4828880570f4c2ea901f07f60dfc8fe8368804f3d7c53c4025a8a22b7a010c3a315c100460d78c3a800715ec0019401057a008401294010f56000c0108c4b18ca198c2a382bd14fa1a8c2f280270b0200446308aa10b860f042788b2110ae2d6a013d4010006008462094010f56000c0108c4b09ea0af453e83bf0d463194331854716b62c8499e85cb1e9a20d2012cc6d004e3fca010c003057a29f42698aa10de216242c3821f0a861a6c012845f0686158400182bd14fa1bc42c48587043e01bc2c0918b004100963378003057a29f42698aa108be5004378850f0f56161c2c48581043e150c34d868f0b360afc1a080c3005a28b450a8cf91549008607580ac80231eac27e806d0c964b7ca074003808612a401d9401057a2cdc00187ab00861bc4008869b0ac21a3c28786830b3615ec2a082850b020af41c4940108be4f3c8a5802b0042131431e8343058207142b083230a821384181834106320ba401681ab0c9a0092010c4bb0116422412c83fc8023000c02186f106cd000e02184a909561604a0086f10a1e0af40088b3708be000c0878937010e00840758179263211bc051823b07b20112010cb37013221541a0838903b2107c5288dd91e3e368c22a83ed255a2a345458a53003e2842008c04309565004378850f057a1eac59b845f004248bc0b78010804312a425586f10a1e0af43d5810f0092194c18c86830b360082024c50f008a0f6498c868f0d0612240c440458eb60112010c4ab08be5004378850f057a1eac008c3210682191c34d857b0042075c008404584520622001cf5300064d02012c215008a17b4012404789b6134418a8b10808b2adc54d82e90ade2b62021c6f10a86161c01dc589043d00e61278130806f289450c84f1142d00d611c80dc805f0c841858004805b293451f84db148500ae224836e804f2cdc27f80788043298452984db14ad007e330938e803b1ab4152401b85420bc200ac1c32349004e1ca825480230a54468400f84ca209a004c4e717e900160048f2b000a3914008876108c63c9c0078ddb24de004a007c077001d004e01a800f8012233400740118026002479580110029003e0048f2b0022386c00784510027001472280112242386a007c0091e56)) (q (ReplayFast.packedGroup 6 0x2bdca0080d1174d00f64d9800118161b7c2c0807280671954000900113661b7c6054021804a00040108033008226cc5839401007a3022020c9b3280213245ff8b05007b177c7f59402806700cc010802508ba00f4265811d099219549d883030cbe13ac19486c710623d8c22e8041044a510c573404195ea50040348b98807b0004550802500660004319804928022e9a019c7c900430094010845d107204740008040804300f4012803308ba00040109339023a0106265804c8043193c22e80010d622bc45c284cb023a4ec4a008021170d00ce327803d004a117402a84cb023a4ce49d89401060600cc2ef85ed167d00ce194865f09d61b1c4188f630faa110488486a310660104409806105ce00cc25a861a806700cc5d78af880c3165c17040418c2609bc0208ae280ab193c22e800100c21bac800805480c3012422e8001174e4ce402ac11d009b135455040498cbe13ac19486c7106a1f8422e80011542135408e8cc926722bda01ec0250cbe13ac3518001009200f418282470652465436388311ec6510c50e8ca508822a8201ec025009200f400081b0807b009422e811d007a175c0248839280221345ff830309d600cc76588350fc2289c13e92d08093117431984d5023a132401ec5d700021ac441c9401109a2c1c604802180360082012c0110161005e1a2804d00aa0d341ab8ee48003000436f865700021b7c00880b1004a5004377801720de288453a8a4b186e2b42011c1ff060e1a9c2f08427046a3f542df8807101e3d8c3b1861b0dfe422c17192f5077e0f0c1e3835d049a092c5e383e0800300f418f86ef004a0004a0080230092016e5338a990372284a024c0110162000401286ef007a0c7c011830309da401c4188f6300b6109c024405b944229d4525824722fd012601280010dde00f418f8023002202c42769007106a1f849e583031faa283c506824705ca01240ae84431ede10ba011c01101622a745128a7915be293c2f0842700463f5201ec6ef002202c432788b7109a4ec42d0803d097e110c02d8011016201ac08e403d8002004442685a1252a05742db864f276222dc14e86ef004a138428b803d048601849e59009106a20c43f08f6300fe284c50883df144101fe7ea908b14e9018654e8a2514f2129c56f8a8d03fe001c8f7403d8c9e12e2012c0250646193c36f866911e900963778026800300f401286ef000228f40128f6b002202c4377933900fe135453440258dde009401e80612272004405885cf26722894508806b89aa020a030c02500022832012c03d28023dac0008011004a01a452793390162016e55684d5151900960008f6b060e00445258adf004a1f2418f8087088a297a000c01100021bbc7b59401007a29d456f8025156a28840b6851c80930ca41828a170c3e2852000c0011ed61bbc2008011007a012403480b1142e282c27581a6809317ec11c8b3b06823d7c1828ee5144a257404685bf259a07fc16382cf0f163dec10487710f22222c10c835d0352035c42d92c502f638ec72e8f73044e28ea01ec6df0ff50006377803d0dde289c11885fb0472000436f8a78807b289c2f186b1065e283c00d93330af220d486b4009863a1ac401e89b3001100f6377806d282e139c5184021863a06e4513401b80120084181832f003600f4994805b0f2900f629094168043002401e804900420184035809a80c300f4068881f00221ad461781171a3d008601e80090142197c3308619012607f440f832f00424cd43c588350c2e505c270808e80430124050809b01a21b042fd86f300120c0c01e8093103e08d42ef86190cbe008404b815322260272010c03d01a217ec36086f301260cbc0308c45266a20d4010941680d70c0c0fe881f046a16fc050806b0421028619782350b7e042204dc009060600f440f85df01362f7c61993bf17660c64539409b81260cbc2ef809b266a20d48ce87bb1fb1026e19782350b7e027c5e78661021101260048303007a024c40f832f0a8a08d42ef86a304ee012441a919d1fb2505c32f84e1011e026c5ef8bcf17aa027e6148ff8813717ec06886c1007a207c049800904ee0c0c35185df046a15140248835233a0cbc7ec865f282e138404786f3012e06ac01e881f012609dc19786a30bbe08d42a280090606012441a8fd90cbe4674a0b84e1011e034436085fb0de6025c0308c4500435134010406181a21b042fd86f3012606ec030409797f629cc0dd8c04811f004418e8a7317822fdc0e78c02809307f41048679108900260248009199101d61a180c8803716fc0b8883480131b04008864f007a024c40f832f0b7e177c4048807100a1f6c3b18f4f1ea24b6c7ec94170c1a197c2708075001208440e7855b035242d442586ef17050026327801100360024108401b8022210a004c6c100362fdc5c085a50011006e2ac801a80eb0cbc402876d0fea07147a78fd90cbe1834a0b85df233a00f4403876325b63d4440487db01a2024c2df8075011e2ef45e68b771792139c12884b9179501d619788051e9e3f6432d85df233a00f4403876325b63d4440f86c105f229cc5bd834300e9023e7fc869716f22efc2ad82510f71012601e8093011e034436085fb0de6207c19782350b7e0424330865f17be2f3c0248bd4812707f419785450b7e177c351809326c2201c40287ff1e9e) (ReplayFast.packedGroup 6 0x28d48cd8a36806f01145508645007a010c270803700590116016919703364994246805d1f82128c22186ad007a010c2708013014e167c8d0815d008a17f40bb8282808b29a41298aa4808700b40219197234205740e48a6909b62992021c02d00262a841b9864505ae011a01ec02d007a010c5508645008a011e3d58ac0808b004ca1082d680874d44016403d805a4d440168aa10c8a138401bca310f560cbc0098ac1287220ac37f84a327fe064c29e402d805a024a019cabf13aa2962016c02d088600c60b7809a805b02c401688311ec61bf426b8a69065213348628aa102ba110c04d402d812602c42828ffb27aa135c5538127151d00ae7f980aa802f28540128a2509a2005a012c02b142200942698a18804b00ac50885c7004a004c5fc80b126a201748d08057141e28340ae86410652326a015c02517f202c48cb802c804b00b40188a11006628340618a0f004a138418688c7005605741298a1c804b2fe40588033141a030c50780311422285c0e4815d26820092019cbf9016200c45088a170ace283ca268025942617ac012403189b62852012c013004a28645fc80b10cbe0af451085bb142a19148d9907b2706138402f8a0e805b2864012c4d11429005e50c8bf9002e0094058401781621b9c0198a0b01722882009c01301320c5461640138026000c055401381320c4c18a801315ee134457a40138606212401d82510ca61abc01b80170062004c05085370cde0b5485a82c1007a074c0168579037900c60b392dc802721241818251008a21241028203006209842d585a3109202640098043017608da021c099008e2a842698a7c80271abc0288519014a004a01bc2510332065c01b90af0142234c021820300a2160c0de4037a19605cc0714017800608e41818037068602cc00b403781320c5418182d506aa0a0c01b409990920c0c04c40b38a7a1a642a0404b8d5a0b4c0254033803200cc19d40af8a16281ca0a402380460182056c071011b132403940198d8a0064056808d158102b600c803509a22aa200cc019015a1b9c464800d0a85023637384ff0db21b6c31793ec80331b9c00c4049867202cc05780ab0162012404640b3815e02ac058816f011902be05580af02de2a8c55084cd00e102be19c909b155228b452181d100e102b60cc914c81571b9c01f40a98a02116a02bc05700b1028e04380b481430d0c7d7409d86764e32000c00128dd002e000800a81370004348409780020c2a049c00101a502460008aec80f7000403d4079800201e2047c001166d02360008c168117000442a408980024bda043c0011671021600088828107000443f408180021bca03fc001156d01f60008a9a80ef000451c407580022982039c001158501c60008aaa80d7000453b406980022b62033c001064101960008a4c80c7000454540618002288a02ac00115a5013626b80b08093014c12e823f06020f5c1ec825f006101061a08faa807b09649ab403580022b72019c6750dd100be00085b4804b1b9c0b7818080230004017400980022b82003c0010de600d2000c001000e2852000c00900221f9c003800109922862010c30300e100260038a15000e000450c8009000e2c3400882af267220e45068a0f034e282a004c011000e2ccc0008422800f00240128021007a00cc18f933900222a8c0008aa114fa0c1c003804119ae31aa020c5cb033900f60048025004200cc000801115462e6ca00806518d500ce0008080804300240108001042600cc5fe82871892160436286e1188e0c8c61b8b968067002400880cb154500960048025006600f40208001154201243c688370d925004a0f4049a88650045cc40418002084ca008bfe807b00240129339063e29f445b85cb00022a841e0821317fe0c1c1468b58804b002401981b900ce000455084e7004900ce00480111545009651385df1fd65072004c009209a002400880b110724ce437586df000213240198ba9004a0132019c5d7000229b408b8ac0804b01240194009a8020024012803d008200040e04041804a002401e8021008213540008a7f17d618540dc8c2a80830094004803d000213544b2896917d63054011808b0f0900f60008011184a301c63a82770fce31e2004c02511b2002400086df00e500260108025007a23640208001002200246378c7517ae19b4619807517490026012803d11b201040008ac10002021400440418002004463c84d5185500f60128001007a2b1446c801100021ac40208c7516be26cc00d404191b2000456080012842002201ec66f0c9e0ce436f88f4804b004426480b08043500401280210082015401e8061099231aa030c001099202040328b2280ab0094010803d0992132c32786df200229f2020c025004200f42648025004200f414c9339004246a45cd80250042132401ec001007a010499c804d23522ea2026c0011072413436f8b2b18fa01dc60540418082000436f804d18550106a00800100e500f60008555007a0104024805500c22caca00807c80c3155404440558dbe000461586eb030a320a024c6550aaa000480086df16561bac0488c828083195400080412672018c8004041807a010400086eb0dbe320c5958c2b175208d40ff8307063e01245ec90b50352222c3b5880f0f7d012618381ff046a40bc3c587e10f7d01062e98001275a))) (q (q (ReplayFast.packedGroup 6 0x3e00386450c75002e006800f000e002c0588015155a06dc516400f8032003c003800b016228b416f8275006a005a00cc00700160132007c00b0162003c521801589ae001a007c2df000e002c058801103fe17247b08291105220840ae87e11ef64b341918035046a080400c80af0125002e0038003068e01bc0684009800e007c0374007800e0b7c0058067000e007401780090b4a018400d913b05523e840dc803e8017001c16f801d005e19bc005800f00ca0b540258040801f001c0048263002a0ca40074015800e0b7c34b8014801f006c131800705be00740178009012e00848da910100e23f0430f800f00fe06b47db4021800e0b7c1318097000a0024314802100ee089432e80508043002c003801d001200dc02b807f0c6601c200dc00705be002c1a04007801601ac00d8007004200fc02a4021803a030c032806119f201da00dc003003a05bc030802f04ae00740048077003606b49a0807f003201b47e2401d8076007402380ad01610076039801d00c60f040048077065e012200ec009003a0084024c0610b7e002403b81fd00363d5c2bc8068804300ec0058073005e19bc00483bd078a00640308235009201dc003801b013e14042ea865100d20a0c08b83fb032601ac0ba816b04ae0082024c01d001100ee03f80730012023c04980491d9620d43f08cc900c100be03a802f00b601542a2805900e2192402f807f0076018c21e805d00f6019201dc43d00121984351804f106a20cc81c87c510260124058849709d611ac14d803b0ada01a202fc071005e017c329825100fa02c425c808c80fb01640248063005e017c038807b8016133c44b807280bf01c402d8055005e01d4032805d087610fc03993510162423426a806280bb002433086a3048a20c4027405b807e01660308009196601d2027c009065a19849c28076805f002403a8661065a00bc7ec88350fc23324006402f80ea01ac12480090cc200bc8838076805f01d4035824900120cb40178351009e0a7c3bb88331ff6014601d8068805f01ac03a8009065a198403b85ed274620d43b8802f1fa1013e048802f807600ba016c5fb005900a62fd8028800f17ec0034017822a005a012c5fb0049000e0018016800317ec0004049857a005a023c7ab002d01162a980168087154400b403f8b02005a01ec6c5002d00ee2bd8016806f17ec04040358dca005a018c5f1002d00b60168031003e01da018c029147500b60148a3b005200b451d84f1145d00b65188a2f09d613d4058944d003100a6014802d0d8202ac01a402980620f3401493530d9e00fa018c0ab006100d6058800909b228a2018c71f005b00b437380310067030c0494031809200b4373800b0162005c26b8a430f66295a016c0b9002d00ae18c803a802f2aa401a84d7016200d432284d109b62b045449197079a2ad401580ab0052513456f83232796005c32f937c805700d42688ac1005a13fc015402d94ea00d42688ac109b62a248cb8ab50c8a2b7c32f816d002e4df44019343279500a60b7823e80471b1401f401d865e01da00ac097000900260058008801b005c030400b805a002c3f0803500ee086c030400b801602c4373802d0145002e018806b00ee00b401a800b064e1e54045852d27fd002e3ca802d001a00740248087002a01cc061800b00c9005603a84e1005a00d403b85e309c6139403f8019002a01a40308fd51fba0caa00ac015072e070c223848b21260bb200ec00d0f16007403984e309ca01fc00c850d0676007403984e300fe139400c850d064601ac016803500ee0f542a380610b7e422c25b88ec803b01ac270802d006a01dc2f1801d0cea008c03f84e9003217e49c68323010e1634402876d21d202fc8e3402380ee1694011401d80d6138403b807510020bac0ae80290cd200cc00c84e900fe007404b40338cd20272005c075001602249b1400d801a01ac018c51b005a024c018807926a6071c36780a2801b003403d4023a02a0192006c00d005a00d400c8077010602141938022801b1f943c58077005a00d42858f6b0ff6231c03f800d0d2e01c40ae8497267e14c41a98f1a805b013c031807100061354058401980fa00645d180b080332a3c00c8a5500fa004c0018a990c8a50e44108f4f237202ac54e4019805a006454e8465000600b400c8a9d00fa004c54c801f0065006619c8018805b01f40018a99005a2a7437380d1002d00ce548865f05fe2a3a016c00300b5007e016803700b200cc00f803d14ae0cb45478045283100f6016803700b200cc268801f94b22a845498645003e2862019c02d006e01640098043007a00cc55088310c8a1bf438d8a18807b010c0168037007a134452b89d5008b1eac012caa900da0092021c02d006e0164853808e807b00b401b801314ba2a9c19686610c8a4e0c56b80a90ae100de01b80430b8a15e401e4043806e19742a384d1004a17240218a8f09e60f1442c8a2c808700dc01684d1004a1974009850105061e5c516403d806e025401e832900260e84022403d807a010a022c02d008606ec55384d1006d010e01b8095006e004c3b388211e9e010c26894252831010e009876710521f840168a2b0f564b2c54c403d806e025401681bb00261d9c4108f4f007a29cc2828ffa807b00b40dd80130ece20a44108f4f0fc206ac9c380250f56) (ReplayFast.packedGroup 3 0x50e441488210fc23d3c9b28015203228ba00ac0070b76004ca1c88290fc24d94016800b8016289c00380090016074451e40098016002400d801514f2007424d82d5002e02c437386312535005e0038009002d00760058009002a29e4003801d0dce1d2200ec00b0012005453c833b004500560058009002a29ac32f86c10036001c0098a690c8a009c9c1401b8012006600380030162005e00584d714d10026019800700260c64002806f0012005c06186af005600e400c8aa1155e191432f9383064645dc2f44019800e004c18c8005002e00cc037800909a22a7c0128eca802f000c019400d81a2003200ac01f000d)) (q (ReplayFast.packedGroup 1 0xd400880070026000401a8005007a00c400182ef0016011403c400b8002000c0494001801e002c0148aad00020032007c009001e001c00f85bb0026) (ReplayFast.packedGroup 0 0x801900160014000800300f205bc356851500a6010a002c0010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27931 : (runProg 6 (evenMask 217) (s27931,get4 s27931 0) p27931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h87 h96 h104 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27931 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1038 53),Z4716,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,(R Z5550 u106 106),Z1977,Z1977⟩,⟨(R Z2883 u64 64),(R Z7106 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4114 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1328,(R (R Z4994 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2230,Z5833,Z2230,Z2230⟩,⟨(R u124 Z3085 124),Z7434,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4280,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,(R Z5101 u86 86),Z1499,Z1499⟩,⟨Z2432,Z6361,Z2432,Z2432⟩,⟨Z3341,(R Z7672 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z690 78),(R Z4513 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1760 u106 106),Z5329,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6688 u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1137,Z1137⟩,⟨Z2032,(R Z5670 u106 106),Z2032,Z2032⟩,⟨(R u121 Z2930 121),(R Z7157 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4148 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1368,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1368,Z1368⟩,⟨Z2273,Z5989,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7474 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4328,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5155 u86 86) u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u46 Z2458 46),Z6458,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3386,(R Z7740 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),(R Z4560 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5388,Z1817,Z1817⟩,⟨(R u117 Z2740 117),(R Z6838 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3934 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z4941 u15 15) u79 79),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u57 Z2095 57),(R Z5715 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,(R Z7242 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z302 u15 15),(R Z4184 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1391,(R (R Z5032 u15 15) u79 79),Z1391,Z1391⟩,⟨(R Z2344 u110 110),Z6129,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3211,(R Z7538 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z561 4),Z4376,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5207 u87 87),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6534,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3469,(R Z7834 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z915 u86 86),Z4600,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1879 53),Z5424,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6940 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4076 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1282,(R (R Z4964 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2196,(R Z5777 u106 106),Z2196,Z2196⟩,⟨(R u57 Z3012 57),(R Z7342 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4230 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1464,(R (R Z5056 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2401,Z6253,Z2401,Z2401⟩,⟨Z3292,Z7640,Z3292,Z3292⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4477,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),(R Z5286 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2599 116),(R Z6606 u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3527⟩,⟨⟨(R u4 Z978 4),Z4672,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,Z5502,Z1931,Z1931⟩,⟨(R u53 Z2809 53),(R (R Z7026 u64 64) u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3828,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1079,Z4732,Z1079,Z1079⟩,⟨Z1984,Z5562,Z1984,Z1984⟩,⟨(R u116 Z2903 116),Z7110,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4118 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1336,(R (R Z4998 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2236,Z5845,Z2236,Z2236⟩,⟨(R u124 (R u116 Z3089 116) 124),(R Z7443 u64 64),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1504 32),(R Z5109 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2439,(R Z6400 u64 64),Z2439,Z2439⟩,⟨Z3355,(R Z7686 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4524,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1764 u106 106),Z5339,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z6725 u104 104),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,(R (R (R Z4925 u15 15) u79 79) u87 87),Z1154,Z1154⟩,⟨Z2039,Z5685,Z2039,Z2039⟩,⟨(R u121 Z2934 121),Z7190,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4153 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1374,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1374,Z1374⟩,⟨(R u124 Z2285 124),(R Z6026 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7482 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4344,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1557 32),(R Z5170 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2465 46),Z6474,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3415,(R (R Z7758 u64 64) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z864,(R Z4572 u106 106),Z864,Z864⟩,⟨(R u4 Z1827 4),Z5396,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R Z6862 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z4947 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z5757 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R Z7264 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4190 u87 87),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1395 32),(R (R Z5037 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u46 Z2349 46),Z6150,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3235 u64 64),(R Z7577 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4398,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1609 32),(R Z5233 u87 87),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6542,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3475⟩,⟨⟨Z938,Z4620,Z938,Z938⟩,⟨(R u117 Z1900 117),Z5455,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z6965 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4088 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1302,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1302,Z1302⟩,⟨Z2210,(R Z5784 u106 106),Z2210,Z2210⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7376 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4246 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1472,(R (R Z5065 u86 86) u87 87),Z1472,Z1472⟩,⟨Z2406,Z6306,Z2406,Z2406⟩,⟨Z3298,Z7645,Z3298,Z3298⟩⟩,⟨⟨(R u78 Z632 78),Z4483,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1698 65),(R Z5297 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6628 u64 64),Z2613,Z2613⟩,Z3533⟩,⟨⟨(R u68 Z999 68),Z4680,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R Z5522 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z7038,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1093,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1093,Z1093⟩,⟨Z2014,Z5575,Z2014,Z2014⟩,⟨(R u57 Z2917 57),Z7119,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4126 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1340,(R (R Z5003 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2240,Z5852,Z2240,Z2240⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7452 u64 64),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4300,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1511 32),(R Z5130 u86 86),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2449 u79 79),Z6414,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3373,(R Z7696 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4536,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1788,Z5359,Z1788,Z1788⟩,⟨(R u53 Z2726 53),(R Z6763 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1191 32),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2050,Z5689,Z2050,Z2050⟩,⟨(R u121 Z2938 121),(R Z7214 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4164 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1378,(R (R Z5022 u15 15) u79 79),Z1378,Z1378⟩,⟨(R u46 Z2299 46),Z6066,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3158,Z7503,Z3158,Z3158⟩⟩,⟨⟨(R Z545 u79 79),Z4352,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1564,(R Z5176 u86 86),Z1564,Z1564⟩,⟨(R Z2479 u64 64),(R Z6492 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3424,(R Z7781 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z885,(R Z4582 u106 106),Z885,Z885⟩,⟨(R u68 Z1848 68),Z5407,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R Z6882 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4057 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1268 121),(R (R Z4952 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2149 46),(R Z5764 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7275,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4198 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1418 u60 60),(R (R Z5043 u15 15) u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2354 46),Z6194,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3256,(R Z7596 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z583 68),Z4408,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1617 32),(R Z5254 u87 87),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6550,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩,⟨⟨(R Z964 u87 87),Z4633,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1909 117),(R Z5472 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2782 117),Z6979,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4100 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1314,(R (R Z4973 u15 15) u79 79),Z1314,Z1314⟩,⟨Z2219,Z5817,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z7410 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z387,Z4254,Z387,Z387⟩,⟨Z1476,(R Z5074 u86 86),Z1476,Z1476⟩,⟨Z2413,Z6318,Z2413,Z2413⟩,⟨(R u124 Z3307 124),(R Z7654 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z651 u79 79),Z4492,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1712,(R Z5308 u87 87),Z1712,Z1712⟩,⟨(R u116 Z2648 116),(R Z6650 u64 64),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3540⟩,⟨⟨(R u68 Z1008 68),Z4690,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,Z5528,Z1957,Z1957⟩,⟨(R u117 Z2834 117),(R Z7067 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R (R (R Z4913 u15 15) u79 79) u86 86),Z1100,Z1100⟩,⟨(R Z2025 u104 104),(R Z5664 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z2922 57),Z7132,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4136 u86 86),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1349,(R (R Z5008 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2264,Z5914,Z2264,Z2264⟩,⟨(R u124 Z3097 124),(R Z7462 u104 104),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4312,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u78 Z1532 78),(R (R Z5148 u86 86) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2453 u79 79),(R Z6448 u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3380,(R (R Z7722 u64 64) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z799 78),(R Z4553 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1813,(R Z5378 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2736 53),Z6819,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3898 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z4935 u15 15) u79 79) u87 87),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2056,Z5694,Z2056,Z2056⟩,⟨(R u121 Z2942 121),Z7228,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4173 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1387,(R (R Z5028 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2321,(R Z6100 u64 64),Z2321,Z2321⟩,⟨Z3206,Z7513,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z554 4),Z4364,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1592,(R Z5188 u86 86),Z1592,Z1592⟩,⟨Z2499,Z6502,Z2499,Z2499⟩,⟨Z3441,(R Z7820 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z899,(R Z4586 u106 106),Z899,Z899⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5417,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2754 53),Z6914,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4065 u15 15) u79 79),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u121 Z1276 121),(R (R Z4958 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2155 46),(R Z5770 u106 106),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u121 Z2981 121),(R Z7301 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4214 u87 87) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u124 Z1430 124),(R (R Z5049 u15 15) u79 79),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2362 46),Z6222,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3260,(R (R Z7622 u64 64) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u68 Z590 68),Z4472,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5273 u87 87) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2581 u52 52),(R Z6568 u64 64),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3501⟩,⟨⟨(R Z969 u87 87),Z4652,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1917 117),Z5487,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2805 u86 86),Z6992,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4105 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1320,(R (R Z4978 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2223,Z5822,Z2223,Z2223⟩,⟨(R u121 Z3040 121),Z7425,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4268,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1495,(R Z5084 u86 86),Z1495,Z1495⟩,⟨(R Z2425 u15 15),(R Z6348 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3319,Z7662,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z683 78),Z4506,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1735,Z5318,Z1735,Z1735⟩,⟨(R u124 (R u116 Z2694 116) 124),(R (R Z6670 u64 64) u104 104),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3577⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),Z4704,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R Z1973 u104 104),Z5538,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2846 117),Z7083,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1067 117),Z4718,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1979,Z5552,Z1979,Z1979⟩,⟨(R (R Z2884 u52 52) u64 64),Z7107,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4115 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1330,(R (R Z4995 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2233,Z5834,Z2233,Z2233⟩,⟨(R u124 (R u116 Z3086 116) 124),Z7435,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4286,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,(R Z5103 u86 86),Z1500,Z1500⟩,⟨Z2433,Z6362,Z2433,Z2433⟩,⟨Z3351,(R Z7675 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z692 78),(R Z4516 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1761,Z5331,Z1761,Z1761⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z6706 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1146,Z1146⟩,⟨Z2033,(R Z5671 u106 106),Z2033,Z2033⟩,⟨(R u121 Z2931 121),(R (R Z7162 u64 64) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4149 u86 86) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1370,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1370,Z1370⟩,⟨(R u124 Z2274 124),Z5990,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7476 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,(R Z4330 u106 106),Z517,Z517⟩,⟨Z1553,(R (R Z5156 u86 86) u106 106),Z1553,Z1553⟩,⟨Z2459,Z6462,Z2459,Z2459⟩,⟨Z3390,Z7743,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),(R Z4564 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5389,Z1818,Z1818⟩,⟨(R u117 Z2741 117),Z6839,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3958,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z5716 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R Z7247 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4185 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1392,(R (R Z5034 u15 15) u79 79),Z1392,Z1392⟩,⟨(R Z2345 u110 110),Z6130,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3232 u64 64),(R Z7545 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4380,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5214 u87 87),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6537,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3470,(R (R Z7836 u64 64) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z916 u86 86),Z4605,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1883 53),Z5430,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2759 53),Z6943,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4080 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1288,(R (R Z4965 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2198,(R Z5778 u106 106),Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z7352 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4234 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1469,(R (R Z5057 u86 86) u87 87),Z1469,Z1469⟩,⟨Z2402,Z6262,Z2402,Z2402⟩,⟨Z3293,(R Z7642 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4480,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R Z5288 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2601 116),Z6610,(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3528⟩,⟨⟨(R u4 Z982 4),Z4674,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1933 46),Z5505,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2810 53),Z7028,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1087,(R (R (R (R Z4904 u15 15) u79 79) u86 86) u87 87),Z1087,Z1087⟩,⟨Z1986,Z5565,Z1986,Z1986⟩,⟨(R Z2909 u104 104),(R Z7112 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4120 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1337,(R (R Z5000 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2237,Z5846,Z2237,Z2237⟩,⟨(R u124 Z3090 124),Z7444,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z436,Z4294,Z436,Z436⟩,⟨Z1505,(R Z5111 u86 86),Z1505,Z1505⟩,⟨Z2441,Z6406,Z2441,Z2441⟩,⟨Z3357,Z7688,Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4528,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1776,Z5352,Z1776,Z1776⟩,⟨(R u116 Z2715 116),(R Z6730 u64 64),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R (R (R Z4926 u15 15) u79 79) u87 87),Z1182,Z1182⟩,⟨Z2044,Z5686,Z2044,Z2044⟩,⟨(R u121 Z2935 121),Z7191,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4156 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1375,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1375,Z1375⟩,⟨(R u124 Z2287 124),(R Z6028 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7487 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4345,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1558 32),(R Z5171 u86 86),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2467 46),(R Z6489 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3417,(R Z7762 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z869,(R Z4573 u106 106),Z869,Z869⟩,⟨(R u4 Z1831 4),Z5399,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R Z6868 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4053 u15 15) u79 79) u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1253 57),(R (R Z4948 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z5759 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R Z7266 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4192 u87 87),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1396,(R (R Z5038 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u46 Z2350 46),(R Z6166 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3237,Z7579,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z577 68),Z4402,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1611 32),(R Z5234 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6545 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3488⟩,⟨⟨Z941,Z4624,Z941,Z941⟩,⟨(R u117 Z1903 117),Z5456,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z6970 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4092 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1305,(R (R Z4970 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2212,(R Z5785 u106 106),Z2212,Z2212⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7382 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4248 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1473,(R (R Z5066 u86 86) u87 87),Z1473,Z1473⟩,⟨Z2407,Z6309,Z2407,Z2407⟩,⟨(R u124 Z3301 124),(R Z7646 u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4488,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1700 65),(R Z5299 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),(R Z6630 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3534⟩,⟨⟨(R u68 Z1002 68),Z4686,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1939 46),Z5524,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2820 53),Z7042,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R (R Z4910 u15 15) u79 79) u86 86),Z1095,Z1095⟩,⟨Z2016,Z5586,Z2016,Z2016⟩,⟨(R u57 Z2918 57),(R Z7127 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4130 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1341,(R (R Z5004 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2241,Z5856,Z2241,Z2241⟩,⟨(R u124 Z3094 124),(R Z7455 u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z464,Z4306,Z464,Z464⟩,⟨(R u32 Z1513 32),(R Z5131 u86 86),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2450 u79 79),Z6418,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3375,(R Z7699 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z758,Z4540,Z758,Z758⟩,⟨Z1789,Z5362,Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R Z6787 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z1195,(R (R (R Z4930 u15 15) u79 79) u87 87),Z1195,Z1195⟩,⟨Z2052,Z5691,Z2052,Z2052⟩,⟨(R u121 Z2939 121),Z7220,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4165 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1379,(R (R Z5024 u15 15) u79 79),Z1379,Z1379⟩,⟨(R u46 Z2302 46),Z6070,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3180 u64 64),Z7504,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z546,Z4354,Z546,Z546⟩,⟨Z1566,(R Z5177 u86 86),Z1566,Z1566⟩,⟨Z2486,Z6493,Z2486,Z2486⟩,⟨Z3425,(R (R Z7786 u64 64) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z888,(R Z4583 u106 106),Z888,Z888⟩,⟨(R u68 Z1853 68),Z5410,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z6900 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4058 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z4954 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R Z5766 u106 106),Z2151,Z2151⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7280 u104 104),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4206 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1423,(R (R Z5045 u15 15) u79 79),Z1423,Z1423⟩,⟨(R u46 Z2356 46),Z6202,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3257,(R Z7599 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z586 68),Z4414,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1618 32),(R Z5257 u87 87),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6557,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩,⟨⟨(R Z966 u87 87),Z4636,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1911 117),Z5476,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2784 117),(R Z6981 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4101 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1315,(R (R Z4974 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2220,Z5818,Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z7422 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4258,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,(R Z5076 u86 86),Z1479,Z1479⟩,⟨Z2415,(R Z6326 u104 104),Z2415,Z2415⟩,⟨(R Z3314 u96 96),Z7655,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u78 Z679 78),Z4496,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1726,(R Z5309 u87 87),Z1726,Z1726⟩,⟨(R u116 Z2649 116),(R Z6652 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3566⟩,⟨⟨(R u68 Z1010 68),Z4692,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,Z5531,Z1969,Z1969⟩,⟨(R u117 Z2835 117),Z7071,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1101,Z1101⟩,⟨(R Z2026 u104 104),(R Z5665 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2927 57),(R Z7136 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4141 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1355,(R (R Z5010 u15 15) u79 79),Z1355,Z1355⟩,⟨(R Z2266 u60 60),Z5970,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7468 u104 104),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4314,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1533,(R (R Z5149 u86 86) u106 106),Z1533,Z1533⟩,⟨Z2454,Z6450,Z2454,Z2454⟩,⟨Z3382,Z7724,Z3382,Z3382⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4556 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1814,(R Z5381 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2737 117),Z6821,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3902 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R (R Z4936 u15 15) u79 79) u87 87),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z7229,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4174 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1388,(R (R Z5029 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2334,Z6114,Z2334,Z2334⟩,⟨(R Z3207 u110 110),(R Z7521 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z555 4),Z4366,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5189 u86 86),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6530 u64 64),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3443,(R (R Z7822 u64 64) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z911 u86 86),(R Z4588 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5419,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2755 53),(R Z6916 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4066 u15 15) u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1277 121),(R (R Z4959 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2160,(R Z5772 u106 106),Z2160,Z2160⟩,⟨Z2999,(R Z7306 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z347 4),(R Z4221 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u124 Z1436 124),(R (R Z5050 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2365 46),(R Z6230 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3261,Z7633,Z3261,Z3261⟩⟩,⟨⟨(R u68 Z592 68),(R Z4473 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5275 u87 87) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2582 u52 52),(R Z6598 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3503⟩,⟨⟨Z970,Z4660,Z970,Z970⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨Z2806,(R Z7000 u64 64),Z2806,Z2806⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4106 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1322,(R (R Z4991 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2224,Z5824,Z2224,Z2224⟩,⟨(R u121 Z3041 121),(R Z7428 u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4272,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1496,(R Z5087 u86 86),Z1496,Z1496⟩,⟨Z2428,Z6350,Z2428,Z2428⟩,⟨Z3323,(R Z7666 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z684 78),Z4508,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1736,Z5322,Z1736,Z1736⟩,⟨(R u124 (R u116 Z2697 116) 124),(R (R Z6672 u64 64) u104 104),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3579⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),Z4706,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5540,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2859,Z7086,Z2859,Z2859⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1069 117),Z4720,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,Z5557,Z1981,Z1981⟩,⟨(R (R Z2885 u52 52) u64 64),Z7108,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4116 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1331,(R (R Z4996 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2234,Z5839,Z2234,Z2234⟩,⟨(R u124 (R u116 Z3087 116) 124),(R Z7438 u104 104),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4288,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1501 32),(R (R Z5105 u86 86) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2435,Z6370,Z2435,Z2435⟩,⟨Z3352,(R (R Z7677 u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z695 78),Z4517,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1762 u106 106),Z5332,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 (R u116 Z2707 116) 124),(R Z6708 u64 64),(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1151,Z1151⟩,⟨Z2036,Z5680,Z2036,Z2036⟩,⟨(R u121 Z2932 121),(R Z7171 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4150 u86 86) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1372,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1372,Z1372⟩,⟨(R u124 Z2276 124),Z5998,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7478 u64 64) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z529,Z4336,Z529,Z529⟩,⟨(R u32 Z1554 32),(R Z5165 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2461,Z6463,Z2461,Z2461⟩,⟨Z3412,(R Z7747 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),(R Z4565 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5390,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z6847 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R (R (R Z4049 u15 15) u79 79) u86 86),Z88,Z88⟩,⟨(R u57 Z1239 57),(R (R Z4944 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z7256 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4186 u86 86),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1393,(R (R Z5035 u15 15) u79 79),Z1393,Z1393⟩,⟨(R Z2346 u110 110),Z6138,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3233 u64 64),(R Z7551 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4382 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1607 32),(R Z5221 u87 87),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6538,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,(R (R Z7841 u64 64) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z917,Z4608,Z917,Z917⟩,⟨(R u53 Z1885 53),Z5450,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R Z6945 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1299,(R (R Z4967 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2200,(R Z5781 u106 106),Z2200,Z2200⟩,⟨(R u57 Z3014 57),(R Z7361 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4238 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1470,(R (R Z5061 u86 86) u87 87),Z1470,Z1470⟩,⟨Z2403,Z6294,Z2403,Z2403⟩,⟨(R u124 Z3295 124),Z7643,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4481,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5291 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z6618,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3530⟩,⟨⟨(R u4 Z984 4),Z4677,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u46 Z1935 46),Z5508,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2817 53),(R Z7030 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R (R Z4905 u15 15) u79 79) u86 86),Z1088,Z1088⟩,⟨Z1992,Z5568,Z1992,Z1992⟩,⟨(R u57 Z2914 57),Z7113,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z175,(R (R Z4122 u86 86) u87 87),Z175,Z175⟩,⟨Z1338,(R (R Z5001 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2238,Z5848,Z2238,Z2238⟩,⟨(R u124 Z3091 124),(R Z7447 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z440,Z4296,Z440,Z440⟩,⟨Z1507,(R Z5114 u86 86),Z1507,Z1507⟩,⟨Z2444,Z6409,Z2444,Z2444⟩,⟨Z3359,(R Z7691 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4529,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1782,(R Z5353 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z6734,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1184 32),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2045,Z5687,Z2045,Z2045⟩,⟨(R u121 Z2936 121),(R Z7196 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z225,(R Z4157 u86 86),Z225,Z225⟩,⟨Z1376,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1376,Z1376⟩,⟨(R Z2290 u106 106),Z6061,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7501,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z543,Z4346,Z543,Z543⟩,⟨(R u32 Z1560 32),(R Z5173 u86 86),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2469 46),(R Z6490 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3420,(R Z7767 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z875,(R Z4574 u106 106),Z875,Z875⟩,⟨(R u4 Z1833 4),Z5402,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R (R Z6873 u64 64) u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4054 u15 15) u79 79) u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1254 57),(R (R Z4950 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),(R Z5761 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2956 57),(R Z7271 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z334,(R Z4194 u87 87),Z334,Z334⟩,⟨(R u32 Z1399 32),(R (R Z5040 u15 15) u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u46 Z2351 46),(R Z6168 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3244,(R Z7582 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z580 68),Z4405,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1612 32),(R Z5247 u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6546 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩,⟨⟨Z943,Z4625,Z943,Z943⟩,⟨(R u117 Z1905 117),Z5457,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2780 117),Z6972,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4096 u15 15) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1310,(R (R Z4971 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2216,(R Z5788 u106 106),Z2216,Z2216⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7387 u64 64) u104 104),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4250 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1474,(R (R Z5071 u86 86) u87 87),Z1474,Z1474⟩,⟨Z2409,Z6310,Z2409,Z2409⟩,⟨(R u124 Z3302 124),Z7649,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4489,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1703 65),(R Z5301 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z6634,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3536⟩,⟨⟨(R u68 Z1004 68),Z4688,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z1942 46),Z5525,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2821 53),(R Z7047 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1097,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1097,Z1097⟩,⟨Z2021,Z5655,Z2021,Z2021⟩,⟨(R u57 Z2920 57),Z7128,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4133 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1346,(R (R Z5005 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2242,Z5862,Z2242,Z2242⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z7460 u64 64),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4308,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1515 32),(R Z5134 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2451 u79 79),Z6422,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3376,(R Z7704 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4548,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1792,Z5371,Z1792,Z1792⟩,⟨(R u53 Z2732 53),(R Z6792 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1197 32),(R (R (R Z4932 u15 15) u79 79) u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2053,Z5692,Z2053,Z2053⟩,⟨(R u121 Z2940 121),(R Z7221 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4166 u86 86),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1381,(R (R Z5025 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u46 Z2304 46),Z6090,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3199,(R Z7506 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z548 4),Z4356,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,(R Z5181 u86 86),Z1568,Z1568⟩,⟨Z2487,Z6494,Z2487,Z2487⟩,⟨Z3427,(R (R Z7807 u64 64) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z889,(R Z4584 u106 106),Z889,Z889⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5411,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u117 Z2752 117),Z6910,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4060 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1271 121),(R (R Z4955 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2153 46),(R Z5768 u106 106),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u121 Z2977 121),(R (R Z7282 u64 64) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4212 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u124 Z1424 124),(R (R Z5046 u15 15) u79 79),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2359 46),Z6206,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3258,(R Z7604 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z587 68),Z4416,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1620 32),(R Z5267 u87 87),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2560,(R Z6565 u64 64),Z2560,Z2560⟩,Z3498⟩,⟨⟨Z967,Z4642,Z967,Z967⟩,⟨(R u117 Z1913 117),Z5479,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),(R Z6986 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4102 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1317,(R (R Z4975 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2221,Z5819,Z2221,Z2221⟩,⟨(R u121 Z3038 121),Z7423,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4265,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R (R Z5078 u86 86) u106 106),Z1485,Z1485⟩,⟨Z2418,Z6330,Z2418,Z2418⟩,⟨Z3317,(R Z7659 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z680 78),Z4497,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1729,(R Z5312 u87 87),Z1729,Z1729⟩,⟨Z2659,(R Z6654 u104 104),Z2659,Z2659⟩,Z3568⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),Z4694,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5534,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2843 117),(R Z7076 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R (R (R Z4915 u15 15) u79 79) u86 86),Z1102,Z1102⟩,⟨(R Z2027 u104 104),(R Z5666 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z2928 57),(R Z7144 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4142 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1358,(R (R Z5011 u15 15) u79 79),Z1358,Z1358⟩,⟨(R Z2267 u60 60),Z5982,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3101 124),Z7471,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z493,Z4322,Z493,Z493⟩,⟨(R u78 Z1536 78),(R (R Z5150 u86 86) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2455 46),Z6453,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3384,(R Z7731 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z811,(R Z4557 u106 106),Z811,Z811⟩,⟨Z1815,Z5382,Z1815,Z1815⟩,⟨(R u117 Z2738 117),(R Z6823 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3910,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R Z4938 u15 15) u79 79),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u57 Z2086 57),Z5704,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7232 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4176 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1389,(R (R Z5030 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2336,Z6122,Z2336,Z2336⟩,⟨(R Z3208 u110 110),Z7522,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z557 4),Z4368,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5192 u86 86),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6532 u64 64),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3445,Z7824,Z3445,Z3445⟩⟩,⟨⟨(R Z913 u86 86),Z4589,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1871,Z5420,Z1871,Z1871⟩,⟨(R u53 Z2756 53),(R Z6931 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4068 u15 15) u79 79),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u121 Z1279 121),(R (R Z4961 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z5773 u106 106),Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7334,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4224 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1441 u96 96),(R (R Z5052 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z6232 u64 64),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3263,Z7634,Z3263,Z3263⟩⟩,⟨⟨Z599,(R Z4474 u106 106),Z599,Z599⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5276 u87 87) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2583 u52 52),(R Z6600 u64 64),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3505⟩,⟨⟨(R u4 Z973 4),Z4668,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1925,Z5498,Z1925,Z1925⟩,⟨(R u53 Z2807 53),(R Z7015 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4108 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1325,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1325,Z1325⟩,⟨Z2225,Z5827,Z2225,Z2225⟩,⟨(R u124 (R u116 Z3083 116) 124),Z7431,(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4273 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1497,(R Z5090 u86 86),Z1497,Z1497⟩,⟨Z2429,Z6354,Z2429,Z2429⟩,⟨Z3331,(R Z7667 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z686 78),Z4509,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1744,Z5326,Z1744,Z1744⟩,⟨(R u124 (R u116 Z2700 116) 124),Z6678,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,Z3581⟩,⟨⟨(R u53 Z1027 53),Z4708,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1975 u110 110),(R Z5542 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7087,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4730,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1982,Z5559,Z1982,Z1982⟩,⟨(R u116 Z2898 116),Z7109,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4117 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1335,(R (R Z4997 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2235,Z5842,Z2235,Z2235⟩,⟨(R u124 Z3088 124),Z7441,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4289,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1502 32),(R Z5107 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2438,(R Z6398 u64 64),Z2438,Z2438⟩,⟨Z3353,(R Z7681 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z699 78),Z4520,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1763 u106 106),Z5336,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 (R u116 Z2709 116) 124),Z6716,(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1153,(R (R (R Z4923 u15 15) u79 79) u87 87),Z1153,Z1153⟩,⟨Z2038,Z5683,Z2038,Z2038⟩,⟨(R u121 Z2933 121),(R Z7182 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4152 u86 86) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1373,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1373,Z1373⟩,⟨(R u124 Z2278 124),(R Z6006 u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7480,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z535,Z4340,Z535,Z535⟩,⟨(R u32 Z1555 32),(R Z5168 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2463,(R Z6470 u104 104),Z2463,Z2463⟩,⟨Z3413,(R Z7753 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z859,(R Z4566 u106 106),Z859,Z859⟩,⟨(R u4 Z1825 4),Z5393,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R Z6855 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z4945 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z5755 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7259 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4188 u86 86),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1394,(R (R Z5036 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2347,Z6142,Z2347,Z2347⟩,⟨(R Z3234 u64 64),(R (R Z7556 u64 64) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4397,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1608 32),(R Z5223 u87 87),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6541,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3472⟩,⟨⟨Z935,Z4616,Z935,Z935⟩,⟨(R u53 Z1887 53),Z5453,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2761 53),(R Z6958 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1300,(R (R Z4968 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2207,(R Z5782 u106 106),Z2207,Z2207⟩,⟨(R u57 Z3015 57),(R Z7369 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4240 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1471,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1471,Z1471⟩,⟨Z2404,Z6302,Z2404,Z2404⟩,⟨(R u124 Z3296 124),Z7644,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4482,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1694 65),(R Z5294 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6626 u64 64),Z2611,Z2611⟩,Z3531⟩,⟨⟨(R u4 Z987 4),Z4678,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1936,Z5521,Z1936,Z1936⟩,⟨(R u53 Z2818 53),(R Z7035 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1090,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1090,Z1090⟩,⟨Z1995,Z5571,Z1995,Z1995⟩,⟨(R u57 Z2916 57),(R Z7117 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4124 u86 86) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1339,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1339,Z1339⟩,⟨Z2239,Z5849,Z2239,Z2239⟩,⟨(R u124 (R u116 Z3092 116) 124),Z7450,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4298,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1509,(R (R Z5128 u86 86) u106 106),Z1509,Z1509⟩,⟨Z2448,Z6410,Z2448,Z2448⟩,⟨Z3372,Z7694,Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4532,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1787,Z5356,Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z6747 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1186,(R (R (R Z4928 u15 15) u79 79) u87 87),Z1186,Z1186⟩,⟨Z2047,Z5688,Z2047,Z2047⟩,⟨(R u121 Z2937 121),(R Z7201 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z228,(R Z4160 u86 86),Z228,Z228⟩,⟨Z1377,(R (R Z5021 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2295,Z6062,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7502,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4350,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1562 32),(R Z5174 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2472,(R Z6491 u64 64),Z2472,Z2472⟩,⟨Z3422,(R Z7775 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z882,(R Z4576 u106 106),Z882,Z882⟩,⟨(R u4 Z1836 4),Z5404,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z6877 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4056 u15 15) u79 79) u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1265 121),(R (R Z4951 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2147 46),(R Z5763 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7272 u104 104),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4196 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1406 32),(R (R Z5041 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u46 Z2353 46),Z6193,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3247,(R Z7587 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z581 68),Z4406,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1614 32),(R (R Z5248 u87 87) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6549,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3491⟩,⟨⟨Z958,Z4632,Z958,Z958⟩,⟨(R u117 Z1907 117),Z5462,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),(R Z6976 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4098 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1313,(R (R Z4972 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2217,Z5789,Z2217,Z2217⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7405 u104 104),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4252 u87 87),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1475,(R (R Z5072 u86 86) u87 87),Z1475,Z1475⟩,⟨Z2412,Z6314,Z2412,Z2412⟩,⟨Z3304,(R Z7651 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u78 Z635 78),Z4490,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1706,(R Z5302 u87 87),Z1706,Z1706⟩,⟨Z2639,Z6642,Z2639,Z2639⟩,Z3538⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z4689,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1947,Z5526,Z1947,Z1947⟩,⟨(R u53 Z2822 53),(R Z7052 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1098,Z1098⟩,⟨(R Z2024 u104 104),Z5659,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2921 57),Z7129,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4134 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1347,(R (R Z5007 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2243,Z5868,Z2243,Z2243⟩,⟨(R u124 (R u116 Z3096 116) 124),Z7461,(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4310,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1518,(R Z5137 u86 86),Z1518,Z1518⟩,⟨(R Z2452 u79 79),(R Z6446 u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3378,(R Z7717 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z797 78),Z4552,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1808,(R Z5373 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z6805 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3886,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z4933 u15 15) u79 79) u87 87),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2055,Z5693,Z2055,Z2055⟩,⟨(R u121 Z2941 121),(R Z7226 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4170 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1384,(R (R Z5027 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2310,(R Z6098 u64 64),Z2310,Z2310⟩,⟨(R Z3205 u110 110),(R Z7511 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z551 4),Z4362,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1571,(R Z5186 u86 86),Z1571,Z1571⟩,⟨Z2490,Z6498,Z2490,Z2490⟩,⟨Z3430,(R Z7811 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z890,(R Z4585 u106 106),Z890,Z890⟩,⟨(R u68 Z1859 68),Z5414,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z6911 u104 104),Z2753,Z2753⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4064 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1274 121),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2154 46),(R Z5769 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2979 121),Z7295,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4213 u87 87) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u124 Z1429 124),(R (R Z5047 u15 15) u79 79),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2360 46),Z6214,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3259,(R Z7617 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z589 68),Z4418,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1623 32),(R (R Z5271 u87 87) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2577,(R Z6566 u64 64),Z2577,Z2577⟩,Z3500⟩,⟨⟨(R Z968 u87 87),Z4644,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1914 117),Z5481,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R Z6991 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4104 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1319,(R (R Z4977 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2222,Z5821,Z2222,Z2222⟩,⟨(R u121 Z3039 121),Z7424,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z5080 u86 86),Z1487,Z1487⟩,⟨(R Z2423 u15 15),(R Z6346 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3318,(R Z7661 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z681 78),Z4500,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1734,Z5316,Z1734,Z1734⟩,⟨Z2665,(R Z6662 u104 104),Z2665,Z2665⟩,Z3575⟩,⟨⟨(R u68 Z1013 68),Z4702,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5535,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2844 117),(R Z7081 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1135,Z1135⟩,⟨(R Z2028 u104 104),(R Z5668 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2929 57),(R Z7151 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4144 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1363,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1363,Z1363⟩,⟨(R Z2268 u60 60),Z5986,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3105,(R Z7473 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z514 u15 15),Z4324,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u78 Z1545 78),(R (R Z5153 u86 86) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2456 46),Z6454,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3385,Z7733,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4558 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,Z5383,Z1816,Z1816⟩,⟨(R u117 Z2739 117),(R Z6828 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3914,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z4940 u15 15) u79 79),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2089 57),Z5707,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),(R Z7237 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z281,(R Z4182 u86 86),Z281,Z281⟩,⟨Z1390,(R (R Z5031 u15 15) u79 79),Z1390,Z1390⟩,⟨(R Z2342 u110 110),Z6126,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3209 u110 110),(R Z7530 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z560 4),Z4374,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5204 u87 87),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2503 u110 110),Z6533,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3446,(R Z7831 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z914,Z4596,Z914,Z914⟩,⟨(R u53 Z1874 53),Z5422,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z6934,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4074 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1280 121),(R (R Z4962 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R Z5775 u106 106),Z2194,Z2194⟩,⟨(R u57 Z3011 57),(R Z7337 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4229 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,(R (R Z5053 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6246,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u124 Z3291 124),(R Z7637 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4476 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1659,(R Z5285 u87 87),Z1659,Z1659⟩,⟨Z2585,Z6602,Z2585,Z2585⟩,Z3506⟩,⟨⟨(R u4 Z976 4),Z4670,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,Z5501,Z1928,Z1928⟩,⟨(R u53 Z2808 53),(R Z7021 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4113 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1326,(R (R Z4993 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2228,Z5830,Z2228,Z2228⟩,⟨(R u124 Z3084 124),(R Z7433 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4275 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,(R Z5095 u86 86),Z1498,Z1498⟩,⟨Z2430,Z6358,Z2430,Z2430⟩,⟨Z3339,Z7670,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z689 78),Z4510,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1750,Z5328,Z1750,Z1750⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z6686 u64 64),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3582⟩,⟨⟨(R u53 Z1032 53),Z4714,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5547 u106 106),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7094 u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27931 ok27931)
