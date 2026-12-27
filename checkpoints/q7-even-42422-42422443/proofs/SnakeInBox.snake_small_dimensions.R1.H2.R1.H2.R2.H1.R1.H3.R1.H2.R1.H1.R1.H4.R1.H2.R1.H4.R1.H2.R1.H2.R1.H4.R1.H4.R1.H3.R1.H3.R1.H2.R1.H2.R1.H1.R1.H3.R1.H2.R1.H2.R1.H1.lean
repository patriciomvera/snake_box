import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s29429 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 90117) (lf 90117)) (node (lf 1417387) (lf 126456051843126) (lf 1417387) (lf 1417387)) (node (lf 15638012103) (lf 1135024762163822678) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1153022669206519822) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 13691314252) (lf 1006739467) (lf 1006739467)) (node (lf 1080961228892078224) (lf 16912449656) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843434573) (lf 1022431474018287628) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 1153049058291286042) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 100064484425782) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 7896134304032744914996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1022431475360464928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 1153040263003439142) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103364831690900) (lf 138547391594592) (lf 103364831690900) (lf 103364831690900)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 6510288977) (lf 1022435875286089788) (lf 6510288977) (lf 6510288977)) (node (lf 3326231) (lf 8560262135479863541828) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 113263388508236) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 8855473103149164445786) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 6493992585651732906004) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652990688889487364) (lf 16912523388) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 837764096744439852) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823225868432) (lf 1044959917650018318) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389599349) (lf 7010591498306157215776) (lf 8389599349) (lf 8389599349))) (node (node (lf 819738705199775878) (lf 1080966174076698682) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716906541208) (lf 1135006070466150452) (lf 101716906541208) (lf 101716906541208)) (node (lf 1794139) (lf 1022439172210409508) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 1153029268558086192) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8338730055520019054755) (lf 139647037456484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969377509408) (lf 9372080998813587701818) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076773038304280612) (lf 1022435875822960708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162407))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 11879669903) (lf 139651802185806) (lf 11879669903) (lf 11879669903)) (node (lf 1062963875027697860) (lf 1135039055815114848) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911055) (lf 8191327227616722354196) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1080958477495304236) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 8855401020266358947884) (lf 101716973625493) (lf 101716973625493)) (node (lf 5570600981) (lf 1022439171136667668) (lf 5570600981) (lf 5570600981)) (node (lf 8121147447) (lf 1153029267484344352) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 112159246712908) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 9371864823832450269238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794701) (lf 1022420481317765168) (lf 794701) (lf 794701)) (node (lf 3293443) (lf 7969849224932702535736) (lf 3293443) (lf 3293443))) (node (node (lf 10847144912192706764806) (lf 98967589650476) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 112163609419908) (lf 1135019264605683788) (lf 112163609419908) (lf 112163609419908)) (node (lf 66528037642343) (lf 1044959922616074328) (lf 66528037642343) (lf 66528037642343)) (lf 3408183))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071961176328683662) (lf 15435874400) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131406606508239) (lf 138001326563388) (lf 131406606508239) (lf 131406606508239)) (node (lf 141303419314385) (lf 7010609507207108591638) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11879456909) (lf 981883683873701940) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1144008871808794668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 1022405086678351898) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543862660726840) (lf 7231952429390097743908) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550627467) (lf 1035945570965700694) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 1144014369366769718) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932669026382) (lf 1022435875017654328) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326221) (lf 7969876248729490063420) (lf 3326221) (lf 3326221))) (node (node (lf 3825606697) (lf 113261777895476) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 8855419053356566134862) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 7010609501709550452748) (lf 909421) (lf 909421)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 139650191573046) (lf 1400995) (lf 1400995)) (node (lf 14564335817) (lf 9298239994716249522262) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 1153029266276384782) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5033385995) (lf 14362402902) (lf 5033385995) (lf 5033385995)) (node (lf 3959873587) (lf 7527082324569524437036) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1022398488803180558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 6789149504627947126816) (lf 2007219) (lf 2007219))) (node (node (lf 3556974613) (lf 1135007170581987382) (lf 3556974613) (lf 3556974613)) (node (lf 66524279136309) (lf 8043744285419708792884) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 140752723378208) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975096895) (lf 7674674293757002055728) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1318945) (lf 139646903238752) (lf 1318945) (lf 1318945)) (node (lf 4228358193) (lf 981886980059775034) (lf 4228358193) (lf 4228358193)) (node (lf 12986944728738332016672) (lf 140752723607612) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277083) (lf 1153043563685855302) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 13691027532) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504331) (lf 9298239996915272777818) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1153018271562596372) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 810742499852582956) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538930286613) (lf 918828888426643500) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 1022401787740766228) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 8560118000500578123808) (lf 8389566565) (lf 8389566565))) (node (node (lf 963870385950048390) (lf 1135009369739460666) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 32439015923739) (lf 9371981916323250487348) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 1022418281623388198) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099197104318) (lf 1153035865627951152) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 1135033558995271782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 963882476886474828) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022431477910601798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326247))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 12819243151) (lf 126458199326806) (lf 12819243151) (lf 12819243151)) (node (lf 1062962225558880396) (lf 126451891093604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958095) (lf 6125039690877872898070) (lf 1958095) (lf 1958095))) (node (node (lf 5435957263) (lf 1135001673158066220) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 981879283478380588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 565269) (lf 1022408384944848918) (lf 565269) (lf 565269)) (node (lf 7986798679) (lf 8560226086891635212320) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 1144026464598868044) (lf 10805780629) (lf 10805780629)) (node (lf 4094124085) (lf 981884780768084022) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 1022435874480783408) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 7969930289725995352120) (lf 3383707) (lf 3383707))) (node (node (lf 15503515811) (lf 117659287601196) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 1144026463994675276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 1044959923018727518) (lf 66528037642341) (lf 66528037642341)) (lf 3326265))) (node (node (node (lf 1646727) (lf 3383707) (lf 1646727) (lf 1646727)) (node (lf 7583703085) (lf 17046683744) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 1022399588180606988) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464107210014928) (lf 7969885235038023893014) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14027202705) (lf 1035926879402246196) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 819754094670823476) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 1022425977399590938) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 7969885242734605287460) (lf 1007707) (lf 1007707))) (node (node (lf 10805797013) (lf 119853210615813) (lf 10805797013) (lf 10805797013)) (node (lf 12685058221) (lf 9371981917422762115126) (lf 12685058221) (lf 12685058221)) (node (lf 140202699579599) (lf 140752723574840) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 7969930291925018607676) (lf 3260687) (lf 3260687))) (node (node (lf 11879653543) (lf 12080414772) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1135020364117311566) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 1153035863212032012) (lf 909411) (lf 909411)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 119859250413626) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1035947767908532314) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 1153040261392826382) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 1106016) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 810742497637990444) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595533) (lf 1022408384407977998) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056419) (lf 6936768493214165762080) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 1144014369366392839) (lf 1237015) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 981883681256456244) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8120901657) (lf 846766896543399972) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902398014) (lf 7674692308155511570480) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805772432) (lf 126452897726564) (lf 10805772432) (lf 10805772432)) (node (lf 4228259873) (lf 102261293056058) (lf 4228259873) (lf 4228259873)) (node (lf 811075) (lf 1022431477373730878) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 8560289163674697580624) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (node (lf 6936768500368374268044) (lf 138552156323916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 9372081016405773746266) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 1153022669609173012) (lf 8523735143) (lf 8523735143))) (node (node (lf 13758734477) (lf 837764097616855084) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 7896134299634698403884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 1022413882368851988) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 7969840204539308245024) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 112159246516300) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 9372080995515052818484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 1022424878693253158) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249059068) (lf 1153049059767681072) (lf 17249059068) (lf 17249059068))) (node (node (lf 774711505958748292) (lf 1135039056553410672) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161600707) (lf 981896875664425036) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1044959921408114758) (lf 135805189808295) (lf 135805189808295)) (lf 3457325))) (node (node (node (lf 204807) (lf 3473785) (lf 204807) (lf 204807)) (node (lf 12819193999) (lf 14630518874) (lf 12819193999) (lf 12819193999)) (node (lf 44535523106831) (lf 139646433427556) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 6936723451720333836310) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 819754097288069172) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 1035922479141093420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 1022420479572934678) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783927) (lf 1153040262600785952) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563942553) (lf 1035941173053407310) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 9371927874227233570870) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001999) (lf 140754334122032) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 8560262128882793775160) (lf 3260681) (lf 3260681))) (node (node (lf 1384489) (lf 126455380754476) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 1144026463994839116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807456308923179341512744) (lf 6789122472035066576908) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473723))) (node (node (node (lf 1646725) (lf 3539327) (lf 1646725) (lf 1646725)) (node (lf 11216124826914660876304) (lf 16912449636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125297862) (lf 1022408384273760268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464106941382832) (lf 1153049058022850582) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1812127763) (lf 1135006071070359604) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 7896044232040197341236) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 1022408385615937568) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 6936804525309719674918) (lf 2056411) (lf 2056411))) (node (node (lf 12684845205) (lf 1144034161046044762) (lf 12684845205) (lf 12684845205)) (node (lf 1135011022429913260) (lf 9372080996614564446262) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139652943790286) (lf 1022421581634715708) (lf 139652943790286) (lf 139652943790286)) (node (lf 3277077) (lf 1153043563014766652) (lf 3277077) (lf 3277077))) (node (node (lf 12416524453) (lf 139650057355316) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 9298239990318203011150) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1153002877996924942) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 131953878499386) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 1035947767908565082) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 6789122476433113088020) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 16107233392) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 819749696624312364) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823360118984) (lf 1022424877082640398) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859763) (lf 7969786161343779700768) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238889312262) (lf 927843786880041018) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717040857256) (lf 9371927873127721943092) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564376728) (lf 1022425978070679588) (lf 14564376728) (lf 14564376728)) (node (lf 141304358953151) (lf 7674701315354766327856) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11476967587) (lf 138547391594596) (lf 11476967587) (lf 11476967587)) (node (lf 3825606689) (lf 1144016568389992506) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 140752723623998) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 1153049062854688862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 8707709974640019669132) (lf 13825212494) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 139646433263712) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 1153024868632461332) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593089371192508422) (lf 94567060471852) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 99517816152213) (lf 8486430109994477797420) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973368901) (lf 1022424877485293588) (lf 5973368901) (lf 5973368901)) (node (lf 2023543) (lf 7969849211738563002400) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 1035940073541779532) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 918834385984782390) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402715) (lf 1044959919260631078) (lf 8389402715) (lf 8389402715)) (node (lf 3162371) (lf 7969840217733447778360) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 139646903238776) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9298140910026889052236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 1044959922079203408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 1071961176731369638) (lf 14630715482) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858300559) (lf 1144040757646000230) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191877809) (lf 1153018271696814102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715087) (lf 927840488210939956) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 1144008871808630828) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 1022435872735952918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 6936768495413189017636) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1270064576834265106) (lf 117656670437462) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8389107757) (lf 1135007169977778230) (lf 8389107757) (lf 8389107757)) (node (lf 69825364451415) (lf 855785090914435128) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 7674701321951836094524) (lf 3195149) (lf 3195149))) (node (node (lf 7046766631) (lf 139649520484396) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110232232) (lf 1153018271025725452) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408193))) (node (node (node (lf 1384601) (lf 12214902838) (lf 1384601) (lf 1384601)) (node (lf 16174686377) (lf 138553901154406) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 1022420478901846028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974947) (lf 7969930273233320935450) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 837769595309211702) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9371783757939645825076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1022420480244023328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719037) (lf 8560136018197622521894) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684894349) (lf 126452897726560) (lf 12684894349) (lf 12684894349)) (node (lf 8523341879) (lf 9371864826031473524794) (lf 8523341879) (lf 8523341879)) (node (lf 6510338081) (lf 1022425979681292348) (lf 6510338081) (lf 6510338081)) (node (lf 3211543) (lf 1153040264614051902) (lf 3211543) (lf 3211543))) (node (node (lf 15637881001) (lf 117659958689846) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 9371927891819419615318) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1153011674090078222) (lf 1941675) (lf 1941675)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 11611234467) (lf 131953610063926) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 1144031961552781398) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 7010609502809062080526) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 13825515598) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 17046683768) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 1022435872064864268) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 6789140497428692369440) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 1035927978779656246) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 8043708256622689763380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1022435873407041568) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 1153043561538371622) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103364831690892) (lf 138546787385351) (lf 103364831690892) (lf 103364831690892)) (node (lf 17114325175) (lf 963872581281824826) (lf 17114325175) (lf 17114325175)) (node (lf 6510288929) (lf 999902478013808700) (lf 6510288929) (lf 6510288929)) (node (lf 3162395) (lf 1153049061109858372) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3260777) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 117661435084876) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698537163) (lf 1035947769116541018) (lf 14698537163) (lf 14698537163)) (node (lf 16980484301) (lf 6789140490831622602772) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797105876965343236) (lf 16912539772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6863008549520194945170) (lf 9297996777246626889772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 140752723230734) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 7674674284960909033504) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 1080966174210916410) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 1144013269855109172) (lf 1531963) (lf 1531963)) (node (lf 6376087579) (lf 1044959919126413348) (lf 6376087579) (lf 6376087579)) (node (lf 9445881521099734106334) (lf 1153030368069730352) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 1080990363332509798) (lf 1351717) (lf 1351717)) (node (lf 1441184869865881632) (lf 8043708269816829296716) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 1022439174357893188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211559))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (node (lf 12819243175) (lf 119861129461846) (lf 12819243175) (lf 12819243175)) (node (lf 936861435992506508) (lf 1144046255204073568) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958119) (lf 8560262109091584475156) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 94566926450732) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 963864886311043116) (lf 134702591025317) (lf 134702591025317)) (node (lf 729157) (lf 1044959918052671508) (lf 729157) (lf 729157)) (node (lf 8523800679) (lf 1153030366995988512) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 1135019265209892940) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 963870382258569270) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1024097) (lf 1022424879364341808) (lf 1024097) (lf 1024097)) (node (lf 3416479) (lf 1153025970560024632) (lf 3416479) (lf 3416479))) (node (node (lf 11342766243) (lf 100067101294636) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 1144026463994642508) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 140751984681048) (lf 62129454243913) (lf 62129454243913)) (lf 3424567))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 16107044960) (lf 1450033) (lf 1450033)) (node (lf 122609573945487) (lf 127558583541864) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419314353) (lf 1153024868766679062) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14026940557) (lf 98965106982964) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407757334) (lf 9372080991117006307372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 1022413882771505178) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496542763149099064) (lf 1153022670682914852) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14698111115) (lf 117655797940229) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 8855473083357955145782) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099727) (lf 972878682836893752) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162383) (lf 8560172059089269456956) (lf 3162383) (lf 3162383))) (node (node (lf 7046832169) (lf 117659824472116) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 9298140911126400680014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 1153024868095590412) (lf 893027) (lf 893027)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 1532075) (lf 112162668904506) (lf 1532075) (lf 1532075)) (node (lf 15638077641) (lf 1144031961552978006) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 7969885230639977381902) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 14630821978) (lf 9597722763) (lf 9597722763)) (node (lf 3691405347) (lf 7600869300864496861228) (lf 3691405347) (lf 3691405347)) (node (lf 101553901283135817486237712) (lf 1022399588314824718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 7010510433512864399392) (lf 2023651) (lf 2023651))) (node (node (lf 10182836929063844724740) (lf 1135007170716205110) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639543) (lf 963869282746941492) (lf 8120639543) (lf 8120639543)) (node (lf 6510288969) (lf 1022408385884373028) (lf 6510288969) (lf 6510288969)) (node (lf 69826438225983) (lf 7969822198936891752496) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6509830169) (lf 139646433230855) (lf 6509830169) (lf 6509830169)) (node (lf 4228358177) (lf 8855419042361449857082) (lf 4228358177) (lf 4228358177)) (node (lf 1859683) (lf 140754334220348) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 8191327260602071187536) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 126457528238156) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 6936804515414115024916) (lf 7584211047) (lf 7584211047))) (node (node (lf 11610988683) (lf 810742499986800684) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 918828888695078956) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 1022405086275698708) (lf 14698602707) (lf 14698602707)) (node (lf 1024117) (lf 1153022670414479392) (lf 1024117) (lf 1024117))) (node (node (lf 1253401) (lf 1144016568860000314) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 9372026952319524274228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868874) (lf 846767996055027750) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9408965512754617893054) (lf 8191327243009885143088) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 1144040758115811430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 963882477154910284) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 972886377807675462) (lf 131407277777095) (lf 131407277777095)) (lf 3375405))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 16040583345) (lf 14362280022) (lf 16040583345) (lf 16040583345)) (node (lf 1062963875027648652) (lf 1135033558256894052) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974385) (lf 6789122477532624715798) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1144008872278605868) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 9298140892434703007788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1022413882503069718) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1153035864554209312) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 981897977524863054) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 981884781036519478) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034775) (lf 1022439173015715888) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 8191291218610912624696) (lf 3178761) (lf 3178761))) (node (node (lf 127005875298467) (lf 119858310889516) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 1035940072535146572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 140752723886174) (lf 62129454227529) (lf 62129454227529)) (lf 3359035))) (node (node (node (lf 1187973) (lf 3408255) (lf 1187973) (lf 1187973)) (node (lf 62125695672337) (lf 15435874404) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609439694991) (lf 1022401787203895308) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818464107210014896) (lf 1153035863883120662) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1204243) (lf 1080962875541815348) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 8486322028001467220020) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1022435873004388378) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 1153040262869221412) (lf 1007675) (lf 1007675))) (node (node (lf 10805797005) (lf 119853210615815) (lf 10805797005) (lf 10805797005)) (node (lf 139100905971885) (lf 9372026953419035902006) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144036915530088654) (lf 140749837393976) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326223) (lf 1153035866433257532) (lf 3326223) (lf 3326223))) (node (node (lf 12416524455) (lf 131953475846196) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1144027563506270286) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 1153040261258608652) (lf 909355) (lf 909355)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 12483035194) (lf 1417261) (lf 1417261)) (node (lf 5302214723) (lf 1080983764853325914) (lf 5302214723) (lf 5302214723)) (node (lf 8389501029) (lf 1153049057485979662) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 15435874309) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 8855247897879028072492) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595529) (lf 1022413881966198798) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056403) (lf 7010555469509138186272) (lf 2056403) (lf 2056403))) (node (node (lf 10256632912558071889926) (lf 1144014369970962486) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107974313) (lf 981883681524891700) (lf 101717107974313) (lf 101717107974313)) (node (lf 103972048137830297584074776) (lf 1022420480512458788) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14093884496544365527102) (lf 7969840213335401267248) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1335331) (lf 131950321729636) (lf 1335331) (lf 1335331)) (node (lf 4094107697) (lf 1035930175722487866) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 972881979761164350) (lf 811043) (lf 811043)) (node (lf 3293473) (lf 1153043564356943952) (lf 3293473) (lf 3293473)))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 8707709976289488486564) (lf 139651667968076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448781) (lf 126450683117664) (lf 5436448781) (lf 5436448781)) (node (lf 7449927759) (lf 7231970434992514236436) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046280383705464964) (lf 837764097751072812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568007182266614972436) (lf 8043708252224643252268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 1022418280415428628) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 8191201133424225517600) (lf 958517) (lf 958517))) (node (node (lf 5972893719) (lf 112159112331340) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 8043618185729653817398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 1022425978204897318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304291885296) (lf 7010609525898806263864) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 810740302977712260) (lf 1144046255808168048) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 8486484170782192386124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 140752723689542) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309873))) (node (node (node (lf 204805) (lf 3506553) (lf 204805) (lf 204805)) (node (lf 12819161231) (lf 14630551642) (lf 12819161231) (lf 12819161231)) (node (lf 52232238784527) (lf 1144052852273938532) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510795824) (lf 7674593214670058078230) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 837768495663366196) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 1080958476085887020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1022421579084578838) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1153043561135718432) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 113258758340686) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 100062269800502) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 846777891659677752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 1153040264211398712) (lf 3293449) (lf 3293449))) (node (node (lf 2751782949) (lf 131952938975276) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 9372081008709192351820) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 7674566187574735667212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522875))) (node (node (node (lf 1253521) (lf 12080021509) (lf 1253521) (lf 1253521)) (node (lf 11879686313) (lf 17046683748) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 1022413881831981068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818463007429755056) (lf 7969786158045244817434) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10134659219) (lf 1144013270325116980) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8043618184630142189620) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 1022413883174158368) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 7674674288259443916838) (lf 2056379) (lf 2056379))) (node (node (lf 12684845197) (lf 8926298208) (lf 12684845197) (lf 12684845197)) (node (lf 1564735) (lf 8043699252721969889338) (lf 1564735) (lf 1564735)) (node (lf 139652943757518) (lf 882808887701962812) (lf 139652943757518) (lf 139652943757518)) (node (lf 3293461) (lf 1153049060572987452) (lf 3293461) (lf 3293461))) (node (node (lf 15637749925) (lf 102266795671606) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1144027563506466894) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 1153003977508569102) (lf 1958125) (lf 1958125)) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 12483231802) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 119854821310554) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 6936696429023057936404) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 1089656) (lf 13624369291) (lf 13624369291)) (node (lf 12282388643) (lf 9371765739143089799212) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 1022425976594284558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 8191147090228696973344) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238822162438) (lf 102263507648570) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717040857240) (lf 98962758172724) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311374549144) (lf 1022431475628900388) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358887647) (lf 7969849220534656024624) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013838499) (lf 139646433263621) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969646010416) (lf 1144016568390025274) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731139018789) (lf 140754334236734) (lf 57731139018789) (lf 57731139018789)) (lf 3227941))) (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488437388) (lf 131955220676686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1080990361923141728) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 7969885233938512265236) (lf 16175194319) (lf 16175194319))) (node (node (lf 1216014781417381894) (lf 94566926286892) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 103916265447589) (lf 9298086849239174463532) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973368853) (lf 1022425976996937748) (lf 5973368853) (lf 5973368853)) (node (lf 8523817079) (lf 7674728328156437577760) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 1080976069681348684) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 918834386253217846) (lf 105015911211163) (lf 105015911211163)) (node (lf 745549) (lf 140752723427366) (lf 745549) (lf 745549)) (node (lf 3187075) (lf 8191201146618365050936) (lf 3187075) (lf 3187075))) (node (node (lf 10846928731713944436742) (lf 139647037456504) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 918844288368394372) (lf 9371927886321861476428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 140752723771472) (lf 1908841) (lf 1908841)) (lf 3473717))) (node (node (node (lf 335897) (lf 3375485) (lf 335897) (lf 335897)) (node (lf 1071953479747289230) (lf 138553095848026) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609573945543) (lf 9372081023002843512934) (lf 122609573945543) (lf 122609573945543)) (node (lf 132507057856721) (lf 6936804516513626652694) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456911) (lf 927840488345157684) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 1035922480349102124) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1022439171270885398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466164312) (lf 1153018272636338212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1270064576834265098) (lf 117656804655190) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 68723570810925) (lf 1144014369366736950) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451407) (lf 1022421581366280248) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 7969849227131725791292) (lf 3244301) (lf 3244301))) (node (node (lf 3288670245) (lf 100067638165556) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 9371909873022863589454) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541313192) (lf 7305739392490930634764) (lf 128108541313192) (lf 128108541313192)) (lf 3440961))) (node (node (node (lf 1646745) (lf 12214919222) (lf 1646745) (lf 1646745)) (node (lf 16174686353) (lf 139653412798566) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 1022421578413490188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 1153035864151556122) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 918834388467810358) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 8043699249423435006004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1022421579755667488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653501) (lf 1153024869840420902) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684796045) (lf 131950321729632) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705591) (lf 8043708259921224646714) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 936852083230507068) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 7969885260326791331908) (lf 3227927) (lf 3227927))) (node (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 117654455844950) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1153012773601722382) (lf 1958115) (lf 1958115)) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 12550774955) (lf 12214796342) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1035945568885309526) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1153024868229808142) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 13825531982) (lf 1812062219) (lf 1812062219)) (node (lf 3691421747) (lf 139654889193596) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 1022439170599796748) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 6936714450018637217824) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1080963975053443126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 927840485727911988) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 1022439171941974048) (lf 6510288983) (lf 6510288983)) (node (lf 1139548161054703804) (lf 6936804530807277813808) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364428988556) (lf 138547525812320) (lf 103364428988556) (lf 103364428988556)) (node (lf 139650796044470) (lf 963872582892437562) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510223393) (lf 1044938474623098940) (lf 6510223393) (lf 6510223393)) (node (lf 3195163) (lf 1153035867104346182) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 119860458373196) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 9298194960918998990938) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 6789194534027151147028) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017446539126980612) (lf 17046741118) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9371783753541599313964) (lf 1482805) (lf 1482805)) (node (lf 712787) (lf 140754333843470) (lf 712787) (lf 712787)) (node (lf 991349) (lf 7969822190140798730272) (lf 991349) (lf 991349))) (node (node (lf 7896026202252887867526) (lf 102263642062906) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638710399003) (lf 1035926877187637300) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066955) (lf 140752723410980) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099734106302) (lf 7969930285327948841008) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 126452897874022) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 927853680135880780) (lf 1597507) (lf 1597507)) (node (lf 65427989127239) (lf 1044959921273897028) (lf 65427989127239) (lf 65427989127239)) (lf 3227943))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 11879637135) (lf 14362083414) (lf 11879637135) (lf 11879637135)) (node (lf 8707800064226900869260) (lf 139646433427552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 1153040261795479572) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 94567060668460) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025301) (lf 9371909854331165917228) (lf 134702591025301) (lf 134702591025301)) (node (lf 729109) (lf 140752723279892) (lf 729109) (lf 729109)) (node (lf 8523800663) (lf 7969930276531855818784) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 1135019265344110668) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 8486466144289054965814) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402701) (lf 1022425978875985968) (lf 8389402701) (lf 8389402701)) (node (lf 3514795) (lf 7969876246530466807864) (lf 3514795) (lf 3514795))) (node (node (lf 12282306727) (lf 102266124582956) (lf 12282306727) (lf 12282306727)) (node (lf 47834057990211) (lf 1035940071327170636) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500755017) (lf 140752723837016) (lf 66527500755017) (lf 66527500755017)) (lf 3178809))) (node (node (node (lf 1253511) (lf 3539325) (lf 1253511) (lf 1253511)) (node (lf 3288703017) (lf 983136) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 1022395190134030348) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789224625) (lf 7674701301061115166742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587985) (lf 98964972798004) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 6863008549512073887796) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 846761398985261082) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 8191201135623248773156) (lf 1024123) (lf 1024123))) (node (node (lf 14698373275) (lf 1135024762768031830) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 1035927977907241014) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612375) (lf 1044959920468590648) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211535) (lf 1153029269363392572) (lf 3211535) (lf 3211535))) (node (node (lf 7046897705) (lf 119858847760436) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 9371927887421373104206) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 1153029266142167052) (lf 1007725) (lf 1007725)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 113262180548666) (lf 1400971) (lf 1400971)) (node (lf 15638143177) (lf 9372081014206750490710) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 1153030365788028942) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 14630838362) (lf 10403029131) (lf 10403029131)) (node (lf 3959840803) (lf 8043591158634331406380) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461164236816) (lf 1022405085873045518) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 1153012774809681952) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 1144014369366392837) (lf 12147925139) (lf 12147925139)) (node (lf 8120639541) (lf 8855401024664405458996) (lf 8120639541) (lf 8120639541)) (node (lf 8120967257) (lf 1022413883442593828) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902529118) (lf 8191183127821809025072) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6509830161) (lf 139647037456480) (lf 6509830161) (lf 6509830161)) (node (lf 4228325425) (lf 981886981401952314) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 1022424880303865918) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 8560262142076933308496) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3457387) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 131955086458956) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 1135026961187274842) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 7231952420594004721684) (lf 8523751535) (lf 8523751535))) (node (node (lf 13758472331) (lf 819749699107340332) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 918828890037256236) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1022407285298987028) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 7010609512704666730528) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 927853682484691020) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 1135006070466347060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868826) (lf 1022420480646676518) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304359002353) (lf 1153040263674527792) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 99517413499043) (lf 1144040758250029158) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 8855401037858544992332) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 1022435875957178438) (lf 135805324288167) (lf 135805324288167)) (lf 3391789))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 16040468623) (lf 138552827412566) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 1144040757645852772) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 7010483406417541988374) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1144008872412823596) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 9371927868729675431980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 1022418280549646358) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 8191327234213792120864) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 113258623959118) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 8855419040162426601526) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034767) (lf 1044959919931719728) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 1153035866164822072) (lf 3211529) (lf 3211529))) (node (node (lf 15503646887) (lf 11543511084) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 9371981929517390020684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 140753059471464) (lf 66527500738633) (lf 66527500738633)) (lf 3391803))) (node (node (node (lf 1253509) (lf 3441023) (lf 1253509) (lf 1253509)) (node (lf 7583703081) (lf 16107044964) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 1022405085738827788) (lf 122609439662223) (lf 122609439662223)) (node (lf 8892402629997261095088) (lf 1153040261929697302) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675923) (lf 1080962875676033076) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 9297978767246163886132) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631447) (lf 1044959918455324698) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072827) (lf 1153043561404153892) (lf 2072827) (lf 2072827))) (node (node (lf 12684894363) (lf 119855827910746) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 1135007169977974838) (lf 16980091061) (lf 16980091061)) (node (lf 122610177982670) (lf 140754334187576) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178773) (lf 8191327249606954909756) (lf 3178773) (lf 3178773))) (node (node (lf 15637749927) (lf 12080578612) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1135020364117344334) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 1153043559793541132) (lf 811051) (lf 811051)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 12483067962) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 1135026961187078234) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 6051252713483388846100) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 15436128358) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 9297969755648862617644) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 1022418280012775438) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056371) (lf 7231916398394055458848) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 918836587491065914) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107974297) (lf 8486484157588052852788) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564376776) (lf 1022421580024102948) (lf 14564376776) (lf 14564376776)) (node (lf 115457101795695841518534718) (lf 8191201142220318539824) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 8926462052) (lf 2617548835) (lf 2617548835)) (node (lf 4094107681) (lf 1080966172667281466) (lf 4094107681) (lf 4094107681)) (node (lf 1892579) (lf 1022435875420307518) (lf 1892579) (lf 1892579)) (node (lf 3326241) (lf 1153043564893814872) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 8707655931444491223180) (lf 117661569302606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167947789) (lf 131948912345184) (lf 5167947789) (lf 5167947789)) (node (lf 8523735119) (lf 7969840197942238478356) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 918828890909671468) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 927836087681400876) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 846758100450377748) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549813) (lf 1153024869437767712) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797333) (lf 112159246549068) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559979) (lf 837769592691966006) (lf 105016045559979) (lf 105016045559979)) (node (lf 794715) (lf 1022435873809694758) (lf 794715) (lf 794715)) (node (lf 17249059056) (lf 7231970454783723536440) (lf 17249059056) (lf 17249059056))) (node (node (lf 810742502000967812) (lf 138547391594616) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 8855419052257054507084) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 972891875365814352) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413))) (node (node (node (lf 204817) (lf 3539321) (lf 204817) (lf 204817)) (node (lf 16040386703) (lf 126458467762266) (lf 16040386703) (lf 16040386703)) (node (lf 52232104501263) (lf 9298240003512342544486) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312604388730732592) (lf 1153012774138593302) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 837768495797583924) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1135001672419639340) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1022424877619511318) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781943) (lf 1153049058693939232) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1135020364721520718) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1035927976699232310) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701903) (lf 1022420481854636088) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 1153043562746331192) (lf 3326217) (lf 3326217))) (node (node (lf 3288670247) (lf 11543707692) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 8043744299713359953998) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957033582792) (lf 1153009474932572172) (lf 131957033582792) (lf 131957033582792)) (lf 3350935))) (node (node (node (lf 1384593) (lf 12080021511) (lf 1384593) (lf 1384593)) (node (lf 11879686289) (lf 131956831289446) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 1022418279878557708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 1153018271965249562) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 1144013270459334708) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 837768493180338228) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1022418281220735008) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 1153022670817132582) (lf 2072701) (lf 2072701))) (node (node (lf 10805747853) (lf 9060515936) (lf 10805747853) (lf 10805747853)) (node (lf 4228341815) (lf 918836585008037946) (lf 4228341815) (lf 4228341815)) (node (lf 6510338137) (lf 1022424880169648188) (lf 6510338137) (lf 6510338137)) (node (lf 3326229) (lf 7969930293024530235454) (lf 3326229) (lf 3326229))) (node (node (lf 12416589993) (lf 112162400469046) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 981902372954128470) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 7969714093854136991758) (lf 1941731) (lf 1941731)) (lf 3178833)))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 138550948364346) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 1135026961187111002) (lf 14698520779) (lf 14698520779)) (node (lf 16980517101) (lf 7674566191972782178324) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 1106040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 8043618180232095678508) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118928) (lf 1022431474152505358) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9224480056518695862450) (lf 1153018272367902752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782161559) (lf 102263641866298) (lf 118209782161559) (lf 118209782161559)) (node (lf 833265998702641304) (lf 1035926877187604532) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311374549144) (lf 1022435873675477028) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358887615) (lf 1153025970023153712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476983971) (lf 139646903238756) (lf 11476983971) (lf 11476983971)) (node (lf 1441185969646010400) (lf 9372026955618059157562) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 64328208785445) (lf 1022425980218163268) (lf 64328208785445) (lf 64328208785445)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 11879669927) (lf 13825409102) (lf 11879669927) (lf 11879669927)) (node (lf 114912724033677) (lf 1135033558256894048) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974511) (lf 7969930269934786052116) (lf 1974511) (lf 1974511))) (node (node (lf 13892722831) (lf 1035922481221517356) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447573) (lf 963864884700430380) (lf 103916265447573) (lf 103916265447573)) (node (lf 680005) (lf 1022431474555158548) (lf 680005) (lf 680005)) (node (lf 8121147495) (lf 8191237162221244547104) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 112159112495180) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 8486421108292781178934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1024091) (lf 1022418282294476848) (lf 1024091) (lf 1024091)) (node (lf 3195139) (lf 1153024871048380472) (lf 3195139) (lf 3195139))) (node (node (lf 10847144904496058220550) (lf 1144052852743716988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 109964384813188) (lf 112156897706060) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454243941) (lf 999917871176597592) (lf 62129454243941) (lf 62129454243941)) (lf 3522869))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 1071961176731369614) (lf 139652607492186) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967751) (lf 9372081028500401651824) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 7674674279463350894614) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14026940559) (lf 963869285229969460) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 9371981911925203976236) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 1044959918186889238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164280) (lf 6936804524210208047140) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 117654455762951) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665325) (lf 1035927976699265078) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364418639) (lf 1022424879901212728) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 8191210156016643063868) (lf 3260685) (lf 3260685))) (node (node (lf 3825541157) (lf 102266661453876) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 981897974907617358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110232232) (lf 8560117989505461846028) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3522881))) (node (node (node (lf 1646761) (lf 12483338298) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 16107110512) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 8560262112390119358490) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 927841587722567734) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 918833286473154612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 1022424878290599968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 7674701309857208188966) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 846764701211852940) (lf 131950455947360) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819325111) (lf 927843784262795322) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 1022431477239513148) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 7969930296323065118788) (lf 3277079) (lf 3277079))) (node (node (lf 3959791659) (lf 12214599734) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 1035945568885276758) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 7969786151448175050766) (lf 1958091) (lf 1958091)) (lf 3359063))))) (node (node (node (node (node (lf 155659) (lf 3162463) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 138550679928886) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 117655798054998) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 1153025967741452302) (lf 1663147) (lf 1663147))) (node (node (lf 2885902347) (lf 14362386518) (lf 2885902347) (lf 2885902347)) (node (lf 3959857203) (lf 6862999537914772619308) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 1044959917515800588) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 7969732118148251156512) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 100064618807350) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 9298086853637220974644) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 1044959918857977888) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 7010591507102250238000) (lf 2089087) (lf 2089087))) (node (node (lf 103364831641740) (lf 139646433230853) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228358201) (lf 981886979791339578) (lf 4228358201) (lf 4228358201)) (node (lf 53332287299617) (lf 1044959920737026108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244315) (lf 1153040265150922822) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3342697) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 13690994764) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 9371981937213971415130) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 6936768486617095995412) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121270128132100) (lf 17046757502) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538930286629) (lf 7896125292435443646508) (lf 33538930286629) (lf 33538930286629)) (node (lf 745555) (lf 1022399588717477908) (lf 745555) (lf 745555)) (node (lf 8121131061) (lf 8191183119025716002848) (lf 8121131061) (lf 8121131061))) (node (node (lf 963870386017198214) (lf 1135009369605242938) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638576115739) (lf 1144013269855141940) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066907) (lf 1022413883576811558) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099733975230) (lf 8191291214212866113584) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 1135033558861054054) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 927853681478058060) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 140752723673156) (lf 57731273252903) (lf 57731273252903)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (node (lf 16040468647) (lf 14362116182) (lf 16040468647) (lf 16040468647)) (node (lf 1062963875027697804) (lf 1144052852273938528) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2089199) (lf 1153049057888632852) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 1135001673023848492) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 981879283209945132) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973254165) (lf 1022405086409916438) (lf 5973254165) (lf 5973254165)) (node (lf 8523800631) (lf 8191291205416773091360) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 1144026464464650316) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 963870383869182006) (lf 1548349) (lf 1548349)) (node (lf 1024077) (lf 1022431476434206768) (lf 1024077) (lf 1024077)) (node (lf 3547567) (lf 1153029269094957112) (lf 3547567) (lf 3547567))) (node (node (lf 12282290339) (lf 112161729380396) (lf 12282290339) (lf 12282290339)) (node (lf 56630687948871) (lf 112158239916108) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 140754334449752) (lf 66527500754985) (lf 66527500754985)) (lf 3277113))) (node (node (node (lf 1384583) (lf 3359103) (lf 1384583) (lf 1384583)) (node (lf 3288702993) (lf 16912449632) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 1022398488668962828) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419117745) (lf 1153025968278323222) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14027071633) (lf 1035926879268028468) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 8043600170231632674868) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1022424877887946778) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 1153024869706203172) (lf 1040507) (lf 1040507))) (node (node (lf 981886983751221386) (lf 1135024762902249558) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091067) (lf 9298194941127789690934) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612367) (lf 140749837197368) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244303) (lf 1153030368875036732) (lf 3244303) (lf 3244303))) (node (node (lf 11342766245) (lf 12080382004) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 113256409333838) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 7969885229540465754124) (lf 892971) (lf 892971)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 117660227125306) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 119853479100506) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1153035863346249742) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 1089632) (lf 11476770955) (lf 11476770955)) (node (lf 3959840787) (lf 810742497369554988) (lf 3959840787) (lf 3959840787)) (node (lf 114912858317001) (lf 1022407284896333838) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 6789194540624220913696) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 1144014369836744758) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639513) (lf 9298122882434240004148) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 1022418281489170468) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902529086) (lf 1153022671488221232) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297089471455625232) (lf 126452763508836) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228325409) (lf 9371927876426256826426) (lf 4228325409) (lf 4228325409)) (node (lf 843875) (lf 1022425979815510078) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 1153040265822011472) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 13691191372) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448837) (lf 1144034160576233562) (lf 5436448837) (lf 5436448837)) (node (lf 7584211023) (lf 7969822183543728963604) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611021453) (lf 819749699241558060) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025198314593337380) (lf 9371864818334892130348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1022408384810631188) (lf 14430134419) (lf 14430134419)) (node (lf 958565) (lf 7674692299359418548256) (lf 958565) (lf 958565))) (node (node (lf 2214797335) (lf 112159112298572) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 1144013269855305780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331803290) (lf 1022421580158320678) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304291885296) (lf 1153043562209460272) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 6641602578041397330052) (lf 1135039056419192944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 981896875395989580) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1022439174492110918) (lf 128108608413863) (lf 128108608413863)) (lf 3440941))) (node (node (node (lf 139271) (lf 3449251) (lf 139271) (lf 139271)) (node (lf 11476983951) (lf 139652339056726) (lf 11476983951) (lf 11476983951)) (node (lf 52232238784583) (lf 1144046255204073572) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992464) (lf 1153009475603660822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 819754097153851444) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 94564711661612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 846759199962005526) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 8560262115688654241824) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 1035941172919189582) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 981884782378696758) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 140752723509296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 8191327247407931654200) (lf 3227913) (lf 3227913))) (node (node (lf 8486322021408760414342) (lf 11543543852) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768226848774) (lf 9372026965513663807564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 6493974566855176880140) (lf 66527500738601) (lf 66527500738601)) (lf 3440955))) (node (node (node (lf 1384581) (lf 3473791) (lf 1384581) (lf 1384581)) (node (lf 7583703057) (lf 983140) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 1022407284762116108) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818464107209818288) (lf 1153043560464629782) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812111379) (lf 98964972961844) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 9371765743541136310324) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 1022407286104293408) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 1153018272770555942) (lf 2089211) (lf 2089211))) (node (node (lf 10403094669) (lf 119855693889626) (lf 10403094669) (lf 10403094669)) (node (lf 16980091053) (lf 1144014369366933558) (lf 16980091053) (lf 16980091053)) (node (lf 139652943790294) (lf 855787289937690684) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195157) (lf 1153040264479834172) (lf 3195157) (lf 3195157))) (node (node (lf 11879653541) (lf 138550545711156) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 9298194954321929224270) (lf 5436416069) (lf 5436416069)) (node (lf 1007659) (lf 1153049057351761932) (lf 1007659) (lf 1007659)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 126456320278586) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 1144034160576036954) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 6493974571253223391252) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 15436144742) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 846754801915494414) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 7674638256163890004000) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 918836587625283642) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 833265998702641304) (lf 981883682867068980) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311374549144) (lf 1022424878559035428) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953183) (lf 1153024870511509552) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11208532131) (lf 8053882887) (lf 11208532131) (lf 11208532131)) (node (lf 4094042145) (lf 1135009369001033786) (lf 4094042145) (lf 4094042145)) (node (lf 1859779) (lf 1044959920871243838) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 1153049062452035672) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486540) (lf 119860592590926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 138546787418208) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194343) (lf 8191201126827155750932) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215980696489771014) (lf 981879285692973100) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101716973740181) (lf 927836087949836332) (lf 101716973740181) (lf 101716973740181)) (node (lf 729171) (lf 1022420479438716948) (lf 729171) (lf 729171)) (node (lf 16913440948) (lf 7674701306558673305632) (lf 16913440948) (lf 16913440948))) (node (node (lf 3825410069) (lf 1035940073407561804) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 9371783759039157452854) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305357) (lf 1022439172344627238) (lf 6510305357) (lf 6510305357)) (node (lf 17249042672) (lf 7674692312553558081592) (lf 17249042672) (lf 17249042672))) (node (node (lf 810742502202318980) (lf 138547525812344) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6778626117) (lf 981896877006602316) (lf 6778626117) (lf 6778626117)) (node (lf 8781695141208057757862) (lf 1022435876628267088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391797))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 855780697633505422) (lf 131956025983066) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858300615) (lf 9372026979807314968678) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419363537) (lf 7969786155846221561878) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9731956877) (lf 918833288956182580) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 1144008871808598060) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 1022425977131155478) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 6789194542823244169252) (lf 16577650871) (lf 16577650871))) (node (node (lf 1270064574753816586) (lf 1135020364855738446) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8389107765) (lf 1080963973644025910) (lf 8389107765) (lf 8389107765)) (node (lf 52232909938767) (lf 846777893270290488) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 1153049060304551992) (lf 3178765) (lf 3178765))) (node (node (lf 3825541159) (lf 138550008840236) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 963883576398102606) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957033582760) (lf 7674638245168773726220) (lf 131957033582760) (lf 131957033582760)) (lf 3375425))) (node (node (node (lf 1646737) (lf 12080701492) (lf 1646737) (lf 1646737)) (node (lf 16174686381) (lf 15436021862) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297806) (lf 846753702403866636) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958515) (lf 1153024869035114522) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 837769595174993974) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 9297996781644673400884) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 846764697520144416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347516) (lf 7010609516003201613862) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684894357) (lf 126452763508832) (lf 12684894357) (lf 12684894357)) (node (lf 8523341883) (lf 9298077849736501100602) (lf 8523341883) (lf 8523341883)) (node (lf 6510338129) (lf 891816086956720188) (lf 6510338129) (lf 6510338129)) (node (lf 3162391) (lf 8560262132181328658494) (lf 3162391) (lf 3162391))) (node (node (lf 15637815465) (lf 113261912113206) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 9298140915524447191126) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1153009475066789902) (lf 1941707) (lf 1941707)) (lf 3244369)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1144034160576069722) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 8560009907512451268628) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 16912449541) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 837764095133827116) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823360086160) (lf 1022435872199081998) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007157) (lf 6936804522011184791584) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 102263507681338) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040758936) (lf 1080962874132398132) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564262040) (lf 972867687720615972) (lf 14564262040) (lf 14564262040)) (node (lf 141304358756543) (lf 8191237171017337569328) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013854883) (lf 139646433263623) (lf 12013854883) (lf 12013854883)) (node (lf 1441185969645944864) (lf 1144016568390189114) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280644) (lf 1022431477776384068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309861))) (node (node (node (lf 122887) (lf 3391859) (lf 122887) (lf 122887)) (node (lf 12819243179) (lf 138552290541646) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323533) (lf 1144040757645852768) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 1153035863748902932) (lf 17114718439) (lf 17114718439))) (node (node (lf 927820697673220230) (lf 1035922481355735084) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702859493557) (lf 963864884968865836) (lf 134702859493557) (lf 134702859493557)) (node (lf 679957) (lf 1022435872601735188) (lf 679957) (lf 679957)) (node (lf 8121147479) (lf 8560172043696106668064) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 112158239719431) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 918834387595395126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389353549) (lf 846773493613166640) (lf 8389353549) (lf 8389353549)) (node (lf 3260675) (lf 7674701319752812838968) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120682653817520134) (lf 1144052852877934716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112163408068740) (lf 1080976068271931468) (lf 112163408068740) (lf 112163408068740)) (node (lf 66527500755045) (lf 1022439175700070488) (lf 66527500755045) (lf 66527500755045)) (lf 3359031))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 1071961176731336846) (lf 819296) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858267791) (lf 1144052852273938552) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057660081) (lf 1153022669743390742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715085) (lf 981883683739484212) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 9372026947921477763116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 140752723296278) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466033208) (lf 7010591500505180471332) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111123) (lf 117656804687958) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 100063612010550) (lf 12685107381) (lf 12685107381)) (node (lf 12913153249393756520526) (lf 972878681226281016) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293453) (lf 1153025970828460092) (lf 3293453) (lf 3293453))) (node (node (lf 7046766629) (lf 112162266251316) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 981897975176052814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033337000) (lf 1153022669072302092) (lf 131957033337000) (lf 131957033337000)) (lf 3547567))) (node (node (node (lf 7379454317793767374980) (lf 12483354682) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030833297) (lf 138554572243056) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 1022425976460066828) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 1153040262198132762) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 981884783251111990) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371864822732938641460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1022425977802244128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 1153025969352065062) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87971266199692) (lf 138546787385349) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551866551) (lf 927843784531230778) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 972880880249536572) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 1153035866970128452) (lf 3293463) (lf 3293463))) (node (node (lf 3959775243) (lf 12214632502) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 1080981565830070358) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 1153018271159943182) (lf 1958059) (lf 1958059)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p29429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d263a487caa1ab1aa430986f78dca1bda869c7bb0f6320e43d850d19dce38e41558f3ca02300dc01c8cb71a260aac6aa422184421822433c6f72022219a81fc6e5207e1bda865c1a52195433e14382aea19b21c481e50cb8c2e16343588355050a0c1c2d090c9855e205e40b88390f75431e0fe834b20f1205601a803904ee080411a47af902a213c3d750c5850a0c1c16f4841909e128c4204fcb9f9619fa861c1d31a712fae5f58060a18309041248344a17f01845f580a8a17b18f4105837d04c142ee31c8724a17318dc2da50b79f861f5a85ac839102d1cee01f873a817700fc05d50b38c6216a23a7c8470e9e01823cac7fb031e1f543ca509d80c242740d350b18d52184c2c682cf059a068c1a385a10dee20544278860a153051403f480390061dde42b8776907f217c41f867e97f3063c854877a8edf21643b74beba14e1d325d7c547175d2f6e07681148aaf155c2a5854d0a9e2f6a2abcbf917d6155c6014bf98ab2156c5eb4bf597ba15745fa4be597f215445f24bd58aa615545ea4bb9977214d429d8bc0977330542a08bb88eb3051c090415b82b61d62857c0470096096a3e1c84f0f8542b64278841908219fa3dbc85f0f6d42ae3c5876390ae1d8a854c8470f1d200636484d9100216a2853c8590eb142960a880e500fd428e073807ea14301043bc8114a13f01840d4909d8f321d3213fc27f00fd426e02382608f37211c3cd5099933a268403f509781ba01fa7d4cfa9073542560a9807ea12707f41a9832ea12309dc31e825ca11f0c0c17d80fb028a048a846c1db034d422e378864508461cac346852aa0f71bc4297852d0bfa41ea844d06f0a62182425984b1040e080c014508781ce064403d849ea10b0a8414f902ea06f1bbc3239036a1071bbc366863f0e494176375837b0e89408e07281909053417439247ff909e1ffa2f8c5f10c9e408c414508181d201fa83fc7df0fa54056375837b2029219e43387cb0e1f1b9c387867b065541f67e1885aa0f71a3439550798dd60dd480a507781d2128483ac07d050141ce36186310e1941c606d80bea0df180434b8530a0db0f1c2d4506b8bae41a60fa8320a0cf13c41815065892211d2831c40700fd40c6379821106863e9414f82a120613e8e30e87348f07215c3c147518ea20182108c6f30c0e083c1088fa2a0c316bc2ed47498e921eaa82fc61f0cd14176347833ca0b718b4386482d905a17c282cc6390e45410631084232081415e31e8258a0ab1b3c39150538dca1b14388485d8de60594297852d0c0e1a6c1a247438e862172828c4810ca5413e1058608a09b1bcc10583810c8e1cac3478344a0971bcc10583810c8e0cf4347872aa093082c1b190478c4e02c411b47138dce1c4a822c3d91f3d410e31a87129f831bcc7e0480f90ba217c3ec47458d8e1c4228cc745101d145607d812889ff145403d851889f313fc34684f8a08318ec3044425884a1084014503f903a40f637386c30c621c3a81dc5950c820f6436985b8a043106481050398e5a1c9281bc3810e4940d61c18724a0671d2441485f0a06310a42138028a05f107c20d8028a05b09a4328481b903621b2815c5970b3200a2814c6c50aba1c32813c6230e05409642e885f10651cee39d87630171408e4348830a043189c7f9501f8c5a4076373870ea03709a432950198416097240ed01110cd206e427881a86370c6c2f84801903a20e44005017816208e280ac28906551c36373870ca027054c190501190d2216a807c643039d4036079810ea017190c7e94751905e1d42804c29d0d3a03fc17e500787520f72802c03903ce065c0d942d385d20c5a164c2c90d120b4a0adc8590f190566255852c81f3056c003815881ef03e407b869ca0070a4c19e500182421b5c0914fff85220bf27cfc6d51f3d3ff601b814b00fd3fee2d784011fc93fe60cb81b09fef3fcc30486f102cd3fd60f481e70465119e2338f9d07c20f7c22d83a908813e761fd83fd0881119e2338f9c9fe71bcc10286089fcb012c7f24ff1809607ac03f4fef8c8e0e127f6c16f02e6386a7f5c5290c113fa610086271fcf10743044fe5839e009c1ef4fe387fa116c24f4fe1809a100403f4fdf9daa19347654fdd84520a027edc16902da0b427ecc17502f20b423ccc8590f313f4e0f38fd29faf002400081a70c2e06aa7eac14f03213f4e0258197039d3f4603083c90e961fae42b87ea9f9f102c03f4fcd90b61d243e5883d065617b433f45e38bc6179c33f832b1f97210442787ce9f9301cc28b4fc7894a141426c4fc58c9211ea7e1c8690f95127637382890d8e0ccc7da870e8933126403b849c9f433e842994fc1867e0d0434485f90e093efe3bd88470ecd3ef636b869c9f771bc420e85308fbb1bb4311841d0e0a1a1c29847478e8e1f727dcc6f10956158c211852a9f6f1bc42558563084614ca7d8c6ad0c320d6c37b47cd8dce3ec43a4885b10561f343a1886b0e221c4c33a85e10ded20ae196867710553ed64358fb390be1f327d8c6e70f96219c196867b0e2120ae19785e70ded0c6e42f882a86330c6c03c83189f5f0a6414f81ce9f5b142435f8fab8d4e0c3436f4fa98fae3e9e43488669f4b14c434d83429f4714c47d0c4b1096600a27cfc5950c8607342dc4f9d875e0f8a7cdc6d10e55175e0398079050117562ea807d0bad) (ReplayFast.packedGroup 6 0xe048a9518981f6048a8c3c20506c60cf28c2c6d106fe1c92415c34d1055460e0d185a0a303190436983d90b6545fe20685dea2fb069435885a0a2ab0a148564829a2aa20a437f484f8da2191c427517b840208da8bcc2010c1145de06580a8a2eb069415751738c8e0e04395517186be0a4c899516f86be400a19fc35f067d45b61b182050c4e3fcc34c8342a2d70c2c36f5169884a18228b3c6d30d3945960458028a2c70504090433f85260cfa8b0c80b0dbd457e03e80790a3d4576144832ca2b7051c09351598f7a19fa8abc4190ad920a62f985f91051455634086890e4a17fc19e51538c8e082c414515182a2147c8a7c077032145360a7831ea29701cc250514985260b32883c363220d451e0a18120a28b0d84382503182ca40c28a1c41d224945064368710a27f05947dd513d8c4a44ee1b78704a2730d2c0fe832ea26f1924304513590161f3a899c20b068544c61b38fc0a25f0814801512d835a08ca895c41d0a5544a61d683baa24f1b3431f8722a24b189c0588446a24718641ac86f6a24342d42cf511f8b760f0c2d9511d8a061b6a40ec81d0ded446e32185b2a23313fc7c7511787520f6a88acec308a237da889c3670709216642c86db103320644245111860a0b2a887c145024144360a9851ca217054c28f51098d4616fc36e5107840a0d0a882c1f90bb9440e1af8342a2031d343d381baa1ff097412f8209039d43f6105833ca1f70a1c19650358b7e185630a9034a1f313fc7ca50f78e7a1d9287ac09320e1430604980bea17f191c82a50b3884614aa858c64520a9424e271851ca11f188c37e508d83de06da844c1f70bb141b607d8120a0731a9428686daa06b0edc2cf50178a121b6a7f6c6450e4511ce2fe84729e033c042d38f869fbb0ea41ef4fa58a0e1b6a7d0c02d217d2f6e37290b090d31bc484448018b1e200242fd0cd211d17963788fa08bc717942f1482b8dca20aa42cc6c920d920a6377882888cf013423348578de63e9224ec37b0939213e3779034909b1bcc860484780822f6a422c58f2165210e3759092907b00c484642d3828a0b4a41cc627202d20de37790388e8b1b9c3a2482f82d63fb2411c0e11fb90cbe375832e8b3f16342cf410b805e042a2d4c58f0b5106a601881a8835700c40d541a78062069a1dcc0330771029601680a4814f00b405340a1805a0282051c02d014502a601680a8822f010408b41158082045208dc0410235046602081188227010408940b7807e02da05cc03f017106f602181bc837f010c0df41bb808606ea0e0c04303810f2e02283ca879b01141e643c9808a0f221e8c04507a10f3e02283ce8e231b9c38847ad90be1eb2409c85f10251d4e4348752903321a440c47fd90d21ff23dfc8690f7d0036417800c8f3b20bc3ce475d905e1d723fcc82f10451da641787688fdf20bc3fc47e5905e1fba3efc8470fc91e9642387a48ef7211c3bd47bd8fbe1ef2416c8391059209e41c88369017213c42647b9909e1ee23eac7d510151fa63ea87e8904b1f5441347fb8faa1fea3f9c7d50fe5202640488248f6720243d947a790121e9a3cfc8090f3d1cf642c873c8fc721643f1478590b21e1239cc8570e71201e42b88068f43215c3d0467f908a19fa3aac8430cfd1d4e41e867e80c31d54030474d8ea601823a5c74d00c11cfe3a58060801b1cfc00647418e82003239ec73d0019410e373904286571bac19543338dd60cca196c6eb06590cc637583308e2b1b9c38a45a18b1a16822d1c58d0b450ebe02683ae88af013422b50e7808e439a3acc0490eb142ee37790baa0e3011c83850b98b2a42e286bc49121ad219e30f8866a123080484850598dde4162845c567211541563779054a0030124800500f8096403a806c0372019401e02690068a2b012428a50278dda409a814c635205105663788158a0071bcc8014ff983ce3fe27fdc1ed1ff5073e02581ce87bf01341ef43e3809a0f8a1eec04d07b90f6e02683da87c301341f047278dde1c9a392c6ef0e491ca637787288e471bbc391472b8dde1caa7cdc6ef1f3506c601c81b09f5f012c7d7452f8de214ba296c6f10a590d1637983448a671bc4299452b8de214aa298c6f10a611c063768700834316640d043b38b2e0eca2dcc5950b71048e0248122824b01240924129809204a2093c049024d02fe02380be816700d4059410f806e043a090c049024116de2ca85b68b6b16542da45b38b2a16ca0d7c039035d06de01c81b6836700e40d941b5807206d21ddc03b07750efe01d83be877b00ec1de43c180760f0219ec6f306790cfe379833e86831bcc1a043438de60d0a7d8c6e51f611c1637687048e071bb438146ff8dda1bfa37ec6ed0df943a602390e8803300e400c48158c422052837c6f120dd1ce639c800ca1e70e6476a4097812e1822798cf311e5a1b6478750f187be165c1d8869ca1df1a74082809ca1db12b42578028813b180c300809d205543ae0c38181011a02ca874c0dd08b2439a22bc457075f0ebc1ee50e7812e02fa872c20b06fa0972871c617034a086a870ca670a9e296a27cc04d09f1437e2cc8603036608d286ecf5507323b4a86dd0db0aaa153c5f150db97d2156c60a50d982a60c5a86bc63b083211da00cc067003206ca866c04900960c0a433c63b092219ba3e9c7d30fbe43323e5c6e510cd)) (q (ReplayFast.packedGroup 6 0x111a2e5c2c1021d121e20685da88f31fcc3c0447388e611e2138c63f0e5508b63a687b304e106366f5822d031a01ec03e84871e5e488c86e4487831a01f403d80771bd608b476990bf0c960a044278647063e1ca40938f55048639bc78182db03ae27e450284870a1210247ca418d9bd608b476990bf224e192c0c68f930b0e3e542ee851d1f32484c03c807302a63cbc1408f550c8e07943948243090d06366f5822d1da6372c85f86ef0c960634797922d01d2127c32284190b9601e428e883d8b063e522e1c1d90b85172e72282808b87010c01881950b8606f43d087970e7e172c0d4418d9bd608b4769818d031642fc893864b04da09a486e8397220a3dc47cc884f06320a9415d8eed0062292478181eb1fca073c7c48193008a0fb48d8883c9493010c0ca883d0b8627268fe8796845b37ac85f91270c9608b452489c91c9e3b2c7ef857b1da2177674685dc9c9f42fc116884f1bd627246848a4904d2449c377864b0c8e13fc7688e7f00ea01cc76085dd024e393c76a4e7f893e128420c8e451cfd272642790bf1bd608b4524857f0afa3b0c1cc82690dde192c760849f094219147f684190d1a1a2c72289c90a9614ac4e54ec3a42244347c74ec180ea01cc28e831f1f0929261168deb217e2924760857f22313b067658fdf0af610347684a4987ca01f403d822d04de09b46f5840907fa100c524884f063e3e141cc8ed11d863b04780813f008a0e9c0198fd09f0b482c7554f019da2133c7614e6d80fa46aa524c22d04d242fc325844d0aa2153424c86ef0c8e1c8c52189c90d163fa2116d0bf224e08b42a884831cda01ec03e884f13f2292c18f8a49061617047a6840b1ead39b6116844d217e449c32583e11cda127c07480dd1e4611546ff4e6d845a120c7948f8508aa4884707422d845a12146f590bf109e487c03d807d063e049c912840908160ff47368f2d0afa3a72736c6470e52449c1218e6d0afa3b547558e4fa432393a736cf971cda3e1c7809228a44b3b2c2be92251f1d487e1168485085637ac85f864b243e48b476591198afa4462916c0e90941487e74e8f290afa12847e48f2c845b37ac85f864b243e15e41165225909e01ec093864708120ffc7948f851cd6488426b8479146908b674e92251d9615ec1168ed0a45701f4746c0790a2d08b668491270dde213c3238729048608fc746922b0a3a054c0a385d71d56393c11682db0c1227d420c89f6a45701ec20683ff024e3b547618e4f0b4e48a626b8a48a44b038468491270dde191c3948243047e3a3418084a108160ff42048ed51d863b442d384cf1491487e6f5921f031a3a746ea80c3244237da90fcdeb217e192c90f92210af237546fb92251d56020405c87670eca1dec3d290a7014a084c2eb884f0c8e049c3948e4f048604c474681d705b6489e089800b0375489604081f501721d9485380a50426175c911c84f063d488632382490e51487e6f590bf1d3a15f427f8f2ca4331b642688a4aa29f05448a7921a9bd737ac85f84ff243e15dc90c521f9f2616047ca521d88020f8290cc5751f1d47762eb81909bd742fc377864b01ce48643228fed0d163f540c8807b00f205440a18149094210647228deb050248726f5c26f04d237ac73fc50d0a0a2b0a722c62722f137ae7a98f951cda39141c980ed1ede05e40b68deb1cfe148c8ee521da4363cbc2ba8f2ca437054428e52198c96421a90bcfc3242b1f5c1ce52139f26427e3268f988b8700c42e185bd213d48461cc8f4d0afe4372907c7570ec602da906c07d00ea127a905c57d1ea51cee042873a9bdb0fb43a74487842606340c58f931eaa3c0c2428487072a010c7d08f71045237b2356c60d0d5a0d5c37b52098daa190c0e685b4a40f17dc3038232a40b1894901c6b50e090c0621c843f0c110be6180868f05f148060fc917ea3ff192423b51fd8f4206f28e4c0d723910406080869ca3f7066c0d951f983e6008c07b82c7036547de0858007014147d62748122a3e70bb4172869ca3e30bcc34e475f8f3e1d7a8f7c45b09e20f6a8f6c5230f0d47ae00380a2a3d306ac8f3c1bf0f421e5a3b9c79f0ee5479616d8195037d477e04091dea3c7429c3b251978216465c08a51e187520eea8efc0b923be1d923c3c0f102ae04543bd8786a3bf429c05151dd810602848edc1570f061d5a8ecc08b01ae02fa387cfa71f861c3a8ebc7d90fae3ecc7d3870ea3ab1a6434582fe8fa31bac33c882d0fa221bc38746798cf219f48e9d01d23a33ed419551cf83de06ca8e6c1f10361472e1428307055d418e0728fd495ef00ec8314a9595ee0d2c54a4aa386aa0d2455151c9811602ca8e3c419224930462a1853d1821471640586dca3872a7c1ac8b96a383178480e51bf8ea621228dec0f1022546ee0a582bd064146e604280b8a36f1dec08951b582960b428d9cdad1a6a169c6e051b18f3e1d328d7c145063d46b630c86ab0ded211635286b3165d1f563ea878090371b0c81e881b108946ae03d831e9fbb0fec7ee51a9901621b28d3c195034d469611281b0a3470ef42204a8786b20d341ab8a86a34300ec01a8444a33f1a241a1519d894a1d4a8c8c2992321466e0a18126a333042c8cbc76f0ef1465614c82fca327082c8b7432d850e0d24196519186fa463e1058344a31b2c7c61a81a515a5462e35d8710a2a7) (ReplayFast.packedGroup 6 0x74c0ca81aaa58311b486052bf893e126c95ec61f08914aee1fd846d222d3f3e0748fcea57300cc1f88750a56f021405b52b58d6a06ca959ccaf0b4e32ea958c4d319b94abe9578d4107323552957c395072e34f2956c09320554a8e30192a2a553012402591d4a54f4a9c95452ab96b60dd45cc52a9943e0dd450452a786ee0de44f9528793ba0ddc4f84cb3a50e343c6aa82ad196532760628c9ca54b3e9c38852a384724a2c11b52a18c9a340289dc6250d0a44ea94fc2a9026e042a94ec12d01da044a94dc991207a268294cc24919314a5e0a992858812147a5e5c5bd17954a069408da507de36e2861d2852186348a94ac2ad234d4a4e33185d4a5230bac0e7528f807200d411c528d81060282945c599239d4a260a6851ea50f4a1c65b82a719594a1e15482ab1a2546d618c91b5063d4a160ef81d91a154a0e01980311a2d4a061fb83f31b3d42760ca909c9903032c0698c80a3ef1dbc8fb527f805e00cc65c527d858230ea93dc64d0459349e6938d4d03aa34e2693c1e303b2349a7fdc3ff1ff549e63329104a4ef32ec2698ca6a4eb01d40398320a4e701ec03e8320a4e3030c3a8526f82b6063a936c3e90e9549ae1858ae89bf716540fc85db00f60c8261dc5991bf530d661a8c330b9230ea61ac5bf0b8230d2934cfc30f69499e22f83dca4cb166c67e5263825e0452930c14524bf1a2c34b85950b2e13f427d845b07b949766e6925b9b8a1b646b44e13a4b2384c68152598b0a160c6db51f18b3246be0f981b2a0c3369c2638dc4a0b3118c8ec50098b2e0ef27fdc5950b2e138c1ef4fe59b8a36ec2c38d089fbb0b6c6634e138b0234026f9c0371be538366918cc3055635924bdc403077925de20180e3087a1282497c59500e201bc01a85d9125d25ce6b283991a9924be3008595007625dc4b9897b089216f44978c87086a3692704c0e30935381e3d0873e9c03157451c4dfb83e206ca5fac7070aae2fd26dfccf519de0aac6554d4f9a1235a41cc8d4e99b736bc6df84d319b537e613b866a9be703d4046902a9be31cb482c4ca5881619945c0c0e9093d265e0b1815f0051257631686bb203911de2ac854f17050b1e5c08553170d04a6200899681fb01046f980431bf6011470680fd02520bac700847709ea38444ae840107f6384c1638e0892bb010c6fd80451c1a16c470489971c260b1e4ae8df9098e0b1c6f84477808a383423b84f51c2111de8068df1008a38342638e0907f601142d88e0c825301147068477025216c47044129994a37c40228e0d025213a42638e10994b11dc0228e0d025213a470880fd008637ec80682c7058a37e470085b11c122574709899783da41824aec6d90b36265a2d8c3a9077911de0228e0d025213a470883fb09863822094c0451c1a11dc708812900f60fec0928e0901e6131c6f8412988ee3844094802501e637c426383bd1c1111de0228e0d028e11da07ec0451c1a03f427ac14709d211de1ff851a8763108c23b40fd876237dc0a180431bf601147068ca51946257407e85b11cde048207ec0431bf601147068ca51946451c012802301fa073c27a807d07bd25761d88df70286010c6fd80451c1a329465182f505ee0bcc175900909ea048a1d8c0431bf601147068ca519463f7427a83b112ba0bd41758e07071e38024aec0451c1a328c7ee8ca5008637ec2d884f512ba3f9470044f589de13d434e4fdd808637ec7ee82f31fca46bc7004fe587320e3c6ff82431c0d3f760f481eb1bfe0e647004dcb8f1a1dbc085495d828a372c092829701fe1a721d8ce11008637ec0228e0d194a328c7ee8e0907623f4c7fd8df91c26166c4ae8507132d0ec61d882f505ee0bac8048122876301ec03c83df1fca0ec417b91f0a4af07ac0e7500d8282403292ac197035d083e14f820f0679494e31382389f331a8c7cc46598cbe19643045251883a14ba8b0c3790e8a0c2c8b0886ca49f0dfc7cd524d8d8e4072925c1f1036d49263b48788a48f20743864673834a4562338c6730be619c2922d06f0c11490e0a18122a4831a6c2938211068940968919025205948fe2b2872aa47b488c327523b9d2e3adc1c68ea290b318bc2c785c110b148e625584f6a46f172436d5235a0fe21c480e52338e5a1bfa7e8c617061a06947e8523186f2407240ccf970db516a636d88190b5148be80e85eb065548a63dc880b215a0ac425d86dea44b1b74911c80b10694886134821aa19f0c34867521f85320cf2816c61120590ca62f68329107d45668e5828522b148660f981b6a427101c1e05211850a1d4a905c62d06ee1f428fac30b06ea431c85bd0b70735471637786d123630a4434e518384d20e6a890c1fd06554446437886d216a202c2d086dd03464442776ceed10dd204e4098832a233471443650dd8b923f462d08f970db93e662e4859e9f2f204c4254f89a24221427c2d0b523053d560a88f0381ce0642780c297021a0b32776c8270ca13b560888ffe9d870594760c4ab1f752b2e76085350a862b2a760cac71d1b14f456a4e7f8932128406e847a9cdf03fc07e869c9c9f10643248e448ed71fcc3b54a4994921cfa225c14723e9110e22585f708851e560698795091137ae14f820f0685372e0a281eb05d60c721e7c5a7037a0f3c3f987a894931ddc08947b3805a033c39f443b88760eea2eec5f90c0e))) (q (q (ReplayFast.packedGroup 6 0x1b72801c20b20054f260798122a78f18f413b86210cd608cc2dd81a327854f163638fa71f8640742f59078834308240e381a0a787184c35485a0a76717249cd51c18d761a843ec87d70e863e9c8e086f683874f041018295035a06841c182430386481c9d9852b0d0e46d29e0d3bf132e14b429784b3085200a29dfc4b1084e14aa9dec41d0162189c224539b8d824e6a9ddc03900de00dc036831f05914ee60d681a0a76f1a5c30453b58526441a9d9d3b30d3614aa9d9c52f0a561a1c25882cb035a265a9d8ceed0d760e4c9d7c5c9223344644ae53ad8c3a20dc34086fe9ddb18b4305895d0b923bb29d5c349034a448493490cea5b30d2430593ab0e92448290fc62d06aa09a496c45ffa30a17fc90f53ab834a07f491053a9869a1bdc42d8fc306ee1b1c83c85eb10394e9e10086210c110f6e7cf920908020f6a302c6b10b9218128e7c62724a6473c11b5225a44a19429d2c6170d6217243028f9722f94e8e8d4895c903b207480e5121850e0d3c890460586121b0436e409b8c0a026a9d0c40925d9029e0e980a6856f052c15b51618d76458242cc3fd0a2d1b2636488589fa31ac47e850f1809a43c280ac6c720294dee061937a8e1f0d2c387530b81e24c2a923c1d9266917be35d924688ef04bc0c742c788ee0b1a194c5ef06514e7e0fc8486a3c3100c8f046798bd219e286fc5f521bd4936316924ca73318749cc53918d9e4e42851c04921454dae1b7936aa5af04dc96b52e781924b9a96ac0cd25a9114e0648452a5c70fcc971475f82661d7a052c0c901494a560e99294925f17d449751df8186477a884c6bd22114e360a3938ca70b07cc9c2443b881610ea22ec40108b9480e1b69202a73b054497f50d983f24362991c1ed26454b6e36792daa34f074c8d34f998c163e62951c5f52545172e0a585caa3df0ff48f751a583de4692423c12d108d20de31c8836904707d441140fd807e03f22d8c3fb0b6148d6202900884e31b34138511787f6445a22bc3fd08ad401e1fd90069ff300e47fc501586f648d480a409b8202026c0b3521f86fe487a9bac29726e94216817908502ba0d0a9cdc30b0db9433e35390cea2f709dc8bd539986de1cb4381539786de1c0a8e9c10d05a117862f085e723a54e5636a85b8a727103428f53918c7e09c427885b8a0cf3e7c0e69066a12b07d484a538f881619940fb85dea71b13ac092538b907e1f0416f538987ea035439f53878c461c121f0c3fd08b60f829c2c4070bb54e0e32491d8a7030104099874e84ab06540d44097841a095404b50c181ba118c860537f8c9211d29bec6210cd94dee21a91de8f271e7c3c9535781c64d5a7e7c1f71f9d4de604d80990c1116ae215931888bb16ac22e83dca6ef10f498c5375852a00a29b9c63b08324dc630f8608a147050c85150bb8d9e42ea8fac34b23e93fce8838ff326df05840ae902aa1af187c20c824d21ad4c9e1fe83dc84bf46e40789326800f1d8c3bb80b9000e044a12bc25f0bfe095a9b6c20b06814dae8c386250d121c129b2c14326ca048c259852aa6d30a6487e536781b243029b2c1432592462429853638956159429553618d92141c42c52478d42491a9afc5bf10014d763a8935b900a144a9acd0a726254d5e21e80b2a6ab1d3c3b380b6a6a714d40ab43cf817e11341e752ef87b64bbc1ef4101820604029a8c433269f020406180a2a61f01f428f444f889e4c3a9a6c19503754d063bc90a726814d2e22691b8a693005c008814d268f102403f534587fe01fa9a1c3cb089a4762973c08525cd4d0629b80a2a4df49bc051533f854a0c6299ec7f300c14cee201843d07754ce621580a2a66f1d443c8818ea66b169c0e0533389ce13fa849c3ff02a2424a5f5c083019e2fac98a5331880a0ef2232c1510a3d08ee2068464846308c42fc823aa65f132c28d532d822e4cae23c83cca6531b542ed53279f7e044a232c15108c94c9624f8f10a01f073c80785b2a64716bc0e74dcb9b96063a990c153081a146a98fc0170022100c851531d8fd60f342658126a637020405b531987520fec1dd5317880a145a98ac0cf0862028a989c08301454c46367856925bd4c3e1f483c8a61b148c528530b825e2fe408a530983f201fa983c15101b20642982c3ff07b54c0e0f98fe0914f229c452807ea60307e419052ff881214726f6c0451bd94bf6008801700fd0b0e007801500fd0ad616182b50d3947de85391f6a5f710d405152f980e64bde03b851ea5eb1024073849aa5e70eac1dd52f18812116c27183da858b07e42ed42b7821e0adc162869ca5df19042da52ed887a0f02048c08f01221822970c4e725c14bae204814709ce145a229c45301714ba620383bca4ab079c92a52e788a202e2972c0b300420eea971c3a70b4e0f2a052c08108620292970c1472311119601a80df00fd116622c84650c114b7e322872aa5bb1a8437b52db8ad245ca387c37703fa1c3a858c56921614b663638379060e3ea480e520586d648125dcc3ad077d2ebe96c8bb90a862eba96cc53d17710936120824d0c111d7e2698114814f029c3af91a6a5af03bc155810aa5ab085c05252d3828e139c09152d18f4e06fa967c02700460ef403d810ea59b01dc03a83bd004e06ca965c12f01e22fe408952c989da03fc09152c781f61d62962c46d07b53f2603b8fc8a587) (ReplayFast.packedGroup 6 0x432c5898ac90692433c8e5836f0162098c0d18230a1971a948b58851216a502c25e8f98821349ac86582890212129c6078b110b920d243dd50cba4d62ba45a98349050e17243dd41098d4a509ca05810916352b9639b862324061a949ed853515ca1c141b3836f15e62ccc5c493a515392b9631192030d121be487e8ae515e62ccc5c486c10b92432c86e8a9d034652761008838a9374e4c2069432a7b7188c9ed949b170d4f6e3119203293618163528af517222cd430282850b1a1b049ed549b86ce1c1434490fca927484442450fd870243f2908c6c124212896a498a24a9331bac14486c1237e45aa512ca270a6a28926c9c6eb06ea0a24360916b1b2646fa8bcc625227645e2a4bc405078148a69148114a1431cf409690a0a7ab18ac2e086bd27a952564fe94271399524e2a0948ea923482460c548f8a762942137c4810a0e3da2084c34904de042233dc3550cf5400e1c09002a91b2a641aa8ae8a4d70c34935516b8d8245aaa45cb95166a4ecc5c84ae5861a0c2c572510ba4e6442a9b5c38126d5522620e8446a48b1bc40b2820b248945c60b29170a90f1b6c261859ea8cf0dd4a335485837242e2a41c5bf179952061af820504ee411aa3fc14520d13f362878511266d1b2e2a3853d1775178e1a686e506ea0a2436585e31f9a1bdaa3ec6010d3951ee1af93688cfb17b433e832aa8f3108c2975477a2ba0cb457754758e721d5aa39c26304690ce62cd83b8853f082c1a28341053e0a8419c85fd0852109c9f3804b005151c601a803702fd440e1499102a8df0fdc244473b8e761fd2a36d07d224551ae14391be8d570d34355946b28be179c96e546b869a1aac18586c1051241e4a2f87cf25ba202c2f184b70dbd51a636d84b91f31519e1a686ab28bd51967d294638b764822a30c04b009a16e23c9c7930355517e42d8fc310c2202c3e1830b0d820a248ae907927fa1b7c17081ff0a221e1aa2ec30b27f9516e18693fca8b31b0414290c4a76b05949da545786c640c291cc19705fd460e1af90309c0f1b3c91c480fa246203c8c142e382ca4942145c2e105c60a2c0218e07037942ae855818ea8ab1e2c0c7526f8106032c9375199a332044a6e5c0ef026a372aa29c5c10d7a1b72a28c5c12059460e1ac9182a89f1e9c3a0544d841a08240144fcb8dd60a2486386cb1f95512e30b859ea893431c89a939aa2bb0dd48ae5229801a1df2867c349061a0dd4914839a902f186c1a486a5034a0edc86788170b45511e35287b910160ac426286dea88b46fc9fe53f589561a72819c63320650a7614e8028866305541984fa58d4a3e9210ec611216a1ec44138f99043a19541da809f27e9086e0fe83490436434c86753d5a7aa40b2a15d3c104124eda613d209184d4ff635293fca8471a94a2252018d4a50aa3ddc6a50f760ac426284c928461b8a3ddc6a50f753d8e26284c91ec23d8c9008f34a88b1ee440582b1098a1b8a3ddc7bb0f7a42d442a8f9909861b8aa21c64908461822a20c3b71f3150fe1de8442a87b073417d543b82aa14baa1cc6d5039a0bfa9e7d209279e3e7aa1bc62324053e9635f8fa4a86b01eca19c0790bbd19ee30881a50b9243742d0867b219150c630585c90c9d204e31785c90c160edc2408f991026193aa17c201208d42de1a590b7224150b62eb940682131f3c0849078a857163c35e93d8a7731e7c3a045c3852a4ee2194c63f0d9a16d2137c375069248a41cd826f050e1a942e1410986ea0d24914839b04de50ac36082870dd61a942f683290cfe45643e0884b0f7a0422a15c349050e1a941ba922922ba0e6c3e7826f0b871ee43e1880b219e042615881090b8550a62f68332a4531b041a48287061a1bac3ed87d9218a3ecc2f69078a18b1a9491445c38d824e6c2e190c4a8270ed49de512fa82644ba9dcc2032771509e13491f4a84b09a41cf409b81360404304820d02cd12d625a8166a7671a941db93b328473e5c7cc4f9b8c8e0e0c7cd540b8b1a1bac144940a885b10b432954219f6644e2a0fc02502cd507650e941b8696275aa0cc58d0ce5505e0e494169fcf187c7f351558d824552a0bc6d32171505607080b2a82713142648f44a25f38b42618e2ea0a302c40c34f1f86ba44ba5b6cf2b09863c7a596c62f20a12bb65768b2d060e2db2576c30b15d94db61c0936ca82314b4297869b0c0e0d0aa07c68d0a6550361c0918ea1bb182c86e4f079e663c1c1cb8ea0a8171b048df93b2a813182c2e48f99102619421d5c3ab077d501e0fa831ea80b0e6c3a38854a807101c2ef5401834a29ca9b4c37d26d14ffe541830d13e14ff635f85070dbd4fae9f58b2f060e2dba9fdc6250e094fe60a6810ea7ef16f462d53f588fa110a9f9c14702454fc60fb8280a7db4fb41c6838f1d314ede9db852aa7df170462653ed9e160e4475253eb861a0c2c57753e981d20a0219cc69b067214c29f3c25920e209829f2c7590a01426e025909aa7c7071c12d53e1817e095a9efc61104394f760a28320a7b74f6442544b5804212d29ecc6e9094e20fa9ebd39b0dba2bb61868aeca7ab488c36d53d3863e0b3a9e8c0db050149361bc924c9f0b1724351860b1dda2574131886f1f0a08ca9e7c1f90802177a896d3c1040644b20d0c291035a06829e6c1cd07b60c0c17d8025028a048a9e5c1cd0daa482417d85bb060a)) (q (ReplayFast.packedGroup 6 0x29a2a50ca6914a2156c51c504f8c7a413aa4acf6f1eca131c71c54538c320d6440e5391970e14f45cb50dba1b6311a927c53d1881435e4c2853d12d940ce31e93a68c0b101428f44158b1e10548194331a1ae219a197c34d06962b52084d4a1065e1814198924f2722514c27f926b063204243529495094a141c6b18d5f2946529e1b381650fb952963778647209d528e57a82731669528619786050662493c9c8945309fe0424a498fed227642eaa49c6eb24d60c6435284a50a0e1afc9fe8d5f1096526441f828715d1514e27f926b06321cdc6b58d671ea6141c5858b4328a63002198c33102120cbca4994a106fe284aa50c6230da2107484593cf14260a64866945aa92b2e0c4ac895b28b50cc6084841d0c0a0cbca4993630c461bbc3238f9b22f2159c9e789e726ca22444e682870692212c9ee81fd1f660cc2a49c737109d524642593fca8b70d9c8185391865e298a927d15302111816084860522e2284a19fc165067d454e20e936287b73e6c2b383da8f771b3c2b287268c0b0424302841d0f7652549de91250806402485dc6ef0c8e3fa27f6cb43284e2af23ddc7bb109d2d5e2b38fec8f770cbca1b87368dcb14ac346872a8c0b042420e832f0d4a50dc9b1873718822ffc25285e3109e2d5a084c32f043a042492790bb0dca4e443dd860522a60d9c53346e5a4d60c6410e8d67182649ac18c8d670a7a1b928aacaf522aa2cd2372c6e524d62d2458894538d820a143568357289b43144304c138dca49ac58f8b5706ae51644308c12a74b188ca265391982a188ca2947bb865e1eea927c10922ba284a084c32f1daa042485dc32f206f0874427410982121eea609d2dd0a7a18346094ed5a86e347e9c88a6693030d349d29244865f5244a498639065e42ec82a84ff083a3b5430f86ef0d4a2604847870327321a04343836717222a7c7dd8af5170606940b984a50a0e111c2248495077a009c0da8d1f206d26064c08985172e0594108906f1fcd42ee76a832f0c3e1a9485d9493249e514c37484a728b6299c3819399068e0d9c5c88a9f17062cd457a858d034a1afc8ac5493865e3b5430f949114ce1bf49cc8681106e0dcca49549f96162fec9d58abca927279c52f93ab1399524676a861f28b7480c53354198b7642e285dc61f2176299c1b9920313ce1c0c9cc836714be27349d58a12a06f187c81b884f172e2bd459a86c10e064e641a38b9128322a7aa29cc15170e51361b387029dab0cbc31c86e52722415476a924f09fe1a944478891148a284c4fe9031094a141c1af8dc304e6279a76ac639065e4e4482a86a5109e3b5282ac56520a9493e31c91851425491686a8c0ea2db19f441f432f8e5a299c1978639249e4e4420e936328b645b44258743083a187c922944d21aa2e428b6c41d238e514c0b2916ca8b74e44197945aa8d71a9455e8a8f28a6129435f946aa8cf202c9b2545f86ea1aaaa2dc34d083a4d8c9b2884b0e86435452f5453957a516c547544d868e0d5c8338a8ea8472b1c5c3836320cd4e96352945f1691493e19786a5224621844059391083a4d8c9b252418da20a64927837f219a49029b2c9e728b629128e3cb8328b62bd2197c32f238d3b56522936513f90cbe19793a49c8b202c3ff85071da90cbe20e93630d4a45c41978e451ffe2a7c55e8a9926cb12942f14fff86d2419a722c41d0c3e18e437786d105223e6c1c190cd0ace4f3c9ee816302be40ac72289cc865f45c4352912310b63f0c430880b06b210749b184ff0a42187c31c86ef111e22445098a4527ba07f4a33850727fa05540b1815f13fa0c14197902b0da20a441c1885f1ffe0e3c1c6860926ca502e11e8e98a7bb10747dd906f27b712c4259944d0c114f3e038803b006a01ac95f91a0a74b471c9c8c53d14a13b569fe83051daa136a8e3c72d14cd46661e183c71f3e30f28aec293226b0d7c87e508589221064222506784ee50ba801c491238d06b61b48293040a3fcc41c81ad21093d8e2c68c369e4b16147924b1586160dd48b588550e8e0e72589c0ed025a4662572c36120052b268ae913522d528965548a9927662b3a10eca25043a1eee531853514ad19560c4817e8b4314d44e54273a92645aa10ec7370c46480c3528ae520ce14342d0821d0a6a2c4c1868349050e09cc371942310961f6c41a87b7055e0ac40d187bb06de2b2430882690caa16141d147bb84e61a947b1949d0b622b247cf93d5183109ce2dd85c12921087639b8ae520ce168428685c90a6a1eec2e486d10c46480c352838304e60d1c1b78a8d04d207f49ea821d162a21449e781cd1f4a0be49c88b0884e7188c90187050d1209cc54693d5162a4f3ca1e427384025274823900504e60bec9ee8302a3970d2c54645a18b4214d452950dd86ce4da22d0c50d0d4a172430590dd061a19ec37188510a6a42d42d081a323960d9c1b78a9ca3974da4a4e8a9ca1bb188c901853513c9432e0a88190a0cf297c39b8ae520ce17243dd86232406279a833c6232406279c52f830d0da2188c35285c9219621447d294530cf63e6c1c190dd0e0a4da43448b8320ce2e4a33dc30d0cf5432e30590b522fa16840d190cb21bb0d9c1b78a9ea1974da4a4e8a9e95cb1cdc311920315ca0424286853521962d2c57385c90f770d24143830d0f75432e31192030d4a509c8b5884b0f6e) (ReplayFast.packedGroup 6 0x2c8490f8c40901f06840d6831924d604243988d670d4a203c609496984ca1aec0d081ad063249ac08487311ace35ac4b48b2121b651648a049698d7606840d6831924d604243988d671ad61a94891945310c218d4a2c8b0490574a945a44679834206b418c926b02121cc44b586a50cf220ac4b4496b8996141c27f8f5292d319e4290810903422e645ad945f188d19e69c881ad1b8e099608494b1188d06b633c835f0cf206b41498165226506b6a1b898113120de433c81a106be4eec13289cd209252040d6826312fa3bb44ba426584ca0d64533433b83b23f32132c1a10cf20d7c9dd81090e6226241858f3d04ca0cec82481ad00ca501a19dce8d13120c2c33c835f130204243988f3d06f23d7c14981a1067650b478b8269249d0cee6c486f322660cec9b9857129423dc2132c1a10cf20d7c9dd8989061626041bc86a512da25a44b58c15248a06b48e08861158e0e6c1ce880b04ca099c7e6916a931306844fe49818cf204244c689892306042460b8109286e14f462341ad8c4e3c7c824824b035925fe253830b0d761b9c35293d92716212c0dc9419273519fe373867e8cf346840d08109286e1cc433c84cb0a0e13fc4c08b3506f225fa4c0c37712ff0e147bc4679a86e46840d081090d4a19e4415c97f166a2e0c1bc882a92ff1aec1bb882b16863004144834d0bc317849d4482b883a1aec2558fb91f7614ac0aa882b0a92192c96690508cf32604a1b91a12722129ca1b86a506ee4f2c29e897f13063e1433c93db29313e16a1b8377068e0cbca1b8c370c4e3ffc1008f8518814f6e144830b06ee1aec37386a50cf24f149c587d707360e740ea94baa7970684952c53d16b126068d08b8706ee50dc0d089811829468608491a1173138462528e10a34304240d08b5b06ea50dc623853d0d55406e308901aa2db0f0c7cf4fe9850e1bac18686bf094a1a949fe884b107e163461c42c78d76471c1638f31a54a2122708d4911c031bac7d9916c9b8f43145908c438a7a2c424adc73109fe1a946018b231732129428386bf061a1bac1438dc328890b8e83793db0a61068617190dd03410b8ea5982e30d5b284c86289e68663188ca6342e3a86e068662184ff02121cc40d082e314d2504c522936514ce279c379820b0a0e212c6e283310e864dcc3568a6289b705948c842e382120684a3d94128343042462181a10532136c53481090e621a944ac895b0a9215641718a5092b7141c35d873109fe1a943888f9510da21ac2b7880b0e8605949fe9107061a2a3c8918b2092b31aec5858c01061a0d5c8e0839b04c641244ac8abd10ce514c31a8bd689b751ec0d0c1090e62310c27f81a114d20c3c2838dc51b8e0cc4727837129563dba198c573091e3e52187cb0b218a2e0a0d0cc432966347c20e86f10d76042439886a506620c3c928852b02aa1a5c0d0848f1c9e299c53184db139925665ff8c01157a136e316945283431aec27f86a51f2a414428381a112b2256c9e0448f9c022912187cc4329660cc468f841d0de21aec08486a50a9215cc324830f02aa414489293bd1fd2123c804430f82121aec388886b0e8621b440587ff10de209c22686f105221cc462184ff05aa1a947dd906f09461a34727905123424edc28384db27fa3e940888305061e16ec17f824304a63cc470880c704bd4ede60091231579468640586bb05221a9472293cb17fe2af45fe862d28a10cc668f841d0de20424398861f0c7a3ffc8d092510a564efc9db816302be1a5c1048331279e224401451a18c7a187c20e86f10d76042439886a50a9215cc82887110922055443691a10cd2202c9ee85bb1f4a256aa5ac5c91f321b6e26186da9887530c255841d02121a947dd8fb90a5605540b2854918861aeca09871110d63ecca64864b0e6a4b348289437297a52d4a6052cd883a189c9de80b1224a100c24f8275040208d48238369259953263528109298612ac20e8c430d763eec0b2852b105650dca648b95218a2c7aa64d4c30956107429585490d4a042462186bb1f760594a09871110d63ecca6494cb86de419aa64d43702120594a098155142652d686294b4905715240b294130e2221ac3a18fb302aa107482893bd224a100c80494b9188220ac5ca54b98de218f47f45413a952284a828c71110d63ecc3a19051224644e45cb505195aa2a7c1a687cc98873eec0b28b992952414462187352826311c31194370e0652e459154139f7605945cc81550c1a0d3496e886310b642d47e1884318722b5ca098f98a98f1c0c1b78c3927562b5a828cfbb02aa05945cc94c716460c341a48287065a1f3c3dc82b1020e3f0c3eb907f10ca0e740c494c9188e532c56b836f20a1532e59193ab1871532686a8c38a98f50dc6238c39069a435442d8fc310863ffc56b54c58e6a4e92a61ced521ba347aa60c6230e062e441b7867b153d52fe35d86a5275e2e42a5ec6230e062c6c1b78eed04d22a3aa5ccc3906de19ec56b4ed59daa52cca5c8a12a97703447e650c586ee1aec373830d050e0d2433c90c5296f1f3ca5b54b986ee1aec37386a514a2129c4f38287069219fe33c867f215a41fca5bc86d245d480681e920110d552d689c8a8e8cf317b433c54b3821229a2a58c53d182d52be1a68349164152b65888b230ab62c12a55d4ab16420d5456a54ab86ae0d6454754a986ee)))) (q (q (q (ReplayFast.packedGroup 6 0x6b62b28f9a83430e840d081ad0cf2205e40b86890a1d19e60d681a1074205947e094110e3e09be38086870d1212da0d6c1a1074206b48b894aa835b09bc0d083a1035a1cc48b8831924d63cf20d6c1ad09fe09bc352882b063249ac6a98d571e72141c5a193b70cf22c2a415d15d034106b60d083a102ca09bc08484ab0aca14cc3039103063249ac1d581ad1e69205e25b86870a1d12de0b283430c0e14c2137d369034320ac54f826f0e0e06844c484b7166a0c2c1bc8817054a0c644c6c3851e6526261aa87d915e912de4158a9f034209bc35d87070a1e2e4435a84b715e920ae13790c5102f279c13781a10e0e1f622e7cf1307323ce2288c039006e0b421d2c63508221f420d0c10903420cbe4c08b74834309bc0d087070e620ddc7af8385139a09bc0d086a502120ddc3838731144e186c19784ff1ede141c60093b7207e218c5fe90b5241216ec30a8bfa865f1a9408486bb06ee1c1c3988a270c36132c19783b71eca4c6490983c1077e3d9c7b9807707ca100c2028021074a01142e785bf01663dac7b783cd1bc614443f587b2865f30dca29903f0c6a30cc8228be684df25a4137881710560cbc4c48a12905704244158b75153e0d5457a86b50e021cb4a45482b82120d2c1a48a8f0d6a1c14512861d15a50cbe084882b16ea2cd4185948b0e5a0cbc99f8f3c90570424323898d10562894569482b8c8e2634352810910560e8456884ff169212942838f6f1eb635fc38f8fcb277e2d4c1df83b71ec12d267f68bfe95a33ee49b18acf09320eac35a831924d63cd42178f36959f1c142fb9362931b1a94084882b07421cb41979055054a13fca49949e90572aa459c9427289247d45df85bb04c61874396866a84df25a44c6882b06e60e8408486d1106e09bc5678b75172a422c5c8881316f92b3e1a589cc84df0dcc1d081091f360b1c4c5856709fe12645318a3904de29124c6c969131a205e5cc8ad7102e1f64591481782122f0c40b8c38865f18e4396832e95330c3485b498d87420424323884f1f360e0c4be872d0ace13fc24c82c7131a2b3c1a58b83172a2a645be4acf89fe2af455a8ad31533141c2408f74931b13fc7ad8f590a0e2ffc2408bd69317191c4be498986ea27f24c3c56725bd260e2a38c469303151c5cb497f9f8644824bec6cf247d25b631c873692d30b1c4acc54714cd246e1d08f9b0aca4d92415d4a91731203e0a093c88fbb0d843ecc6b50a1d19e6a2c88608a1f1c047d18704896f3f442dd85bf24122e4a1d0d48f058d0cde1038608865f187419786ff1eca1ad41db8b1a866b0d34533432fa4260f042018668858f0424513426583ea45320d6ca27076e297a0d0c32f2385042613282c7294e0994163841d0c461bb40d081ad24d60cd41a381090d760cdc1bc83a1123a246c57a8285288e21b43a2901d0a9218a4a1543a182120cdc1bc86bb066a0d1c352833b85124f1433f8849066312dc8b54109866a0d1c13281ad034204245918b5b17320dd4198810903422d6c1ba86c1035a2c8c14282c724d61cd4a2387cf28ee431c0aa8ad720de52e219ac265058e107431181a1035a49ac18c81090d4a1c14343852b0a920cd437386bb066e0de48b0871110da0e146ac84b7215a0a248aa433584ca0b1c3ee8155034206b4935831902121a945ad83a11732355c19a84b715910b1e13281091daa5314163867906aa04240d081ad04ca3b5419d828507420d1c31187050d021f64833837924022b3c2878ad08fb30c8ca114679835a279a19dc33b2919143e2c6897e87432c8c1a4835517322b5c19dd3a5209209dc39a42c784ca0b1c1b3833b07420de435d86e7058e099431186ed034206b4935831902121a946aa8f3d1aa61cd4287828528b21f6c436839b073a407406886350cf2129c8ac8273271600c40e980431f9919e65ee8419209d143e3768d5504164dcca5685711e750e8619d82c704ca0d9c35d81a1035a0994084926b06323cf439a86230e0a1a045a983a120ce2a621d0cae924d60c6410981a51fa23b742dd85bf24aa42e45aa433b858e042460b84a70dd209941b38335821206845ad81ad16460a1493583190d4a354c90882730f6a131415842c7834206b4935831902121a9419a86bb066e0de419d90c5050a2e1c163920117261b4c1d08d67297e25fc5ca43a1850a0de435d873512fe511c2f4886d20390cee57a8b110512129c33f4337835a068457490c516690cd613281a1035a49ac08486a51316261c5918b9916b6305c14386c106ea129c70087c10fb2212c19882e10e6a433c1ce916b2736511c32580d103c604bc28787cf218e08b2132c1ad0cf2099419a834729560814313928f066e26148184337868e0d5c4719030866b0cd41328679034206b418c926b02121cc44b586a51e7a26241bc8f43066e3eec2558958866b099433c81a1035a0c6493581090e6225ac7618c0284cb06b40d08265066a203c1bc81a1035a0cd4407926b02121cc418c94ab0162377c01686792092098c13286bb1ace35ac352882b1306305459084a7050a09cc908938b0fae21241d093d701960cea415c1ad066a0d5c621480f95d20d5c5ac43358342099419a837913f90cd60d081ad24d60c6408487311e7a19e41b1882b159619e40d081ad24d60c6408487311e7a3d0c19a82651ada35a44b49373101e) (ReplayFast.packedGroup 6 0x1c4233cc5c90b1a1aec37386a510de21b485a880b28d242b226ccfc3102110a67d38fc3245d109e0b184290a650eae0e393e68743188411b43418b7e45f2198c55914890cbe2e48c3283871afc28384a50ffe202c26c911f1f4906861a991ac82131a147fc82ca812f025c0d083a1021225a41b288168337059488341098342025c10283a102ca0d8c1c08340812f070c0d083a10de2066c04b8b83065e2e5c312913b02122e648e388491f4e40a45be82012885042604b810916ea066c0e191c710a242d41988b9528822e42198c097065e0eac5cb432f8212025c108c54716e9025e0cd84ff0386025c19782112926300a197c09703360cbc19890c51fd2300a198c1a1227618940e183a116462c2c35d84a50a0e1bc41009443160a1574814886d0ffe13641e183c71f3e2c72197c097065e066c0e1895b218a1aaa04bc19b09fe070c4b6819b0662025a1d5d39903410cc60d0913b0c4a0e8437886a50402191c427944322f21cb421383db148a298453193611471025e0e181a107421b4437882010c8e213c7cd83830e6e159c8488621102a09dc02391d904b208d40e281c721be4e9c04b84270a52439c874802901b24df48fc817e8337070c0cd810916ea0e840d086f10402151c5cb86252276510c5be833112b22e544098b908663066c0d0810916ea151c1b78b968337066c33c87270dd6070c0d083a10de21a9410083ab0c4a44eca21882b06922c8c5748b050d760a2431a901d163621b42c6880b066242b2415c1a1075619e40cd8727038649ac18c836f13190eae0cd86790e4e070c93583190e620e147a142c7818e4ada0cdc3a10aca1b3c0e1867924d60c640d086f10212191c100819b0c4a44ec6f8917928860b1c1b783ab06922ba458f93b316350eae24c8f37075610bc79a419b834208041d08565217e191c36781c30cf249ac18c84ab0de252bc39b8621102a09dc857882b0a5618040ac93c102e61adc11a819b0d3920ae13b86210402191c3788d55046e08cca2188428cf319e441581a106de260a14ec29b0539260e1d081a10c4a070c4ac89818e6a1c0a4acd13b0c4a1bc410094430c7a09dc1198237108740148ec825a905719e419781c30d5643144c146ab8a8e2c82197c1c302122f0c8628afc8387070c90281a0838706841d093b5038604245128981066a070e42181c30e6206841b486ab166a2e641bc832e8d57070c42186ab0e4f0ddc95546ab908606841b481c30e620cbe1c28f5e8387210c0e1832f03420da435584ff02121a944158547180212942838d7f29311aae0848b3906ea1aaa0e1c84307421ab41d081a10d9e159439387370e3a15941b4820104ee205485781c28d570e84290810916722f043558b749087068490281a107424ed442147cd86ee1f32421c10910862564512484383420da44c487310212210c27f8f6f0a0e30042a38ba8908706841b489890d4a04240d08a8f0dae0e84255873128263d7c52f83b71eca4c6490983c1080a13f41748842951f1cc45e18bbd17822dd435d90d50c260ddc40e88630c5a42d45df8201278d26260d09205109e0e840d0836913121cda512cb75069a2f024c4c6211f360e0c10082772122159c8ec8236925f4d8c2fe905490873dbc7b986d91e791f5690983c1080619b23ddcd631abe1d4a2afc7d50abd1eae367869c8d5b1eec7f790548c371c3c3d5430f8c3a1cb437e42118dce49ac18c86a509fe0c3c2528507292628920d0c211034225a41b683670d590ebe83e88428423084453443a58a8e289a14fc61b074908461d083af02ca41341d083af02ca06841af8211053d246e9f68f40853f246c27f926b06320e84497856707020a7a497c03b006e44ba48dc3a10a4b1b3c2b2917284230ebc1d0816505320dfc36890cd068a05944978210875f06841d081090d4a14941d7831924d6246c27f8989170612942838d63144b357ca5149898a4a0ebc1d081a1021249ac48d84ff12db524c522491b86e20c6437884ab0d9e15940ac93631f7237c49df815f02e2181c2fe860120aa1be434e82a3033e246c873825b0bae0a04090807d0a3e13ea48dc07700e60eec33ec51f225d0ebe0d0836d075e042433e43af83420db429283af065e06841b684ff148a1a94252850707421484084891b06e620ac3558f631f95246e3528d9313f90ebe1b68347074215941d7832f123605540ac432f82120cba48dc1090d4a2b24415cb390a8e2d621d7c3a10aca12ac29590bf0e6e1b3c32385031c0e13ec02684230c0e05640af812100f601b403983af2782439ca0b81c90cc6096a292c1a10cf220ac1b88525153e2af428386eb02122aa427f83a1109e3e6c396856728d62b4c24c8ab5090236d2292cf9b0742068441583710da21bc4323884f07061bec48d869b0a4e149486682e385c624be035806d032251c248dc67910560e842b381a106e2213c3969467106a1be41c186d1068e0424352892f0506289c30d891b10961edc4f3830d055e46340d28269165a2f9a497c6f1219a1a742cb859920de24bc4cb482b834204241b6882b0cfb2aa42a38ad486373ecc33e831a905720ac7cd47278e4e25b4395482b83420db433c83a10ace152414886d107064f34415854718022fa461e8c37094a141c8cc863326bd20ae08486a517822ea489184a50d7e391443046798742)) (q (ReplayFast.packedGroup 6 0x1a848b5884b0bcf3ecc3a190790bce1bda4e4c1d313910d0630b834082131a6408444b786ce12da20ac6e908292a46379904e86730fcc19c43db835a0f6a545c6f1288529263788fe6944b1b1457e498d8de226324b5c61f21091abe37691788c2b1abc30a49678c2e45f242bc72d275912761b3816506861a2424e885692cb010c52448538d4644421e7c1d9079d204e03a85de8f7f185c8be81a521911d2630f866a8e83185c2df917d1f2e442238ec6811be11c06204849a8d5b18949cb464f83e60b222f5c47d088d17961b68aa889bb011402084dc8b871ad41b68ace8b6b1d2419544bd8b7e256c7cb9038893b17dc38244278c160cde2e48b3524460cda0ffc62b0b8207fa19bc62f0906193a199c0850f0d0b86404874085bf29e42e08a7e83ff48f481c4073812e07fc1a6850d0bd61a9403984ff05be370c2da949885bf01cc19b86eb05121b04352849d0bd6025c29a8b53109607fc1a6842709fe0c2c1ba88490f7e0b7c0dc82e10a1a12f431c86ef0b860ccc38f85b51b25170e2f5809703fe0d34a0d43338c420cca19bc4ff012e07fc1a683490a1a17ac18586a505aa0c645878d5f094a5262199cfb30dd6170c35684a5107e16342f6858b1b7a0ccc2a884d702aa36ac0268bed1332108c19b85e48d5b259c4b293c08bc304b428c442797ee1294356883e80e70c2c1ba82890d82025c5a988490f7e0b7c0dc82e10222212c7d981ff068e12f424e87010d9e1594255912b0a0213ec1ff851f00da01cc0a8814d21d6159436784ab0a02013421386390bc2080413b80bf04b51c0604b81ff069a14d42f58a5a8d5b163460e45eb8bd607fc04b45eb893a12f430e872d068e1c0a25ec33b012e07fc1a684bd15091786310863b084612ac2b18fb7084e05540af8333205607ec7fb451981da465a25ec49d0c3a025c0ff83490676480c4f8449d8d4a1b0414486eb05aa178424e84bd012e1cdc2868b530a6a07fc428884910a60d3441385190bd61ab42b284ff1b8616d43a946ad8dd60c8c0c6912718aa1ab42c7919d181117ae1a6873717c630a43178483031a15242c483970ca6182c60e45b5894a293225ec49d0676025c0ff834d150912762f0809703fe0d1c1a4834b093a409c38187010c4a1ad45458a931512204c548449d812e07fc1a3833b06162d4c4b58349069617ac425850d0d4a1b0414486eb05aa127426584a509fe20fc6c9858d1abe1c7c18c854113124814555449d812e07fc1a3833b06160dd42f08b5310a225ac1a4834b0bd60a2436088490f7e0b7c0dc82e1022242d428686a505aa16d438f856509fe3d046c98541097a0c6424e8f99286e2eaa2dac50d131212642da84ff0e3a481418c8b0d1602120c7a4471d95622b0455f8813154d16d69df84ab0d9e262c27d85010e3a0ffc1ee851f286616d24b5c34706920d2c10e85ea92ab18bc24194308bd71cd428787030c4a1ad454b45e18d4a1b0414486eb0bc2025c39b850d16a614d40ff884b069a17ac85884ff1b8620fc2528bf71812159c0c645eb812e07fc1a6833b150a17861ba830b06761b0414482d5012e2d4c4258fb3218e14d40ff83470bc107fe29a82890d820dd41858b5310921efc170884b1f66143435285eb162a2b24195812f03fe1e1a2f0c9550e061c042f086250d021ad47dc8b57063225ac56249559f661a943758735043a108c2b3852b0a5e128c0aa9429107d17ae3528e108bc31c0c38086250d6a0c6479e8349239512765d6943716190cee2f0849d16aa41741bd86c1203a18a481e833b0e0e0a2404b85350aa617ac18590c516a621243df82df037229544aa850e92af1b4c58249558d021ad42dc83d9161117ae5aa80970a6a178424e837b0d82407431a895d17c2431430e9203160517863528b5520ba15241bd86c1203a17a42f58289012e2d4c286884b29323ecc2518b1b066512762f08b5520ba43842f090c506161a945aa905d0a920dec360901d0c6a17ac81e895d06760a2424e85f708462fbc5f88b0712aa2aec863834b28921f3c33f85bb0f86129416f8a2517b125564aa895704ee44b224ed43b09392dd61a482ae8bc30d342f04b5596aa025a5adcf4d0b0a3aaa5acc6210c7a37e25aac86d10162d4e28686a522d52d2631d9168968700c49dc92c2967317f42244aa98d6a1c02421c6a305120c240d29121069e2aa43e74841826648a224ec37b05121bac199849d10861f3c2f48840966b1a8c91b4b2d901652da591c483090a2e92569c6ed15a52c867df92b6963f0c2c1704b1d870a09622f0c6c10d4217824e4c195139206aa58dc1550a592c2e286809686770d1c19d4b0587b2140219dc6a506f61b0419d4afd8c6a157438a45e185120dec2f042278402096a10fc21f044e18222dbc6370b6d2bd6056841f088d2ba60a0812495ab12ac8954ad38c9245e24c6c59513192b4635294b4957b159c211940f16ad2ad6087807903652aa63dc82ae953f187c54f41c38c6e070a54fc03b006a42149e74a8f83ea3ff2530c51f09f928963699484931b12ac8b34989883a4e1c343852a90870dec144852b0a6215240aa88430e2119e633c895c906f1a0441b498383fa40524b6c147272525a621190329033172440c8f9892b71a9481a48439f6a0cca415c6bb20b5205e2ca85d51b991ebe3d790e28e4f05ac22346ab8a92) (ReplayFast.packedGroup 6 0x29f42df8df122760db4835453f989e165462b8ddf0baa29f42df8c4f0c021a5c30185f51bf230ec5958d23034a2b7c89d823518ba02c40b98531179e14fc6154df986da37c639788169bbf370c627859518ae371e53e85bf0baa361a6e1c34b069a2b7c89d8c5c9b7b03ec9564db594fa36ae2df8dcc9b2716542ea4d6da5f23566204849e9aaf102c5834b29965e2c9c2df8b2898ab18f48724c478812425a622c09714c9310e30c92dc988322ec4ca898f0d4a4f5261bc5850b063e3a619cb0b0dbd30a614e8fbc98031b3c2558c0097af108c5eb4c138c8a106423d4b1580d22c52605c63b009a011c20c90649813150c48e4b1580ca1472560c6351581257631f86cd28c1206e350860d0c5a1aec40d895d070e0e24912495d90361a84306862d0d76257488c8b1510dd206e30686a110364b72601c03926053006024804d0a012ffe87b80b897fb04cc3c34bfb85b606fa5f8c0f322c52fa6026934497cf05148c44be58e6a1ab25eec37722412f663128365040a467c3824bd78c8a11ea5e1c41923fd2f061fe83de8cef19dc37b45338de251f4299467f894a1b1433f46c38d861c525dec68d0a4e1c8a0e5c1cb27292eee056844896370dbc5874b078b2a176a3e5c1fd06a60ddc3e58b070cee4742583d01d0cea1f2a55dc60d0ded0c760fc831c914307cc0d8480d88362c3235ac21718d9185604680288b531bc49fa458988da095a27bcb0b188a14146054497838600e401b82ce892b155c5f24427838601bc01c803700da4f4a15fcbbb141d0ace0398a068387070c55d8b1a8387070c1598b1b057e1a1c04b86b516022ef2159cb1b012e1ad45e141c396360acc2268b1b0c2a141c26582bf160e1ad434f86870d0a16a42138639012e13fc52d8a790a8213dc52488a1143a01cc50381c31f7610742c28589092a125c40692bf0b623e7a406c43d016205cc0b7941d0e4f38d42648f608b1317748a18173283a3da20e1c6b5057e2c6c31c86850d3e2c1c30a85070b521a042a88a79038620342a084f714921a1c2c4847d1f761774393914302e6507475848a18d6a228c45091828e4f18542a88b1b0a0e1a1c2a0858909ee11f430f841d0e4e3eea213cb1b012e2c1c58d86150a0e1afc35a842714fd2eee03989f88c2b18545e086b51776281c58d86b500e628725e0cb1b012e14d415f86b5178206b45e1c54314b52f0635a854314992efe31c905e977b150c51f4a93869a2a4a2d4c6bf078e18cc2d44bbba2ba0afa5d2c6bf202d2cf620083dc961f18848bd495ba872176a15fc2bf0c2b0acc58d42bf857e1ad454244f79636025c2a18ba4867f0e0419f42bf97760afc2a486b5167a13dc5878a1c89ef2cf458d8bbb057e152435d8b070d6a1a1c19d8377140e13dc5de8a3f0c6a4074895886f146242d430a44f7967a2c6c5dd82bf160e1ad43438a7909ee256a5dec2bf0a921a1c8598bba8c2b518c30a4b3d97760afc2a48687167a151c295841d0846288259ec2bf1636155404b4b358d762cd2515c5471679256e2a48a2b0b7e40f4437886d216a202c4ad8fa52256288a515c54914f2151c8958a2a89ef0afc2a48b1b160e16fc35d869f0d0e1a0427b4bbb96361ad45dd82b314b52eee58d82bf0a9e025a59ad3a3166916a62df85a8960b184c35d862d0b92206c86a8b0507124ec240dc62d0d76218c430885b104e202c7d386510dba0e344ae44f7903640f41e1886d09ee202c88e4b15904e2c525bdc34d16f52eb609482fe972f1aec5cb4ba98c261aec2df8ba920e52eae1e98470975321bc43690b51016521a5d2c6b514610afe58d82bf012d2e5e1a690d510b63e9c5cb42bf96361a7c15f850d22c10afe2a18ba50d6a281c50e8ba910da41cc15f4ba996361ad45d28a1d0d762c1c40590390b7e0afe15f8a78974b2c6c35d8b070d6a0cec5d2886d10d6202c3a18ba9140e40e42dd85bf241229e25d4c34d21a92e9658d8b998d762e5e1bb8710972b0de43a24b1b94ca150c58d496d8ace108c0b2853292af255c4b69180972701dc03d8190972341fc438904297071a1c34093e509ed2df62de8a7696ab150c5324b1b8d6a2a02583cb0714dd2c6631e8a48960f2c1c04b42bf86fa4da415f86890d0250f21d7c3af03412c561c98650961f1a24343835f02ca0d0c3038532961b187c5484b0980e627fa583c5430d6a29c2582c60b0b921944a0488350986202c59a4ad18d762b42580c4230ace14aa57ec0e505012b3e205930895930c3435386dc958b14247d54ac18d761c3255fc4031cfd2aae1048a8a937f1b1c91846718cda19c430e87309293074c84e48398ef61e949134673a21216fc7c442b18ce60ac40398367143d19ce54282b38a86025a158c2b10e621a9416a8319061601cc6b58f3d1ace19cc142835706aa2e844de89bf15c60814a2b8c31094e09cc90887b50a762f4c41c81a3098a0aca339c2b1166223d4479807315f240c429e8b1885630ac42a0809685630b5418c8abf0562025a25fc3550ce50ac603982b116f2251c4a4945b0a6a2eea158cb53061601cc31187030e6a14d41588355158a2b02158c84b0f6e212414286a51aae0ac425f8aaa958b529c50f4ac1a9962b3255fc07315f223cc47a945b16322aee29a80969563106424884409557354c9084aa9841644da2f3c34d0bcd2a9ea3690c69527))) (q (q (ReplayFast.packedGroup 6 0x355a189c23922760e8c20a8e350bea165434283131c2211143338705240605cc0bd8b290b463d7c6df86010bea1654622925909ea48d43348441150629cc53d8a330b4a12f22d1c0350d2e1a642cc859720d249cc0a2806502a604140148c45201202b492c85a31a0210bc67e44458bea1a1437e431384720e8c71a85f50d0a0c4c33386fc8627165c1898445077d168e2ca85a2888b18042fa8446862718042fa8595088a0c4c2d1c99f17910c4e11c913b07461054189899d134230e46f88537183d10562cc8b2a874716ec71a85fb0bea16543368a73128e0e8c56c859518b208e489d85c50c2e317c4d58e350c0217d43428705240637c41b38b29185e2e7c35881a503fa14dc4cf849108922fcc1da84151022168a56cca730b7e165453d494794ca16fc61f43a38bea08e43428a730e0a165489d85c50b3205e41b68b29036a06946868cef0732160c687910b1a390c4e13c859b085e346a13ccc7d0866367a10accf3042a33e211cc731047209e46e6423984720e8c71a85950b3207e46fd85db1aae103418991a525261a643428fd915b10c4e0fc8d570bf617d418948a1806a180c34c8df306863174055810d205519be2fd86010d3217d457c88f51fe62a5a189c7310cdd08e62cc83a3128e2284189823903620aec5878e3484730e8c4a388a1062609e430085f50b2a08e45ce91bb179e176c6ab8407088a33145718ba117a60d2c63c8d75086235f2662c6010bea11142ca8c5d1a2631e46ba8d7d08622abc10b8d412526362262ec34d06b22a925e7cc871a46361c10c8ae3069a2a925cec3a304f22e743988595273e37325cecb9d18ba40225cec73115ad2b667f28c448473251c45086030bea0da411c4ad7a0c23312450c3a304f2180c2fa8c3b1bf649cc4508239046a07d483491bb02a6330c6e084c71bbd22861b888a1150e361a4a3c68b0d320df48668946959b31b4679821719dd233646688cb26dd0e8e56c83a30e62353a35acb9d0c0617d401b817b1be208d435a8acd15c51ad66a786010bea2b5c35a8d4d18e619842238d4708661b2c5e946b587321ad467743a395b209e471a83a3179e341c3318d08979f2f3c1ca8d650cc635a254fc40d160d0e8e71a827707464aa434c8685153e0dc424b82cf02e204340bd8f40953f4aa44a3ce350c0246449b78a9f137a151c4a34d0b8d321a141b88c5382ee0b3a5e7cd870cc63622450cae311422cc256ccad91ebe2b760a1902295b338d43988ad90d1617ec301869905fe050c0c880d904b501d603a807903212b662fd85f50b2a19bc335840b03da176a56bcd3d1a1e085c63a48a19742391473f43a39c6a0e8c94591f10b8d0e8e71a85991daa1a6434283a3059a09e430185f50b322b5c5e788a095af35946a683931b0d0e8e71a85fb0bea1664111836911420e8a566cad70a722b32334c5851b5109fe2cc803903de09fc0d843158b2a165c27483de84f7342c2cd8d3084f316ec71a85c7062a2b6462885bb04f21cc492e427995b238d42dd83151ebe051c13c866904f64262334c5fb0bea1024398866884f309e471a4ad99c6a266c13c859515b2316471a85bb062a26ac4cd8c5325523d7c56e85fb0bea1cc43348d9324b603a40a0934695bb16544d585fb0c021a642fa8599044607bc0d88add069a3fcc50b4add8e62362256cc5bf1505266e4cd8e34935726ac2df89b8933f520c5e8499b8b76171e2fa85fb0745171657085bf15b90c562dd85f51c6a17ec18a83a38e6219aa18acc530e620e8c2ca8c5f1c6a16ec2fa85fb0cd203a40fa86030b8a36241ab834d062a2ca4174916f142e16fc5cf45c5844634942cd8da709ef100c80443159c6a16ec2fa85fb0cd21a2c34b86990b2a1a141a3835716520c54288807f08120ff46e284fd09ed0e8e71a85bb0bea17ec398866903ea098c62982d50b2a266c4cf8c4d18a217142e386a11ec636cc2d38d3b05d6091466f8b5919462b6489188650e8e0d641828d8923763314076812d02261df43a880c507453d8e4d0899d01d207d434586990d22165434283fd2132425493090f09ec326844ce85fb0c021a642fa834d1fe62e6a62fc9ad0b7e26ea62dd36f0685314e2ca8c5318b616fc62f4f5f8d161a6417e824323a93d0617d809c9dbb49946774ed583de09dc0d84e8da7ee314a73fc34f1a25391662981a515c52eee30085f5177537c62cc85971be138d639a8e069c2317d434281790e09381e2ca85d50a7f370c29f4e018b2a01dc03a85d89bf318ac8124b3d8b2a165c59e4df1932e41ba6efd0091b49371e4b98d069b8716546e68db50b9216f462c4db58b2a4fbc6284d938d321a1416785951b9a34946b48cc505562ca217dc68b0d32092412282fa979f08dc0ba8b9da55e33e467a839319e5088e2cc8223165707bc0d84adf9a0e4a84679453f95be2cac29f8b9d189e165462b85f50d0a29f42df91451be12b7e29f8b9d179e1ccc1528c4f0b3244ec56f81b506aa06941b38d12979f364c5e7453f8b2a14fc2ea8bce8a7f36d429f8733054a313c2cc913b15be06d40d28d0f061a29f22dac1fd050e0e641c785b521c536d65958ddf1b262f3c1b68732979f313c2ca8db518ad14fe6e18c4f0b2a315c6e38bcf0a7d0abe14386b103fa069487190d3055d317630085f50b2e100c615c447077d2f3e627859518ae) (ReplayFast.packedGroup 6 0x36241c781a51a122bbc68582cf164e0d1229fc1a3227614fc47a84448a7f14fc0d1913b082a08e454d809d16c212f46b28d23070e069458e8d868a7f08e42ca8b6913362d820d1c2390b2a2da45b0809d097a068c4cd8d65071a35320d1c09d06e608e42fd86031196096204ec5f50d0a19bc37e84bd0472027433786a90b3e36246a78b610d321a145b8853f0b7635a486a8863216a4f0c0d18c5327d51aa63378239013a243c48985f50d0a0d1c37f88f316e1167e3378d890cde027411c85f50d0a167c37e8b708b3f19bc11c809d0b2a2da45b0859f1b562dba2cfc66f1c0e19942dd8239013a2d84354861304462b8c131890d122212f46b48d251a7643546dd81dd032a218c43290b50e8e167c1cf83ef0276034c880466f8472165404e8b6916c219bc2dd8aff068e2cac5b8861321aa218c41386b504c6198c4d98b6a8d6b180c2fa8239013a2d845958b710cde16ec57f834721aa218c85a93c303461ad411a86010d2e02c40b985310d951ad611c809d16c22cac5b8866f0b762bfc1a390d510c642d49e181a30d5216545b48913097a1a643428a9b11ea37e44b38b6b15de0b3c0bb86b4965719bc89d809d04722a6c57f85bb0b2a2da45b08b6f0d7a3f4458e48f58cc623d257fc239013a243c48985f50d0a1c145b885a3166e0d341c28d708cdf08e42ca809d16d22d84337899b8b7e2dba337c239013a2d844cd8b7122762a6c3378aff1a46069458ec36d15dd2bfe89d8599044606d41b08b1c8cdf12f46b28239013a244c34c86851b0e19bc1c98aff0595266e11c809d16c2184c354899b068e435443190b52786167c0d18b2b04722d8425e86990d0a38345ed8aee96570ed411c86010bea05ec6438449086a2d024cdc239013a243c4898d8711e70d342d18b36813b23cc11c899b15c6027411184bd0d321a146b48d3b27d60b6c1678bf119bd2b8e2ca859903d2073a553cb9d19e923ce4798730952f1aa4553499b8472266c5718385013a2a5c1af89f0933723cc4cd4b1d8c0617ec2ca8fd316392a5e54b88f30b8f14fc2e3872e8a7f17ec2fa866b0a7d2a5e54b82a523e2027425e8363060e343ca0089d8964f00dc2cc8597012603d40144ae38bf6180c12c88cb1b2d2a5e18384bd04720e146ad48f3813a0db425e88f31ab6027411c911291eb38049f848f384724faa465c5950b3207b40e7409d813a35c425e8d55119623d447990110b4523ce11c84bd152e355446588f30b452a5e34c8d550b2a1a1416582cd1fa62caa47ac2390709232e024804b164d027625e809d1196005c032801911ea043c65948cb813a19be337913b119623cc54b834b0b462be2465c3550692232c2d18aa48cdf19bc4de8b310692168c5d0466f86ae19ba4d9c62b0ca122866648cdd0b4e335a04ec2390b2a1a1425e869905963f4c2fd86030b3202740348067008e06c412d913b04ee42244d9872f1b85027625e86990d0a0b3424b86030bea2cbc1a18ae30dea31744508b0f046e3c0404e82490e663662571c6990c062cbc1a182390b2a1a1425e82cb1fa617ec5718ba12276105458e4ae3965e1a142fa834b0e0a12f434c84970d0a3c0481582390b2a0b2c7e982cd0c0617d457180ab013a08dc1248bf11ab634bc16d8cd2973b3f746784b2f897a1a6424b8685059a03d481582390b2a0b2c7e98093047217ec301936f070a0982595cbf1164d2ca618381a51a1d2c9e66882db1a592bfe20a8d4c95b34acc6614ad78b2e50dc1df4aaf935a33fa25ec4bd047239b480449ad99e2169c683484588560efa25ec4bd047226b44224a7b8986132465f49bb87e60fe46d049479a2e4b0c6984845908a251c39849ad857a0c624cfc5950b32495a4cec4c51b41251e11c85f524060c62422c84515ad16966ce859b1a3112f62d284bd047217ec2fa8947133e2672337c8f306b20d3433749ab9a3a131c65649a198fa320c2638c66933f1cc42fa86850e092676335940702962b5a4a3c15304724c3c18f484582a6169425e82390bf617d4a03866a9023160c62245a58b3216940f881b1227612f4408872f1b9920462cc85a503e206c489d8c3b057600e42ca88110e6621146c4834d1ec216f44d685a3142d21162ca8e8c9023165462b8c4f0b7e29f22d2c8110bea1a14382872f0b4920462d2872f04720db418c466983ea4fa22e2cedd1a0d169625e8dcd1b4e34942cd8db5189d168e301869918b513662ca840b24f112f62ca823903f246ac2ed431392ce13648904239847217d434286fd0b4a0c4c2e284bd081a4e4c03c8b06897b0c4c2d285c51c6a198411c913b0b2e4ba462283130c0217d434287052406110492c83671bf612f40b6906f0b46367c2618db68b4721142c085a31b4112f625e8d008b8b17ec2fa8e350cda31142e28dc1161626ec4dc8df10a6a30ba2e2c4090a3e054c0a88dc68b4b0c4c11c913b1c6a18042fa84150b4a198c3338c450cd22b842a0850d0b8a2aba334cd23102219a462881a5165d19a66228669164e14341868dc122163592334c1a50cd120462fa92028cd318042fa85410a1a2bfc2e2cdc1246a11022d2c4450471168e2ca85a3076e2f445578bcd15fe1af47e845a38b1616546268c51183e2e6c59386bd0dd2129c14391bf207112f634586990b0215dc6818d05081a2c1c03c81ed0a3a139c17f43a383f2)) (q (ReplayFast.packedGroup 6 0x429c01781350a7e345c9a781d30e9e1e3c3b380b908fe063a169c25d193202f43cc80bb1a62099402181bb005e16648d28d1703a60b4c0b98ce7010a05e467e813526a90b4e2cc91a51a2e09740fa80bb1a6202f43cc876f020e17ec30186990d0a35d416882ad252a084c1d1808d19ce03bc085812d19aa0b4c13043a38c0217d42209414857703bc2cf42298c0217d411486a884bb02ec69880bd0f32099415d81bb04ba33f409a8d1703a609246c687c505aa0b7466a82e7828a501a15dc04703ea02f48538599007230ec0d891a5054a084c63e91f7251a04b46738dbd19a9097605e8799017634c468b825d18fa09fe13f8d7504324a5213fcc7d017a1e6405d8d3104ca429c0b68ce704f24c4a12ec1790d6a09746ba42659b3e166406a80c9019e034c6a18c9918fa33f40bc91a50d6a35d468b825d84264a5205dc1bb1b3e02ec06a80c91a86091464c41bb87ca09fa05dc0bb133e0bac66a812d04ba0b5401787510efa4a7205dc59903761df43b482651a86091464c931b017631f42268451234a367468b8b3d03be3692132c99f05ce36340ed8d17200a0aec1c48d74817b1de405e81bb91e6267a05ec779005e34c402181bb017a335409686ff07461d2c41c82651b3d20e605e8cd501da20e43bc840907fa24346d0426581aa034c6a1826519f920e605e8cd50ef203b434586990d22165434288391b42497c878890d8ebe367241cc0bd19aa1de40a9932f108d0e8e66a85950b2e0f9413f83a31b4a0fb46ce83df0996211a13fc595107102f605e827f1a851d963b283dd81864c6a05ec1451a62010c01785fb0c0616542cb826303aa096c488890d00ee02f406c80dd07ba33f46cf8d9d026a49b2486c145122234c40ea8043005e16544898cfd026a1d2c1f2890c922705140c84911818203440c88cfc90730b1494043e38b2a192c32685d51b4909fe0a29407037734c43d1868b0bf6166416a883905d209fc3958da707c636940ec81bb032a345c0f881b122761cc247ac0d3031d0f8e2fd8da70c061654949825884ff0b543d1859504fe016c09a813919fa36848498d9d266a4e7c6d2427f85d2363416a87a3005e166437f827f1b4a23342e381bb032a345c01c8c3b03e206c415d8f1f1aea0f8c64c80c7018624421f1c0490b2a165c6de8ce7064a285c2d38d9d08da13c41f1427f84fe051402482d500861e8c47a81f90b3200e403f8d5707ca367c3a580cf01aa244663e91a51a851bfe0ea81d91a861bfc6d2427f828a01242ca80771222074c0ea81d91a2e350c6d2827f220924460608077008616543a5890d919a0b146d248f5a69a345a41cc2d50ef220e2479c2eb05aa20e694e8cd48b8f010c0ec874a84bb010c0208d3105d633520dcc1b9025604ec8118cfc837309740dc85c703ae010c2cc87c5082a46941098c7d005a1d2c39f90a70f4206ec00480a08f8b010c68b9283032a44020dcc1b905aa0b6c5f88cd48b8f075c2ca83e51b4e23cc66a82db0b8e23cc66a805d00b20f946d2928107da03a43338d9d093e113422f8c99017620e43b341b98f8a33f418285cd03720b6c66a8cb91a2e0aac0ca813724fe075c021825d0616369c479873f12921e8410981bd11ea36942d38d9d121a0ffc4ce490d8b2a165c1ef8315099613c46d08da30afa4d72479c59507ca23342e38da4919b0f944dd83ed109b0c546ce47c5860a17340dc82db1199173634c868504460b3494541b9997204dc93f81d70372010c68b8195055606ec3d187a10f321f144a3831104ba1bfc39f85cd1b491bfe2ca92931b4d19be2d38da484bb1bfc68b8195109a350c479866f19fa1e8412e88cd95ba3352337c7970dfe345c3378c990186032463e8d9f119a23cc67e80c11b4e199c8ee48cd842608a48d382a71ae919be4798cfd0f2e19bc3e286ff1a2e01540eb82491b1a0b5c1c383111aea0aac0bb8cb88cdf1bfc68b830d0cde469c66a82671a86233467e88f3871e031494c8d8c919b0304452c14303211bfe37f8d43109b0344066839319fa31f40bc8d748dff0c1434c868504464a2c6ba82cd072a33f4365c149204519be18281b902224754185830d1a2e251c8d3821304ce350c3378d9f019e31f435a80c919311ad630085f50d5311048e4466f8b2a4e3c6d285bf0b92369c3338b628b8f07dc33185d88b3f04d4085453f882a084c05044bd933e2b8c6ae833d8732350a12ec1d705b606ea11cc0c501a2324a0d1c5bf0b7a29f2084cccb01e632c204ec109047202744658ae30b8d027604e83730bf6180c130853f04ba068c25e8699067a22944f88345060e36f466682dd1a5114fe2fd860321350976084809d06e608e42fd86030b2a09747e98259082a09dc3978e0684bb12f434c8685059e068c04e8373047217ec301853f00962b8c12e8b27068a0cf229fc4bd0d321a1416781a3013a0dcc2fd860304b209840238b27109a0cf61ba8a1e821344ec29f810906da27c42cc913b036a14fc19e86030d3202741b98345034612f45398b2911990cf60d184bd17362ca45524109834602741b984bd0c061a642cc833d17362a9408481b516522be2084c5fb0c061a6434281090596105412c453f813a0dd40d1c1a30a7e1cc20d1c2390a7e2dc404e83730bf6180c0d18ae304c2244c5b084bd0d321a147038277153610541ac8d691a4a) (q (ReplayFast.packedGroup 6 0x497a19ec0ef1b42001465c82fb034e0b4c08b8cfd0b06132c0b8817b19ce31f4065930a834f1a2c34b8049009a13f2077c1a70b2a3fec6ce80ef009634c419e8da50b4e225a19ec0ef04ff019c0348b0681df001465c81a705a6045c67e814d08ce043423b8ffb1b3a18042fa859504fe0e8c5d784bd089235740bd80ee84ff001465c82fb034e139c66a82d3022e33f41f18477067a09fa08bc6010bea1a1408b4467806e17d4815810f1776480c5d743e385f6069c2738cd505a6001465c814d0c0217d434283e30e0a119a25ec99f21b219bc69844778bea0bec0d384e719aa1a1416a83e30e0a0b4c0028cb9029a1804233cbaf250a11021f1c2fb0996001465c817702e205ec67e8ce718fa04bc06580f10106044c96593410f0d0e8e6088c3d0a6a309219ec5f52406442a12ec25d14c90bee27f80051972203c66a80371b420bec6f8906f009a05a46ce8cfd09a6160c52242fb800a32e430085f50d0a0bec67e811782ea05dc08b42fb800a32e44078cd51b42069c2fa85950b062944522853b09a6289c2338d9c85a7001465c80371be1045e2248116858f011c8b2427f9aba0b6c25e8d3084f3199c9164265829a4bfa12ec595186908be079902a845b03cc96941b98cc217520d3cda3034e339c29186010d2e14ac0028cb90bea166434281b92276480c38281b502ee345c67e8579045906e630085f50372112434b852b175d08b66078b11034a2b1a0dccda3034e339c29186010d2e14ac0028cb90c061a642fa868502ea05ec67e8d7506861c142bc8b87069a30520d3c0051972069c0b78c7c834f001465c86010d2e14ac2fa8685013e11240b881178e0a2eba083c57908ed03be1ca8d74817b011c59340bb8b2a165c5e040a99616144a002c0050152357408381e103ba350c2e68d16800b02ec6cf80a91aba04dc0028cd501da03bc63e811702161dc405e879d01aa09946a18d311ebe2b8a08bc0a91aba166415282ab0552345c6ba822f036903be0028cd501da010405d8d9f0152357409b8107005e166406780bd02160a941558d170b9a47c40da8d431b4a4a040d340bd81da01046cf80a91aba04dc01785950b2e1db43b887770ea20f9494083e91b3a0f7c265811705aa0b6c4658d30800b02ec6cf80a91aba04dc0178049017a08b43b881b9000a326401f874b214e03bc68b82ab25ae042c67380eb04ba06ee2cc8597006a1852077c0bb1b3e06e401780bd0152357409b8005193200fc3a590a7045a1dc402485990b2e00e40dd82a5021603ac077802919ce023412ecc7d04f24d3a0ddc0a9020e17346a1803f1aba04dc017859923e206d46d281a7842649ea002c0bb1b3e06e41168771017a01240548d5d026e00bc2cc825d1a86001468b80391b7a339c077810b054a0aa480291f1036a35d46988da5042608bc2e38c7d214e06ea002c22d0ee209746a180bb1b3e06e405e80490152357409b802f05564b5c0858ce7000a002c6de874b006a1e6463e8217034d097602480a91aba04dc08385cd1a2e0aac96b810b19ce03ac6de806d05f604820dcc0a91aba03540648d43193206e412e422d8176367c3ce822d01aa03241328d43193209761228d30845b02ec6cf80bd0152357409b802f0bf617d43a88045008600fc6ce8d31193208b41ff84011b42369412286d91a8619b43268a7c845b00bc05d8d9f017a02a46ae81370ea201146ce8315133902f61f283f507d221346d040bb8152357409b81070d321a1405d8ce701de02f415282cf021617343b68d430ec608b41638c98845b02a408386990d0a02f416785cd1a860b346ae859901ba0e6467e819106d201e40d840bd815235741168cfd067a08b467e80a91aba097405e8c9884bb0e3c1248d8c817b08b467e80bb19ce03bc0548d5d026e02f4085876d0ec6031495b422d81523574073822d037234c457188a51ebd08b612e8d170176339c07780a91aba04dc05e810b0ee21d746a1822d18fa085c0dd422d9a8602a46ae81790459097605d8ce701de02a46ae8137017a042c3b8875d020e16642e681b51a86084c0dd8c7d045e08b61c98d748377020c06680a0817b02ec67380a91aba02f409b8107005e1a2c34b86990d2216542cc85970d0a0aac1548d171aea00e42e681b323e200640da9005045e350c03e8da5042634c463e80cd00864a343ad874f1bda23346ce926721dd02ee0548d5d037633f405d82a902da35d205dc0a9020e180434c85f50b32165c342822d18fa097468b82cf017635d49518219115622a44cb8449151a14ec544425d837633f411680a9020e180c2fa85990b9a09740da816d046d09760548699020e1a1416680bb837602ea116c1bb02d633f20ddc0a91aba0e3c1cc8d8d1a86090c0dc8d30817b16540e881e503c236946a1866508161762054c0a9098a4a5c6d040bb82da33f2054c0bd0f3200bc05d8d310086099412e8d4303aa02a467e81351b3e0f8c0dd874f0ece08b41cb821304fe35d463e86010bea11040b991c919ce4adc64c40a984ba350c05e8799017634c413290a70c0217d40548c7d02d63844220906f175d02a604f827f04f202a213fc5990426085c8e68d1684bb02f43cc80bb1a620994853825d19320b4c63e8081074633f40508213082a09fc68b43a384ba32641698c7d010202f43cc80bb1a62099402181bb1b3e) (ReplayFast.packedGroup 6 0x3146478111045e01242268c9b000a0f0c65080c1193e097418a8c9103d201fc0a084c719110c56002859b25c61fb43cc92c3054a131c8068c8884bb124c0628087193e04241e18ca10b060972117c44d018a326c0028109078632842cd868b0d2e322c1178409193e09ee27e84d3148d08be0628c8b000a04241e18ca10b3603042ca822f193e497c2698c0512be169c6488ae303d2131c7af807f02963222117c0c5191600142cd810900ae03042ca81c119224b8c2d387f113221e9c84a91e5192907060258ae3212a3d7a088c00502120f0c0628087194216648d28c8f0b36030405d83fd0112116c026800502220c542618c9e822300d43458697191613ec84a8f5f192a2b8c64882db13fd021e04380ef88be0222043c109010e05cc00280471be61a5c86080ef02aa09141e18599234a031402a868b0b2a140408885d9194e33046568caf1976166c2d384d71809044666e8d230b3e330c6c38db109ae0ab428c409d800a0ed42d285a704f5021e0458109010e41c2044c5950b2e4c9a043c111008e00d4045902b01d6042412283c30b324694027805500b2015c00280330d1617ec2c5844d08c6117c23b81c11b62337469c8ced1a46318c1d3822f04920654661872b1b2e0274384870b1b9a199c1a2810b0eda1dc43f587830e721e741e48089010e3f5c96184d50ab220b42ce80f9064e1d521a2ccc30b32469469182ad1c1a208c6c341c18b3204248d283c3089a118c22f84770d321a1434586970a66091402b8005076a17ec301859504921cac1a2809d09b209ec2cd85a525c634542d387f1142e1e9c1bd81c089b3294c2a78a5e88ef042412280050b2a34dc6908daf1b92166c2d38a6a8787102c1e14239874e0f22088c1090116011c01a902b0d2e1a640888105049208e40758109048a011c02a80c124c6044c26580bb08ee0b7416d8d8f1ab61d7c0fa814b188e365223bc0eb1a5e34cc16c875f1a5234d40fa934884730424124817b008e09142cc91a500ae1dfc3d3823908ee34bc1c58d2c88ef16648d2803500ae030416e82db1a2a356c0ca81f509b2052c0de807f1b2e0ff42d38d8e84731e9c11c838b1a2a4d3469742399a5a4d34689410981a208e423b80d31a8e04240238035011640ac0758055000a13246588df319c61854226846308be352c6a285790a46135c2af81148c2b11dc8ec82388213011c01a808b205604242ecc4c90009167e6768ca1218237220dcc595037113de330849e899f0fa43a840a787da1d42002c005246a029a25ec5991a4e4694861448da6b21d2a245c1f915ed08be024822e814f001427b80a688ef03440658c72879f1a64342834723a62a1a1dfd0ab256d0cf60698c9c814f029c92c8c44843337049588db0816b199c39b40a788ee02d40028597191a4ba427b8d07091633bc0ef8031008e00ec2ca85991a020fdc26792351a06029c6798adf097a035410c879b2702331c079902b01162b3419e81eb25210cf667891a7057b0a94806421981aa1fdc91a8d030b2e1604422848c814f48d46818d011a0e16040538cf50db22992053c4cf008e165c2cc803b1a02029c0678c6d011600a40798cc7246a340c2458cef048a33c40ca80db1a0e0fdc0fa8ffd07f633fc26983ce814f122c677824519e2133c91a8d03017a341c68083f703be00c4023803b0b32165c0538c6d011600a407580f3198e04cc2cf40a799e2010c6708d071a020fdc67781df0062165c04180a70e96429c99c83be814f33840418cf1246a340c09f813319ea331c19e842b201a0a9415e80a7043233e22cfc9650a7f0b74295c24919f5133e91a8cab098a340a25eccf51a0e1b6425e448b9a0e122c67a81e509ee34041fb85990b2e48d4681813f0db212f48d2841518da084c1df85b1019e10ac67f80451f4112f62fd85f515be19b453e448b89ee16640f881b10c02449419e42fb83f23ff205ac005016a0bec23bc00517264022233cdb908a236c21f1c44d0aaa528217dc595089a401c67f845108cd02d600282fb016a16c467f40b5800a13dc002859725d211dc05a85fb0c02180c34c85950b6211d46d883e3067a10ac0b580b102f238446748d79068612f42458bef142e0d4c55c44bd97da2adc1a98b7e89170fdc06485bd0e76122a23bc5b11b510bee00282fb08ce13dc23b817507c511de27b8cbd246a13146db43c38b2a0f0a233c4f71a010f0e332908887770bac4cf42fb878611f41f4800505f60eec1f1816b02ea32a48048405098a33aa1f1c6010bea165c61543bb99c20f8c064847d0c0217d42cb844718da0eec0408433014610143b08d030ff6160424443e38c0217ec05a847d08ea00ec2fa868502e61c1451f86010bf602d423e84750b32165c23389970a7a0f8a233c6010bf602d423a859500d2019c02589510bb62aba1f1c17319f2252c9b78b7a85f70bec2a182fb0b021a5c30081550a620f0c2fd80b508fa11d42cc83e317be2f8c89d8ad715662c0c0da81a5246a34721f1c53505f50cf62cb83be85f7165c42283e9019212243fa876325cd0b4e7df884683772f545fa41a799b6069c26784d119ad069e6d684d719b103be02480fb037502868f180a0800b001465c82d301e6050417d80ef034e00dc6f8846685a70bec07781a70d16180434b85f50d0a335427e82d3067a1c145d784411f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c5d741a7834e464486e8165137a14f44b841a7921e26e40d382b08143020406180a12635069e4dc890f084e01cc149892a8223259c1a787ae810f021c03f85491f36044445381a71f72221c2a9888e834f220c2aa888e832b1b5c0e182910b5104462a48f9b010e01fc44588a70a9e223a086c7d3224104261b780bc81df070c1488510817b0804312928e810f15247cd8087114d02ee02580490d361a3418140898096011c30385fd04c1021e0438089016b22242ae88848113013402485490dae140425588850ab62232043c04d008e15247e28423111a153c4484059805a00fc93840578ee64b5a027d16d142d002e04380050016013c66381750992329a027c00b010e00141da86010d2e180c34c85f50d0a01640ba816f02f63384382853119f20d0c05a804f1a021104064842f191a015c086808916ee0c94295408999f20d5c29e8afa809f021c005805902ea166405a91a519de05bc67080f10d32180c0bd834319f217d43428705009e00141da85950786171405e8c8d010a022467f83a714e203bc68480bb19e22abc0ca8a1706a22d0a05dc667006a16642cb804b15c600a47af80ab0cd1022604380550176022422d84cb23da3412077c00b00b205d4043817b19f205bc05a8599234a1a6430183430d2e180429885f50d0a1c145d780b1079d02f62cc91a5000a0ed40ba83c30b8a1a640b7860302f60d0c67c85f50d0a1c142ca824500ae03bc557810d142e2c941a88c4a816b002c02c816f010e05d434c860302f61a5c30085310bea1a14382868b0b2a166467980c701aa3234680805701de043467f80b524fa40140da91f105fe2a9c82389ad14562d9a05ac5f50d0a1c14301823319de085456540598016021c002805902d61324655405980b2021c2ec8caa80b31a5c34c8105013a002c01a80c10c02384429880b5018e016420480bd0786070400283b50b2a0e8c5d78bbb205601342ec8ad8817b00142648cb0816b001402b84c91911027653d800480b31a5c3008531000a0ed42fa8441175d015e01a85990b2e0b1a005c109019a09ec00582231a91002e08480c3010e030404e800b05aa2b8c7ea8cc7191a14fc678400b813a042406180870182002c1228fd51919002e04e822f078609ec08880bb010e015402c80570182001405a8fd51a0633c45578cff074e134c1e6932d0fe2002c96840b5813a021c0608fd5198d027611783c304f6044405d81090186021c06085951ebe2b8c19c80b5013a336466e8ccd1142069a05ac33d19e902767af8ae307861a1408880bb0bea02f418a809d24ba02d40bb8704813b16545af8b65168e027410c433d8b2a340c6838aaf034f1b645b240bd882a44ec2e68f5f15c60f0c08880bb0b2a02d492e8b65168e46cc26981a71936118c05e43399ebe2b8c5538339204504463458697022213f219ccf5f15c60f0c03d814924be173405d83150672001466c84c7194d0ce619c80051356131c5858cc324ee166c60343399ac20b6c69a4315800a16544d5833923660c546e04339800a131c5859277168d08be117827b8212033c13d80871a02054406690231a8d0c562cd8b5c84f70304865840902120334061808701823234679827b08c6127c3338d0884f703bc04383c3048a2abc6838cff008e331c20480c1000a0ed434586970b2a341428084d7180a258476e909503de17340a68c4684cb18042fa8448845f04240678db70447130c002411187fa497a084c111010e31b40848005076a05444d04109810e04246364111810e31b40a481098182064205ec047006e00141da868b0c021a5c95f8df1081213f42b6408780b2001406580c50212021c6408c65078609146438c7101de31fc1d385a7022231a405e8c6b01e2088c11783cd08f2498a117c0ef18fe132c26982651905088e04380cb022231a402c8c81018a3194084824518e20f0c64380ef18fe169c1118005074e011c06086990b2a1a14633822909a6320c20490950b9a31d41678f5f18de0aac16d8aea817b00140778c7f074e02f48608c67190a135c114d32b108d04460658087021232041e18c87018a31941228c7101de31fc2d38223008e36f40884223800a165401c8223131d044604380cb02120314632824518e232041e18c8701de31fc2d386030d321654635811118f20d0c50b8325049231ea111c59b18dd044604380cb02120314632824518e232041e18c8701de31fc2d38005044631bc2cd859514d5021e06980870212001419e83b5045235f4124838b1b21021e2cc8109234a031400283c3010e3284647859b022208bc64f831504f60eec64a86d914dd09ee64f8c9b0d161a5c13d8c8a862b0314043822f0222326c0028109078632842cc91a5191e166c64885a7062a07d42cc91a50bf6180c34c86851946199c4118669236a44ec13083830e5d0c5664f8ca10b2a325436c8c48845f031404381111936001408483c3194216648d28c8f0b3600d40608595081208bc64581c11922169c4c890951ebe325416d8b5c845f10241178005018a021c0888c9b074e04241e18ca10b324694647859b006a03040248147212a01fc64a81e91922169c12e87e7067210ac704425d832a016402b87a70f3e20240df92c30612174a117c0c5010e04440848599234a323c01a85fb0c0211ec11792eb006a021c2cc8109234a) (ReplayFast.packedGroup 6 0x42d447d834112ce240c2e485950c862414524853d11fd00de007801306b2226c185889b0056004c00890d510c2202c37386bb001e163405e86a10dea442436f93fd006e42b414180ef092e1adc47388dd131a14f446f40ef80da01bc18f403780da00dc01d806f097612e418f8e2c817b3ec41ad8309050a513201cc013001e186444d86a10dee0d1c9b480ef067100ae00780110026226c350806d00d601bc038912310b63e9c015808720e6462c560837306ee247c4c78327129900ae00880131136003c350912310ca1d1c430880b0f860d6430c86bb005600e4480830b06f24e6c8b58315207e0e741fc813d03c6099c2e8828b104a0104030403980de01b418f80110026226c00786a12246216c7d382130dea1c1c035864b0c5a09a4926872f05021c3c78788f70526069a007c01311361a840088039001e2c1445d400f807222ec05e803911820044009889b0d4201b4035800f00de01c40848087172e14f45d488bd039a22c445b8595217a082c54580be8213004c309858d0072004444d86a10d761b9c4568073061622c414988a906ae0a14a2686f6817b00e446080130c3e151c45a40398026205408480390c4e151c49d4039902a042400880130402226c036806b006a00e40378071046a4a3c1318347017a177c86a885b10ca3e9c3a38315120a021c90490731345042610080110026226c35086bb00da01ac01a803900de01c4316860d021208d49478263068e2aec40e85ef10c6021c41386510b920de448041098022004c44d86a10c4e2c140098547126502f611788ba8027088c0098345067a088c0098109017a22d4111801306a222dc0e0c53518890426009833d0446070410a82c7021222c2163d0c50021085600880350072239445488d7040220543138235017a23ac13182c711a507060098223002208541a3836106d622c445d833b077622b418281c08027088c19e8011006a00e44da8943118e080440a92530c4e08d44d78263002623c41ae8999124e0b1e1bb8eec8027004c00842238022088c4da806d00d600dc01a806f00e20dec49382c7218a0d2c1bb808711e2462c148886b10e2125c7d98747060a44e41ce81550ca90dee111837b11e20d7c10a437b8022088c009c9b50e0e01b401b803b00de0a9418683210e62004a111c33d074e0dec037806d04460a9419081a5006e00e401d830d1dc21324711437b927a0d444b7853514c9088e111893d286e23ba1a8c623006a00ec1bd422380da01ac01b803504461a8c00886bb00da01ac03780710786235c1b0891506760ddc47d808705221c4424b886d060a202c36e910906a10f0e1e1943706ce234a1e1c3470c2e16340fe83c300220cec31186bb0dce01b40358035007601bc03888cf06ee021c388844910de103c20c882d0c6a23621e1c0110792109c24b830507850f2619d803500760a0c14883770cf20cac482907f12d621c404bc8fd05fa025a1ddc0110d461aec1e1842705060ddc1dd94b6878700441bb806f00da01ac03880870d46004435d871110da0eee4058c32874f0cf449983a7286e23921d3c99500221a94373806d006e00ec03782a5218a0c341aa8321123e0d9c6a98f351c564da426384c104e624021bdc41d08910d462dd9209126d0d1608488c2867b150462243399f621bdc1a988d285270a4c2134327a3220a6482281cd0daa217a18ac37906160e6a17ec5551581016602c8448845f20544c9421988624d3a10ac0ef2775077e74182ad1d3d069e185830d119d048e105849c80b3106424f401180da01ac03780710022229a009ce3109923d1a008c89b042a069c036806b0022003c009806f00e208bc0b38879035a0f6c7cd80870a36048c44383df112a159c10c8507110618cc01b8035007200ec25283c71bce3ba471d8f7b1cd22004705812d253a0fcc0ef80590ef908be44d81a700e621f210ac1a7042a226c43e884f00e621e210ac89b034e08543968097045e150c163422f9616025c03680710a3e1cb440a86a5006e01bc1c182fd0a86249c46389a70dd6163c35e83150522125c4cc85db060a16fc30b86730dbe08bc7214315924e231c1a5806d00de0c841b888f1061a3ce217ec3831f3648247cf81cd05fa198c2c442fd870601ac0079209039a198c9f04215834e01b40388215124201cc48283830a3e025c5858073120a1bac3528037007601bc03885df132648242c689a30d7a16fc81c8e431f0208be73e8f7710961304193883e842b025c03780710bbe069c10a8543106a01b4038851f0a1a00dc01d822f0b92390c2648f80858f24240398926845f1bbc0358035007601c417e9209045e183c30889331176266489d8e4f093e110a117c50d006a00e44cc898f1882170431582010c4a51cc3284215901608bc10a82c70b920bf64808073123d0b1e81c86c110f108be35e85c12071085644a806f00e2177c90441c18522125a05ec3650179069e037806d034e070418f8381232608bc1b3827b121223c44da82150d660a14360806d006e00ec038851f188a2c2c5a98d631c5e3d146af884909821d4a13dc543188908be036806b006e00d4111c191030d0866035800f0ace02fa10ac90911e20c244da41c18da2191c8c2829926d246441c0806d00d600d4008800f007601bc86e835f02ca0c8417e812325b61cdc05f8c550cce)) (q (ReplayFast.packedGroup 6 0x207470e482b85ae3922400c1df1001208e9bc8028903b385c3268e1e90333a3c3268ea8902b0e541cc8f10901b1e640d54803809607a403f41df83be0aa41558e84900320bc70c82a71c291fde06c88a4813302640b347f58c8a026a37bc64b0dee0cbe1978a6488a7020422946b7808e1ada3f6cddd014e376a3e9c9cd14ce284c52f8a9713f91f463e880cb01a6375a3e8cdcf019e3a5a3e2c485090628823e1cf09071e3c623dfc5850af23c9a06bc04701ae01fa197c5c1065d1bde37b85c916451ebe2c18f248ea7100c3a947ab8b0a3ca23a9c0e30ea5016602c84a08f3f09a44ea479b9e9a0e64765477f809a0fec03f477386da1cda3b6c5850b063e323aac5c90b7a2b6a3a9c2c326ad0a4e2cc869903620a4a053c045014d1cee1c98eae8e5f03ec09240998132096a38ac61f156114760a3851c8e27054498b470b87de2faa11cc45125ce1dac11c47099d4e3a6c1c98eb28dff070c15c869c86030c0405946f794fa12142418ba68deb1b4c27e42c789c20b1a36ec6dd086610bc6f246dd9efe10d46f446db9bfe114479146d58c8a15a45d5467786a607f430c8677065508d62848272829f053c07382348bf714dc9a7400f808e003a2afcf9b0e69144e07883f51616144a27bc1e5005e04dc6f640b98c0217ec23a40018082001c05c80010e7d091e20584f6843f065c123804b080e3fe410f855f25e51b0e73792428d7b070c8a241cf833e073a35bc0db00fd0cc6348833114d11ad6024804b05f11ace02581ed00fd0cc61988a508d5339d473d864d1d011a463488a5d0a96293a348c5530a9e290a30ace0f07ba37a22abc5f90be6426a189c5bd0625123e24785550aa628d20ddc55703750f8e1f1854f146d125631a8715144a18543638b44837706ec24a8c168d172bcc1428b328d0709448748608852b0a540d8467f850e0d2419540ef850e03ba33dc6a5186510b671b82ab1dc90c2618486c10dbd0c9e31681fd04d20ddc1a5870f0c261f44418842c839b1acc143867e8127190c105837d039a464419393e70126098233cc07b229519ce2a9854f17ed19be1bb901d1f6a0cb232ac0ed253d194601680cd0ea1173606c92c08a2704cc289880300dd0d0e1a18deb0d320a842e6463381e2055a315c04b032e16a2165c2910595186e06190ab07b9185631886c28c2707f431682690c364f7a048c091016516b620584a08a5716b47e944938d62069429582af09260e444bf87b481ef03dc9fc460785b62c4a007c00f188d1816007936e8b47003c2d145ef801e37c22efc00f17d117660078c288b9b003c5a4429d801e0a722e2c00f248116d600793dc8b53003c9e045a7801e428a2d2c00f26e9167e00790948b3b003c8184597801e3f3a2c5c00f21d9162600790a48adb003c4344425801e10922afc00f205d1576007902a8ab7003c7f84559801e3f82014c00f005101fe007807e8a9b1bbc3d5435f86be0b2a29fc58d0d620a1441f4539801e1024840453380fa4bb21e4c04507910a0e0a782828013076c00441078196041a295c34b0b6914663608b1e8a231bcc55442af869e0aba1f1c70707c5109e35184268a1b070c7ed410b825a042a11cc3e704710d661ac8c42864f0df419344fb83a64d3201ac72d006913ce2cb880c89ab159c5eb44cf83864522260c1c323890b2e0e182ca85a3070c16842cd83860b3225dc565180112e60e191ae893b1a0c34286870d020ada24bc1c310a509ce353827283ff1af40ff4493850e2dd2246c6a3103111de353867a8863184491044278d764eba20ac00f081a07dc852410b81da042a1fec3ad25d10f7e2d790f087b7070c80243cf85d6443a1e4c0d3099d0f0ea0e834d06b227121dfc6d328c10eee20c937e874f018c00a836f01650dee032804d009201a4340868714c10dae2f985f708e90d0644883410a8222021a0c8910682150c45143618d021a1c27e43418682006c034841d0c46468a1a8c54311210d160b9948886830cdc4484339911a14e445143378a6a2232178c5811d8d0b3e248861f083211041da800515210b1e178869c852f11bc23586088527070c167428b89ce456a141d275032109e65858a650a0a292a133c145259247cc090812709e639ba04ad0e9017e127c24d80950c7a4dc2126c44d07c652842a68a5c846b003c56741a981b602fc20c824c8013085c96a8009035108c6016848c845f03141df41cb83e20ad48d785df058a18dc0e54223805a033c3a64215829a4c5a0d3c14d0c0906860078fcf0cca175a0ccc40904f1044606593128213182c35f8509066d03be358834f03fa04443df838d062502f61a59121061a485a04bc285061200da043c1c3052e0b42038cb0b188a14145c2406f82660452036c62500d708c411b8199036500ee0078049215100e6010841f15ea25ec22440378d6245d201ac61d0c7219aa015c2ab1c51004e7d48712802318b4816400f80560044009889b0d4201b40358035007601bc0388037010e00e45d4885b1f4e20ac560800f0b7648244d1894f12d6151c49b400f8022004c44d80370d7600e4430880b10c642d401586a1001e1b6ca2540378056004c0078011113600dc05e88f70342218c430885b216a202c7d3854711f6025c5688904812f00d401d896b012d02f601b802b001e004c44d820b0526233c7d888630a8e) (ReplayFast.packedGroup 6 0x478c1ee417180560cbc163864b02e24c4439982df09ca11bc235824509ce0dfc1b182210d2a366c18192a686ff00ac32583d2865f05c416f856309c601e419742df82e20b1c988864b0e6600ac1bf807905be3112163c02b02e201e416384e30ac60924197c3bb175d0b1e03c81710056192412483b117862eba136c32f090a17020b8c64b0e6e0f8c163807909561484015837f09961204765841b09ce39ac097817101b643d4873853082e339ac70783331cf605cc0b8826c883700ac1bf82df07490f8e5d782c780560dfc03c864b0996180c2559153083a3b0c56a91430a621ccc27384e306e205cc87a8171032a1f4c1368585058d0dfe0a89022839f191c1bf820b039e09821e9c5d725f241d428f4313883650fa177cfb9175d0b7e16f8ecb0af23e4a16fc5770b0a3b4a163cecb222a149a03cc64b005610245c0922d083201e4163851e85a708fc1258608858f2b4c2eb40798c9600ac2048079170109b671f861505a639aa114c3e90451067e3f583cc82b30b7c54040f78f161e343bb90a723d6045204cc0f124c5023e22288dc805700ac27381470132023c8a8939310d2233404dc579188902660158147250900ae8a880f70b76026c04c802b011e4e4c0a98879188a120424290b1145e28c440d8a3281ef026c04c802b011e21a4450812f09964be45d7852109563ee407b86a90a621e1c24090e7010a383a07bc8a102e2220c45a85e109021e6c152910a81370264015864b2936023c1b6910b292e22b404d817b0992220a04dd497110e05c436e4099a2a2192ca4d802b011e026c04c81731d82180a04cc08f01362284434842b0fa2110c202851f029a054c441812f0996311404c88470f56138c136409b90d20db48858c450f560e645ad402b8056192c6b680799f72180a015c409011e192c265836f06da442c04d91511ada147c8c08079029a06dc41788a50055026e2ea917f241a07b481d40998c062b5446685790749023e047864b0ee6442c97c90cb0b2a192c2ea882f1b8d023e325808f0de212ac7dc87730e6a1b3c9b184bb1316159497c85fd02b2439c3f6815f02ca15340cf8098811f454404d808f0c961cd49888773188a442c07b84830f8503de29a8a368137192c39a8773011e1c7c3f682c70dde1b3c325949b01ee026a163c6cf0dde051c163409b988a442c280881505de1efc32682a2811f192c20487730e6a1bbc367851f1ada01940a681510cf24c442b4864508320dcc3f6873706ce0dbc37d809b0d0618240bf8c13011e0f641e984df0bb20c4c29a855c858f39bc1638120849b0934a5083e3148123762f78bae807302b401c43278c1e0c9a36ac1d323c90dfe368837e8843108436a425583a60952118c0cb04610b8e37882e28b6b1bc42da48d99d06085c6e846038c06347a45dc579261900ae76d88bb00563c3a151c57905461efa280d3310b6212b428048d78672435a469cf1d1cb20b6478748bb9cb2178471447ed8df21cda02cc17300b109b601787790efa429c1368269073245dc3f648ad9f0622b47904633810a18ca293c5271bee477c6ea488b8b0a23d236ec36f11161b7422188bb138d233e3398c30919b3e4c84f8f2e9117101445494968b831704445481990323a8a465ca6f13da27542498a1a918f182c30889ce852b0a540db48a5a1e63d5a445cbcb178d221e43488870d52229444588789187039c6ac48c181be432a45ec0c901aa37fa45dc26911011d563aa89ce916f03340678f28916b192c24c84811e512196204844285730ae40f991fa854f0a9c43245279baa10cc76544b58a4e12d21d2c3a514cd22c632387248627272c4f28a1114a60c4c52a48ad8c9a3dfa454c4430c46111c20d83bc855b10748ab42a7855a38941538e20846f189c11b48a5825e04ec72f48a19ce239643268e6a913717cc59c489585ba0b6c7a1488f9cce395416b8e5e911b075c77c488b8dba161493748879bb237bc3268de8910b161499b48839c52391c3268e3e910338a42648f2090fb102425048798f363ca2434cfdf1d39214e23682450b71180e2a1853514b5040620c8623088d026604c825b041216a204cc25b0132180c080408d811a02ca34cc5f50c02110234bc38d1d210a5616682950591041634c8697020921162d282cc908703cc57442ad90ca0ab41548ed68d931a8436444818f8a214c2408a38903b13246614815903a132475f8e950c9a3aea115c1470e5d088611582208e7707dc35b46e3902a1cea370c8431089073e0f481ce8b8317242e08bc48ceb1b8433a86e2858707dc9e84167a5fa0b0c0b348659db23c141558e2686ff0dfc8ca48639cb63ccc16e8ef090b727b450d834f13a9210e42d8f3f07163cda3e1d23b0f860e641c88f3e83bf077c70a8e19054e386a416c01f10591f463e8884290b70e3c1ca8f5890a71f14513484da41a4fa2422ceb71d460e1c75747d181a21f42421c7d101aa03346e940218042507a2dec5bd0b922d92177c5850af23e42151c3991e95067e0cf82ef054520be4178a6f0b8229aa41cc8391e7e399416d8efc907320e472e82d71ca520e616c82dd1de520d616c82dd1d1120be2e48b7c905b008c0b3455d94ca279c50989fd139a210c52f4105820a1572400c17302de200240ac8151e6e0e5c784473b9d2e1cec751427184e2191c7cd90fe903b))) (q (q (ReplayFast.packedGroup 6 0x20dc18746499d420b6c745462b9dfe225473344819ede16047b542978902298a128c251052d029e0ec80a685bb0b7477a42d785ae218c73082db1ded18660f2888c8c2b16042c28ea485af218c16c82d71ca1183634d84fc8bf300bc3a745e38bc62c5a2f5c82b1c9501ae313806a8bcf2ed423f8be088531aec186828706ee10a490a45e180ce019419086b486cb0d942f045e395e601cc57343098d4e0c222f0cad3041e10922e7c5cf15ce0c2c58b45cf861a173a2ecc5c9139d173e58b8307169d14660aa9420881f482c329809f081e17aa11fc209047d0a261ba8288899b0de459942898d420a2454985e30bce13343e085188b833dbc73184d11ee110b62168f3a872b0e543844575883a4af21cac3951e760e6478a45638ac6126223ac57508e916b632f82d2896b0c341838a048207040c25a45a3938a0dd44e1456d83e206ba2b1d0bb10990d5e2b1834d06ae277203cc7c500f115ae20191288ab7156c977408b8116071c014454d8a8615044a245298c3a1c0a293c4070d650a4614882cc8a03246c9f68eb907323c6a1cbc5430c290e561cb83951e19137e07486650b590e1e1c38ead0d2e3a7a25dc633249246e20b8c1710d15125e2e48496800f380c8ef8de080071c9c26184c51c65000600380010e7e1d9c00191b680db481403644759e56160c74d43c38f5e0f0c74b43e3883a108c24c43c38b023a621dbc0771025096e12d85810b063ada1c9c1c323610e263b68ec90b023b3a171c2e301a203146fe42e39d32031c6fa42bf857e292a167c63d05c5096e7ba85851d7108fe0e4825a811b02342d182cf047e023434285f50e0a12ea11fc08d0d0a17d43828389059e084411f8005076a150c1c985270d321c54333856b16da0e5c6824393811a1a142fa8705059e2eba1c4c73304210b3e2f7808c847f36042c18cf8842337142c18d0882c70d54871408d988a0844046823f1302188c31285f70be615bc2ae82f107121a44167858302c508fe108808d0c3a1c0c348856f047e09e47664389a6322afa167cecd072e0e541788f2b0cd23d3a0b1c57509863af2046c59d011a058c1674335943e0d2c4ec42cf8ade1cd42a64163842202344c086230c4a17e42f986ed0a1e1cd434381c30bb2058c16741a9942a0edc50541638cf2058c0af810f07c6061a046c2110a1e070c04681a9149d0236046856f0d22084430e8703047e1414766423f84f23db41cb850105e102360468a4f011a084428781c30d3e287c5398a8313e21bac14384a50b1a1afc8df8ac4811b084428781c3011a06a65078a4b218a278a046c50f0d0e0b3c0b1861d03861a7c34486810dda154c04682791d623b3411f85730a5218ec248871526e616c423a81a904a2093c1c3885f063108fe2a986c51d623b342b985290c761824239823f06e60e24953940b10bd08fe3888eb910da08fc4058e9907261b7a046c5530d8a1874381850f03861a7c343868104f202344c485730922400c35483351195023613c85530d8a0b3c23983350d52199c2e786951eda038c324808c866b0e541c58f310dbd0b3e298852d084615ca108c2cf0b3a0f0c10882cf066a29a45338a1314c62734306862d0f950cd63998335148a3dbc1d280b12286061c4078e6309a2134c7b88f6708b615ca1e1c2cf0b3a084439984df0786084416785430e6615342b986f11c9e18522b1ca1d069227ba108c2cf0b3a0842247c209163108462b18a13091e08442b182cf139a29a4533861906ee1f2c31a8a3928f205541d7448f8ac6284c2a482110ac6299c4e68a69148a0ddc829886b1f661d0c33b42118bc2158c16782110b52080c2e0856d142629a41bb848f1eb915b610183850c7a09dc3158b0e842317842b182cf0a9215cc533856d200608422b6c621084618ec2b681550f9a29a2315d1d927c5178631583c28ac70b3c2ce86dc85e31784178455d8ac6157236ec7310c560f0c26f45cf8b06173a354c5830b0a3da2315c2cf0de21aa431e827704022c3c81992070b824764315825a8d530b3c324c6f10c911a56378815f056e061a339c203005119264b48572870f19241c483871d1d192678383931d25176661b8ed10b023b2a178c5d905e23b3230ac5411461170637890408a9b15342e045e18aea15e42bb8ec48bb3160c2c28f8a8123038c04842cf988a150c16745018cce3caa167c2cf0a4e1ccc2b785c0859f1cc429385010b8215ac1678bae8b8320f476945278ce6149c60645638aea15e4758455d9d66160c7b645278a96233a280c4bb0a021574398854d0a4d157629a8bf68a9b15d42bc8ed08a4f1cc429a8c2d0a1215bc7ca45018a8612ea26fcf6f0b063ad2117c22f1c0912ee19a8731066215bc7b84335866a284a255ca83143e01cc50444738a8228ba237cb5100e62e3a235c535088f15045db4441800a0ed4058826488371aec1bb8287165a3eaa04ac0dd01290f8e0718300804320b401080fb10450a8e2c282a2877718ec23d43b1880a21921bfc00507e60f9c6d8432f92ea0edc4984313808e013423942df97222f72136cbb3076e30620b8c289050e2b9a03cca2d08fe28ea015c02b00f244ec1bf4079805618042fa8079000a0ed422085950c9605c439b881721621bdc6dd41718b2a192c3998dbb04da205a015c1710056192c1b783d2858f0c4c2234221a69e) (ReplayFast.packedGroup 6 0x227c006449d82aa20447968445008e4e0c8ec844d0d3210ac20c88670d3a180c29784631e521eac24e87948d3b409c3118c4509fe16d429a802b14ad1a668e486ad011d11e606980c51e5211e46ff4697829a203c5f880f3201a400427083928d23069c790447990223cb40aa8d51081243a43418f2f0a5e22ea04cc47901311a2e16d812f23791a16268857b0a250e5e1cb89768d07118c04a46598cf2396407880ed0cb239d233cc7f71bfe050c0c88f030182037c7948dd90102483c9a8467789c20ada339c40b0d6516767948e750996134c79181751bb222dc041843301461d5c3b1859d2576445c6ff88bd269519660b48e288ca722dc041843323b6028a327c52301062ff22cec4c31e41116e22d9116893b0fd41f483ef1e5a3c8c790846d09c6445a222cd51027a04ec09781351e5a3c3c72c8e2917e203cc40782ed05ca1274270827e872f10f420192f31aa2038c21e8403072e4b92221d0e9072e47221b1c1f90ab1092e7a782a91c8108161b1859d040a092c2228443209202c432981870c9e421a329c3630b3a081412584450c4e110c82480b1030e0b1c03d90228887412405882a1021e4b3c03d84431702193e33386ad0c05092e1b182052092092c10742a185420574883420581620d8c10291ce8c871c743484609881a01fc0fc864e8c0b09a43aa460180e628f22ecc07314ed13e63228abd177a2c02197c32f0eb1137602484f8896f19dc928423189ba288c25b860104622cfc59d8507166908c686e823089bb288c36284b70c02407c436880b28ba28ba137ca230aa612dc325823106ce1c1c39a850509fe3e54137856e896f08c43008a23145a0d9c30e86c50e0a1af43438689188a12dc2a9871110da202c29a8afb1f5a2eda118ca0b04621814901861d145908c650586090c0a180451184a5240a08c42ec8aac84631b1480f88710e8e21ac7d9886d0ffe21bc41387b1069609a4118839b127e1b6426e461386da1f62304ca230d8a180480f886d101621bc4138a0b0c0a00449028fa5155908c63168611069607f40cc8269227210c41cd8653073e07741fb813b046118164ef8601039a288a300c37706f2282c86e89f48be318b4134861106ee07f438791d7106250942c286528bcf16342e485f0890b179c24284831745081e10386728beb180c7dd808e82fb203c0be45ef961e09dc31e85ada3b2401411344cd86ee13322cdc39721d242422ccc37913f5165603989da839b0d240e64563941627d40398a2e856728741598a808003000433c4251800209422a2c0010b591446000856289e3000437f44c180022aaa247c001091d02460008090872700041c9402180020082169c00105a512f600087f486030004180447580021a0a233c0010d85087e000821e84cf0004133445980021442224c001161902560008094839700040e5419580020652222c001204111060008a9088530004a5c441b800252921d2c0011c9d0e8e0008a48872f0004819437f8002116215ac00105690ade00082b68687000432c432f800239ba18fc00109810a4e000860884ff000434e426d8ff24d6a11fc23f0e21099652a809313f508fe35d86c5149508461a484288373140c23a408b808e022a0d8c34d0f99067e1a4841a83330d2c30941178c8608fa05cc02f0e1502763798342811f0e5c1d2403d8c82214a002c16b1001000601e806900ca147c00085f50d0a001438281770139001601e8001000a0ed419788d704ca05ac837403d800200141da86010bea1a14047803d0e0a38440bb84490372207201ec001007a054494286b4811f000401e8151272500f604e85ef000200141da81168017050c7814001800a0ed42ca8599011e019c025804d04fe00045578d0712f2264476e81b1227626a42a2844112710006047806500ce01a42ca859900021a2c2c1800b088206c428f827f009a012c00285951a3a46cc2cd89908017023c2ca80010d1615042334001811e09fc026837f0092002c0328063009600f4034800500660ed43008cdd017204bc000844d257e12f499b851f09e1000613f804919ba011c650812f009634e4026837f0016019401e8067000a4dec64384bd00020b5416d831f1ac904160cf873e811f00141da808f03321a642049289033200141da8bbb0882023c34c840904ca17d4342915f0a3e054c0a38293020a18140b987050d2e1a9a0ccc1b9011e13fc97c915f153e341c1088db908121c0428f8fb902a62ebc222819912e508462c28c44811f00141da85f50d0a023c622821104ca150c29a809d1be641bc136817b0e0909b62ca8c2d074616fc60e4211811e06e66228541000a165429a81b90bde09b20dcc5ef08d5023e36e8005076a023c34c81b904223112047c6f70372023a37bce131889119e2ca8941127216fc49a40b9808e013405c8005076a1a6413f8db9194210bc233892c84db09b42df8bb08dbb00142618dc08d6b00141da869911b91aa67cd83188a9b03a4204859e865f00142a6832e8d4f00142648cb68d3f0d2c57944f18b063702093c4f1024d1a5e5438aa315291a5603480630941023627f808c8d231874919468b94ca25d42df897885bb160c7a442978eee01ba03cc079052d0b6644782d905b919e63788fea8cdb176c33646778ae23b042b944b5896a276c18589ec8cd3281428489f88cbf)) (q (ReplayFast.packedGroup 6 0x18c4376870706820194031804b002e00540248059021e06040bf834706de0e9c21f843924a212dc7dd854908c2302c34d868d017641cc18082ff06e621ac0fd83051f66004c1bf867f0121011e1a0889700c601340258069272a0724320849e803309ec4514007800e006402c8046812311644918269116501660d883408033001c00c88e311aa059429a88e08033001c04881670032247402c8541122d016604487071816016200cc091003201941a08f0306ce05940448707002e019c03483210a1e147c1bd810f188a15bc19881df085a160c12541678122001c044870706820194031806700d2127c24d832102ce05941b393a51e0615c412686670729059e0448919123a249435d82fd061a02d6436880b0cf5011e05a80468123024405ac16511ad02460038047981224a2003c15501120d04031804d0096011c0348377000e024443b832d20fe21c481e8897016a128424f84190c8216e423d86b90d5502d610082770c7a42ba048c0890e0e02d4130809100b31cd4311834100c6006c0349027077a0162048c0b504c2188c0aa800701120ddc12b907f10e20c8c3838065009a012c00d804900ce01a4605832101221bf481383bd0d021a241bd81730aea226c0b385b905fe06ec24a426182aa001c044837704ae41fc43880b506821a5430e80910dfa31141bd854104dd02460448377207a1c1c1a0809111d2269445f93ab2535001e1a08007016a06c62f294372406197434a40b581120ddc0aa80b503620ebc45c41b1811205542a180b586ee2614464834b227217c483f89b110e240f44d481c9136e0cec485400784c20da4902808906ee055402381b1069a152446b83c508562b540588333016a11340034261a40a228a12bc32d227222aa0b3c91911b643144a9408981120ec2048c04d009619842db4089811202440b3834100c601a424f83130c8a1c7c13041678e5a0d0432b86670096011c140828904ae0e0c0b3428992ba012c023804900ce1b3c26e83bb0e3e0c0c87f428180ca4a12130c04b008e019c12b826104024fa20b3c8a3113a21ec444828910fd02461d8834100c60134023806906a20ab485884d5012212840b383391309059e4ae806500c6012c024806700d21ab42f2908f0502147c19086810d120bfc44c8279096a0d6a048c04d008e0ab426a864506a22574377834100ca018c00b806700d2124445186ad0bca18742948091021e0aa41b3816702fd0ab61a888a30682018c034849f0c72126c4ae86ef00ce197c18783970bb60dec3a482ad0a8902261c080890aae106a1fec5e1120d0f162a1854712610eee02680490d1e18321d8c06500c6019c03488a686ff22ac13488ec849f15c481d856e8393013402586372729045e4ab9181272612bc81d86d30c82518408b84710392109208bc4af0d26460481d86d30c8251841d8865b0cca093c1dd81170849093e127837e876350d48c041b983723cac2bc8e98872f1c8c340908e86b7175478586051ea10d4e0e185a504fd0c4e023804d0626304c34a43338de2107431382d3285d0cbe3108277044e065c11942cd87b609fa035d143277a100c058920d170201aa164c41908b10666316861104d207f4387834b033220c420742a980ea3c0c811866c84a7277450d8a17138a28541868740846f06040c280df0321088619784eb22b5079e07d914683270ff4278417b81e604949c6867682f30fa444240b385824952056c0ad1c5202cc2628f2c815b02b474e8149032602b474e81691cea02cc79686791cb211f42c086850a26167479740b3815a3a740a88f0302f202b474e80b302f63ca42bb8f2f0866079c27182211bfe1b6c8ef4221815a4c1c74e41e7815a3a740bc8fc91fa905e678781791e2e02b474e81510cf239640f38e290552195458986070ee2234c777875d04423ca411b88c11bb108de9a882531bfd08860568f031d39079e0568e9d0cb23c3c0f386791cb204c40bd81511aa205d40b48dd91cea020c11085230a6e3cbc28b84cb022a1de485385fb014637fc34188b6844302b474e81751bb205a473a80830cb219e472c813102a21e1c0ab84cb0f1208543ae8f21262a064a0f3c0ad1d3a05ec20484050cb23ca479084c91c5205d40b481e71bb105e60bd80ad1d3a05440bc8f031bb219640b68f2903cf39d429a865282f702b474e815102f6064e7818f2882f722440568e9d02a219e472c817b1e1e064c78b822101be05d471482a91626181c4f382d51dde0b2430482cd1fa6079c805868f0bbe16ca110cf1708fa02b474e8dd90866289c2ee9027046e299c4e6835b06a6279c50984cf02d2440a0c9c47d015a3a7432c816d02f239d46ec86530866148451383b11152180a0bdc0ad1d3a054497b8fd48167376406f8fd4815b02b43d58c44815b20447968409188a15e47978d510d0637fc0568dd9044202b46ec88111e5a10ac21a94971e4102b60568e7502de064a056c47902aa20447968445031235440568dd902fe1a5c72c80f10d22020c97d84350eae49bc3c19352815b204479680ad0d5a17940bd949711024fe400e92f9016505ee813817b0327311444083970f5502b624e8dff010a03f423c815510223cb42228603011e17d42908ec1015a12cc25893f3162a00a472c819301e20ccc25d8633089a1e243c293050f1a3c8c0c783c50a86) (ReplayFast.packedGroup 6 0x25464b412f80a232d40a384c9262e35ca051c0a319ee0bd46b782eb1aa6014465a812f026313246b9412f880a046c095c38d1a7d046e0f48048817f13a46bb8045001a01541f6933c81470bd46b782eb071e354a02ec0d301a235ec69f81e9021d016e63081d703ba34ac68882f305ee0b3202ac5910b1e132c2748d7707da0f32029c1d503b234fc05d8d8480a3318434b400d8b26163c02d800d19ee04d409d812f196a354c667805105aa0bac8068d2b23ce0172028c00d19ee04bc6678135196a04ec6a9813d1afe04ac630817a801b003402881e7199e04b40b48cb480a300340288d53026e04c465a8bf1199d01466728051196a04b466781391afe0034630805303860882029c00d06310146006805500a601442c9859102ea31dc0418bf1199e04cc0788d7f0e721d5c97d81a71ae501762c9858d0145003602a805b0b26163c16a800d1afe04e4099813f196a333c6a9816901e60bac1768ce51a5606fc3d190a700b9028e15282c1017d0176630817518ee020c05192fb085610cc6b98d7b0ad60ada006c05d199e04b465a82d500aa014c02885930b2205a40ba8ce518ee03c40418739001a1d5c3be92fb023635cc265821482bf020c0adc17518ed04a604280fb82d2339205fc1ab1a21017616a805300a2016c2c985910b1e02fc64b805d01d603ec0798ce5196a021409b873d1aa61e8c17581bf1a55017616a805d00b604ac63085930b22163c921844b2002132c2708d7707260f343f887a7037e04a205fc05d00b604ac63085910b1e036405f92430896400426584e11aee0e4c1e687f10f4e02c4094cd2b05d6354c8068137196902fe02e805b0256164c2c8858f004a007408f80f3017e32d422681371aa60bac1768d2b037a1ea43f983cb1aee0ffc1b1855a8163164c2c781bc815f056c44540ab8966006204ec37703fa0d2c14f408d8c16125a03fc9f1034a276203ec44909e6082c8c8863d06fa107c0ae83ab003101b631785e680d7153c622404ba632500c88d40398e5a0872010c37714350006312920300024dac010400186de008462280010d5a4fec3438039009601ac580847316160c3403685410b9219d4428882712aa2882036c541145101ae325821d08d5012e1b793fb0d0e0084000864b0c4a1bb4058806b285e52741d2807d036620b40c186cb030900e61b793fb0d0e00840e080010c961894376804b007201aca4e83a50bc608043238383200a4f9a025cc450a82277a010c0010c962f92000cc45049a18f4000824d16b2000404e824d0c4a1bb4396802104fa19c40258475038a089a025c72d04fa01b43384021849a0004025802080f70c940d4406d8dda166a025d4cb0e5a0dbc31286ed040209dc119867108860cbc137402196360932000c09d049a0dbc31281970cc6000427f915f2726051c36b815300960084036404b84060a6c91c8232804302ac05884ff0dae457c025802100f61a2489e407b86de1894376827f05fe12e409487d5240e0eca010c6d700fe0bfc0948f9f090d0006902824d032e1cb404e802100020dbc0af808d161e01d41b780af03224fec03d868912b5057e36b836f27f61a245d683608003198c330872d050649cc93a808900020dbc312820104664fec17883db049e0b12000c36f0c4a44f4340868703020bc404682c502be000427e83d703910086126836f12b209340cb866306de00840a18191015e08041d040218dda189480681b100420dbc0c041b1a1ba02720cbc24d06de14a204ec1df0e0e09341b786250dda18f410086af161e065c150920503620a0404e802902d60cbc9fd808d04a211a45c1428186de09dc31e86af240e16b458741b184ee18f43579207036217ba0cbc36f04ee18f43579207040218941c290571fea065c137d2b52279077e12681df2732048c25541df849a4e64255920503be11ac5049205056109865a882b1185d02d635d80b52315095e36b8392849b2f941b7824d270e1a1ca1b853514ae01ae580806a849b1504516407d80fa4834163424ba0d60a0c74c423b8aa62e948d49072823304bc5fc8118822f0f6408b4237828e043a103c4ff05e10816396884e800f001c1a941df800e08120e4c007040d06ee003854c829f001c0a7408d800e02320d8c00706c9068600382ce8333001c5474021800e00820bfc00710890276003809c82cf001c245410f800e14e205dc0070829024600381a08113001c17d407f800e0a72034c0070b69019e00385a880cb001c2cf4063800e08ea02cc0070b2d01360038af68097001c2c54049800e1622014c0070849006e0038ffc8033001c0144017800e01fa00ac015106a192200ac5eb1c99004e20e8292800f004c00c800700ca005c00d806900b2043c00a88d1009223e45ec8367115e0ef41aa851f0005012602c88d1011243144834015802a0224009870700920c8c1c24049802e019400c8059021e001c02488d506ce08da024c01300ce019400c8059062e005c087801b00d20c1c1de867c802b001c00c913110fe012400c800700ca016400b810f002a0dbc11b401581120cec46280890e0e0d04863834b130641fc314863110e241742a4801506620efc44b40498032001c89880590026022446888f9218a0ff2023c62303310056031806924a251e424d4013988a001c00c806506823c0c02383370112)))) (q (q (q (ReplayFast.packedGroup 6 0x19cc0a78c031a56354c36a8d10803b003c66780410b2616440ba816918ee339404180f10e71003e021805b0262010c5f8800f1af600c469f858f0b1a01340a1919b228e00fc3fc879d003a36140f183f70c9a174200ec01d0046009465a8c61010e354c0bf81e1023e46bc688403f808601348a3801d004600948cd8143007e33945f88cb518c21dc402a8d85010e354c0bf91af25ae3442043c4af063a021c15a86d327090156021804d23362fc465a802f006234fc0078d7b01aa078c05f803a809b00fc672804317e232d40188d3f19ee01343b882bb07320a9418c8d52809b003c6bd80430b221f94026915b0516132c2748d83089e35da01fc04317e232d4963803b898a35fa007c043007635fc0078cf703ce1d645f8802526760612007c03b1afe100c007851d007635fc27385791b05003e0188d3f01a200ec6bf81470086003463085930b1a003c65a80f310864e34270817b201a354c15284f103c2063c3c98d10801f04146bb8045006234fc068803b1afe051c021800d005e063c3c587eb0f424bac6c1800f024a1cbc01f802519ca4cec0418c76801f051c2c8858f099601541e683d11b0a017c22a80b1192e34ac0f6800e820b00ec6bf814709d2216202bc5910b1e0fac08240498752117421d93230b5e067422b82928077010c5f881b08063010c01884030076354c0248cf70286169c02c81d103de361468880571afe022c4108799023e016e5f88cb480af016c9ce4049806200ec6a980430092210c65a811b1afe08dc11581d103de339402b8d108237010c024884303610126018803b1aa6100c02d8d7f0b06012202dc0e9028e08dc02c880303a207bc6c28d2b023a344201dc1f50075012628180310806012426580e9001a05040cc8059002e200c6a98d8503a207bc6958d11023a35fc028c6d907f209b40454031806201360218bf1009306c46bf403f8b26164409280eb0e725152018c04919ee01446a98d7b028e10140188d8503ee1cec0268c9701c231dc28d85910996139c2748d831aee114c3b5844e8063051c0698043001a164c2c881e507ee00c468881ef002e1adc0708c9718ee00fc01687b3010202fc39c80eb024900c60f28043006202fc115884319ca32d402bc057023d01260288d530086163c2c6805b1afe101405d80490236361430c81ef1a56344408e8843196a0aac4e4411d8062163c2c68055017e09743f8405b81ca050c0288d531af6164c2c7805b1006005c69581d103ee361404591fd103d016e1fa8143008616442c7840707f636146bb808b263a207a028c2e7008700340288d7f00b634ac08e8145027e35cc02181d103b207546c28d3f009a016407280db01c235ec67b8c9718ee161c30d4043825632d4017813f1ae604740a2805b1a56010c0288d7f05aa00342c985910b1e06fc3d487a10f4e1fcc0c981f1032e34fc01d8d7b07ea1ecc3a68c77018203243bf8c97268635da01dc40301d200ea0cbc11d032607c416a85930b1e016c69581bf0f4204ac65a802f027e35cc1748d6f008601446bf800d271235ec20185a7072233da0c9c2d50b26163c02d8d2b037e1e8c3cc813f1ae604740a280511afe163468882550426064c1fa83f91af6361402c81f91a7e1d4c10b8c7680131e64853858d26ee4c6463b842b0011064e16a85930b1e016c69581bf0f461e642c68d1104aa0474172812b05a21ea441287a7196a00bc09f8d73028a010c006874d0182059c6c285d104d651fc69f412b823a016c69582d50b26163c2c680f3201a172c1528d1103a647a208ec0511afe047465a812b098e35ca095cd5300b634ac0eb82d50b26163c0df87a30f32047465a811f1a220a440288d7f0f5220940458d85080e46bc01383bc823f164c2c682ab035504760288d7f1aa60b542c9858f00b634ac0eb81bf0f5220940458d8518c204fc6b9900d01ff101c165819303e64ca2045c58f0b1a1b640f283f90ba5016e17a8d6f05d6354c0288d7f05aa00342c7858d00b6361436c81e507f2174c41288090f920c441c7838d054a33dc69f900d028603940f48cb5002e0aac6888ff9044a31dc2638d7307f6100c6bb8d7b008a088a02dc2f51ade0bac6a9812b01fe047c08e80591af6016c27784ad1aee065c06480cf192e022c63b405b80a235fc07f811d00b235ec1fa84cb00b607b417a8d6f05d6354c17b82f318c2164c2c8858f0b1a095c13f900d07b632d468882ab03561e5c3f583cd1aee0e3c2ac80e519ed03fe17b80511afe318407f8393201a06c62628cb481ff0bdc1798c610d0e03fc0d881971aee10041ef41b185ee31840d88d7b01a6119c67b41b183da102c2d38cf7018a091464b419780a235fc1f5804500b60bac6a9800d18c2164c2c681971ae6087c1658d11201a00c465a874b055620320cbc0511afe0fac02282d5001a16442c78033257201843e387f3079a141c2638311057a32d202dc2eb1aa6318402d81dd03c203fc6888d3f043e35cc09fc0510147130c6bf4051828e0144051813f1a560bac6a9829103ca07740f08d851a2234fc20686b304ea495209fc0a318c2075c0e981d9027e354c6888d850dae1384274840d039504fe0eb81d9025f354c9908d8481470b542c9858f014634ac0df87a90fe631842c8812f0996139c27480551b0635dc6c2844f07a210346bd844d08aa) (ReplayFast.packedGroup 6 0x31dc02192f11b06009c98284cb23c210ac006403f803a31dc02180311ae6009c63080cb019a030c8f08cf71a7e325c21b88c304820d0a006c009196a003c667800d108e03dc3bc8107214e33dc989936719c9009e0078ccf001232d4076801b00860104226845f192e030c0408054803b010c01893a11ae50026004814d250a010a004cd7f003a002463b401d809a010c0188d73001e333c9bb817502de35dc67b8ce507d6026401f4009808600c46b9809f0012344400e81f10091007604f80091a22015c0188d73001e333c63085930b1e354c02d801d1b0a4ba401383ad07520ae455a84b91aee09fc07f83eb007e14ac3f88d2b0f4e2fea00ec04d00360034028808b0b06207c00e8cf680b7006c0188d73001e333c02085930b22009407580f525d233946c2808305c2022a02bc043006235cc63081d10092354c0f281e103ae361469f8d2b00a74ba4012821e8093052c2e580f5263e060a004c0311ae6010c201800903b6077469f8d5301d20662004c0090b0633dc0b4805319c90026026800d001236141fc80511aa6012440280a88093006c0188d730086100c0078ccf008200343a886510182066469f40098036010c0188d73001e333c02085930b22163c0048d53009233dc073814902d2149c6728d2b01e2020ca2786d48093013400d8043006235cc0078ccf0082003463080cb00ae04646bb82d505b601246954009809a006c0188d730086100c0078ccf008200340a5814f0112016467b80c11a7e015c0c78d7700121e32029c04d0036003c66780410b2616440788083108101362658043006235cc0078ccf09a2134c6c1845b1aed006e0188d73008600bc65a802d18ee01346bf80e3087a163c4498403001e333c9bb85330ad6484c6bb801b0dea36142698d530db2258a026c0e3080605342998016808700c46b9800f199e35ec0218d7f080a013467b80d300a600bc0168cb518ee05340b78ce50b0a4cbc985405380a631dc6bd804d19ee034c0188d73008635fc202800f199e0034219888b01ee061c265814d0a35014e6bd804d19ee016c0188d7300ba16140b78cb5001e333c07680d3001a222c3c587910eee1fbc931929d0996014c6bb83a9222e4c64226842b28de4ba46c2405d80b6325c02e8cb5001e333c076804d19ee35ec0218d7f001a222c3c5877700bd01760268cf71af600340b78c77015e4d4202dcd7b001e333c67280f100b6325c042805c80b7013467b800f199e33946bd80d3006235cc00685e90bda016c0418c7700c21e142c2930b11164b2c265878b100e014c6bb92bb222e360c22685230ac2405407c40539af6013467b800d01a600c46b980431afe10140078ccf008205e40e8805301ae34fc0a98249048a0b5a030c04d19ee003c66780f1008635fc3bc805fa4c6132c27f405b801e333c07880410b26164439e878d009a33dc6bd800d111501360188d73008635fc2028d7b001e333c020800d0b2616440a8805b19ca03c40268c77005a033c041873d0e721d5c02f8c9701b2005c0e8874b07d24c4c2d58d7680bf003c66780f100b901360268175196901360218d7f00be00c46b98d7b001e0134667405f82a200c46b98405265d016e0188d73008635fc202805b0996486a02dc00f199e00c46b98169196a35ec026c04d0b6235da026c5910b1e08a2021c04319ee131465a800f199e013407880fa809b010c67b84c5196a016c64b804d00be05a40af8ce4809b003c66784d1009a360a02fc00f199e01042c9859100de1de402f873c80b735ec0218cf7098a32d402d805d00bf00b40ad405d819200c46b9800f199e010400685930b221cf402a8779089a114408a8d770996445a02dc4c5025232d202ac5930b222ffa021c043036101360188d73001e333c26584d3257635da021cd7b0b0e034c1fa80311ae6003c667800d031e1e2c3f5803f1aee4c642158795089a445c265930b01ee010c672403f8b22163c26983cc806300c405140338e7a1d92018c031099232d2018c0310b2216340a6803f1b0a0fcc1dc9285006500fe0a69392806710bc6bd40318fce1f843f487a70ec61dd401883e500be0fc41f783f31afe35ec6c28033196a00fc06e80e3192e0f7463b40338eee00ca01fc00f199e164c2c7814d01121acc6a98bfb1a5500ce0078ccf253a042c16a82a5060e43646a94031806233dc3f08777001e333c2618d7f099232d40a6803301a2034c02e804d1a7e35ec6958ce503761a2c6a94033899232d401987e9098635fc0078ccf0082003403081d1007e34fc0f081db1aa634441609012807f003c6678041001a1fa4019806103a2130c6bf84c9196a05343f1810f1af600fc64b86b7081a36142e38054807f130c6bf84c9196a05343ef875b0fc21fac019805b1aee00fc070821918ed016e2c8858f08a20f2a02ac2451a55014e0f081e3025d0136065804382de31da018c7e1006600c46bf84c7003a32d2018c7e70f4e00c43ef875b0fd21f84019800f199e010400685930b223d546bd90cb0182039406c80df00c234fc64b8c7700a607840ed80a5010234ac6a98d1104261ce405980ed196900fe3f487e7001e333c020800d0b1e16341ff85df03a2018406480d5192e34fc39d880300ca07bc6c28d2b1aa609746884031801e333c2c783f107de0fcc1f38d7f1af636146bb815101ce)) (q (ReplayFast.packedGroup 6 0x1ee401b8b0914dd01862ca89ec80bf29f40288a0280bb3d4c2628e3080b7283430089f680b301645c640138dda188c009405995e62e245c5847700022a72023c327008e08c202bc30b06f2109a02ac3770219014e1aa869e80a301cc50c404d8a920dcc42e404980862d5454040458bae41dc834838120461b82021ca6508e62994021853514b1010e31186ed083a010c00089d504d2011405686fd05a61a044584045883a1bb4311804900861c6c14981fb14ca011451e84830c5e09a480d88330f5a01349c38a6f0386058c4f6404d94ca011451e84830c5e406c41987ad083a1bb4311804900861c6c14981fb068e10c4a1b89ed034a29ba024c045147a299402191531496154424184ff0c9609e47c585111e5600043cf40458086107431186ed14ca3ee48458b010c8a159c27f84b109660a4c9288989039205b44ea82d304d206e2021c64b0e6a17944f693a51506008450d8a6f25b200044ea40418c8e406201fc4a904e500ee1c38f0707160e4478240338e8229b2018c647254d00ae01584fe805f4864846866a805b183c208806c804f154c5254015802a161441c40258702073a011c6ef0979007616c862a802f27ac50c89d3055e29b2007ca1300d615545088fb9141900364ee835706aa002e00089c48007000c7b7800b0085000e0058e390006101400e400388ca00347b580031cc6002c71c80ed025a3ad4445878b0f1a1ddc3b788470216132c8868030801b00340058f5503010036007816b1bc6003427f84cb0006398c0058e3901da04b400b842b022a1de4853934f1c0a430456a8602802f0bbc97a400f89fe132c0058e391d6a003c00b8de3087a00762648f64802f10ac0018e63001638e4076812d022a1ddc3c58779214e4d3c00b400f89fe132c0018e63001638e4076812d022a1ddc3c5877d0ed23ad40068409001e378c1ee80179c0a43040838f70801f0bbc704400da04e4be4294887c8017002c00e80031cc603c4006802700463dac00b80031cc608547b7806f0ebe170422d8f66801b008c7b58017001600349ce8f6e801b1de43c2800f1c0a00340018e6301e2008c7b5800b1b16100c0ba8de30106055c29186831ee1003e0058b210186003a011c0230006398c0128e7701e2005c0058175042a378c7b28083262a1d5c3c193531889008e0118f6f07ea378c067843308fa12040128e7726261d843fd8489089a000c731875b0ef603c400b875f1ece445c0064017802e009e7b2802709863dba013c02700ee002c0a48190804f11940054017834e002c0078003002e3dc47b784cb0016398c0b4864f1ced00960b4800a803b05a473b40178046378c01680031cc63dbc09984cb0016052402081691cee03c4622850b0902039c2018017003a074414b873e804705d4005400d89863d92005c00b1ede204475a400b988a053475a85850019000e0058eb50006026c7b8400da50a3daa005c00d0016000c7b78f6b1ee215ec622400f82ea378a006c0031ee231142bb8f551ed5000e00780031e7a00bc73b804d09ce08b49698e39026e424c7b3804525d63dac00680231182378a006cf3d03ae07840f281dd004e3bec78b8f731dce00347b2402381721c4c7b24003801e050c6c5802300063bea011c26703861a0417581eb079e049c18e8023201d000e0128e05005e39dc042800f007e03f46c582670386050c01d80b70ece000c16a828b17e20c747b78e391ee604e41fc85f880070094702802f1cee0214007803f016e1d9c3d28d8b04ce050c0198de302ea38e40018f73098a491c7b784f51ecd00fe06390631e2d000e06f81f902ce018c001403b801e362c13381c3028607649808f728067070c05083dd04261d9c3d284fb24963b9a017c00f25c205a402440258fee003e75a800f2666160c7b7400f805e3d9c27a8eb50066003c5f38e77005e3d9c7b7813d045e11b48ec817c801f00bc7b38033004a003c95d880f2929003e0178f67004a3dbc0078eb5006600ec07e880f007d009675a8f3d027600bc7b3803325c239dc11783ff258a0094969402f805e3cf402692e11cee014471c8eb5026a051c01d8dcb031e43443c5878f0ec613dc9758f731ed610340f992e7002e0e6470280db1e2d00be02692e11cee014471c8eb5026a00bc019803b031e1e2c3c8876325d64c847b58f7325ce0f2405381e31c0a3bec1228f1680a300cc407404d8066203c024cf6f0087131471c403fa92a00fc013cf3d03ba009a01fcf6f1c7200bc75a813d266d009e0138ee6806700cc71c84e7098a3dba01dc0d3019603147b58de320b23812019c14101e613b46c5812104ae4032007c3f5001e47bc7b540319cc63ad479e813b060e044a013cf3d1b16075c0f081e51df63c5c0298f72803b362c06780c31ed61a0c702401b8122137c1d28ca4801f0fac1f88f6707523d92006c3b50176525405d8f6f01ca052407980f5180601647318e771ece3dac12284d304723812004c009196a00ec006801b192e00c46b980430806318404a400d8086006c64b800d1aee003c6678009196a16442c7844d08c6360c26b83d10fe61e04423401b8b22164c0078ccf001232d4076801b0082007463b80810065003600e8c77001e333c0048cb501da006c0188d730082164c2c883a9004e4c14265800d192e0204850400d807e00c46b983a9003a) (ReplayFast.packedGroup 6 0x541b992a70e561ca44be868d0e5a14b41f1816d040e311200acf9b06ce004c1b69286801f3ee400d8123002a003c27c8c4500422bc4a1b854114450086396807113ba286c50c94370d7e06a42468a14801f0054091801b13ba00547dc8c45024650dc2a0800e802b00540108c45286e00042a089c68043005400d8001138100560008fb90036108c1a580150ace13e4580908b188a13fc297869b06e6055489c8fc30fae00841b6855d031201d42868169073a0c1414a40218e5a157c03040158846008430e9203002a0682010cfb900360084023861313e1008600d861313d5006e00d800d14fa008439684f8804300841a384230036003453e861d0dda18ec14981fb1f72048c1528015002e51e42a48a1b050e0cac83f8871047e2a0a010c01b001a29f430e82a5084614a4382872d0d0e0054298401b801a010a00ac123002a005e9438013801a004a00acc451f72048c0008015001a005c541800d02aa3ee40918a4b004e0d54362871110d63ecc87d8a1a802f2b0c57081cd154100560aa8c451f72184c0918001138227b44f880150aa6278a00ad18b10d63ecc89c89dc80270084541400f84622de2006cc45000b0034007830d054a0054325801700362c2c2a08535000a004ca1a83b703223a9430a85791e923d3c2b38246802700047a885c9105e273c514863f065209a4009823d1e15006e00b80150c960034000800f061a0a948a8802b09fe457c1e9803b036e1c7c463917f072a006c371857f1031006e015864b08fa4a146b681ff029a045c4e88269054d005e00a864b001a003c18682a5031a006c58585351ea6001427f8d6d09ca2d5a00ac00d001e0c34152801516163d4c27f892f0a6a001200ac017002a0034000800f061a1cb44e98b0b06aa008c79c83670df6150429a864700a228b452b8a0300d20e0c0b6850080471cb44e9830d09fe35b42b48117006629d200bc015001a0004007830d00361cb44e98b0b06aa005c8a884ff00461f0c751871f0545008e39685770b0a14d4753856514ad005e3968f391e921bec2a085350c2a191c5168a5702da01a200ac00d0002003c186801700361cb42eb83d32046005200dcb5b1e9a16048a88f52802f098c0068001001e0c3415286ed0036005c30e872d0c720c3c32f86810d120dcc12187030e460d1c1b38b0b21720e6c7a982530fb64ccc54c880b05fe0c244e1401784c641dc42680170c460b2200ac61505ba3a8a006c00f054a0c641028015054a442c00783190da20b54141927524e6000418686ed20d6003486e8025005202b437c86fb0786099c3418fe3093e13542268569004609e4739824b1cae37f4171818b04bd00a6152800f061a000400a800d004a442c14183190706213c3238b0b0df614d4014825b07223b1481b856700f20d140344029854a49d493986ed0d063f8c24f84d500090096835910b050649d493980030e3e00a4585802507223d6a014cf131d2209e42c38569264900361528319001e0d1c1a4800d024608742ff4015854a1aa4007c00f002a002c000835513b1005600a82a506ce2c2c0149151061a0a0c79c402996160a941868024802b000400582a5001e0cd4014802f006a442c5858ed10e6a14d42a08a5d1466123c2b680151d0d00d6152800b143e01cc504800f13b202f41b98335005200bc9ff8eab0e6a1bec31e8b0b0a6a15047528a5d146613fc8af8ad5091e004c03481af266605cc46c82f9047a3a3a017d3ff050605b40bb915100ba14d42a087350df62974519863d00d100a69ff8b0b004a0a0c8a88f38804b3a7c8858eb08033130410483aa801714d4007821100161aec00c8213061a0a9450a8253034a3f442dd920906320e149538edf1d4201d40db4019854a048c002400b801e084400580010049003e000800f00322714012c1230b4100660128377033e15f400c400f804a003c1868355005214d435d830d218a19ec508884910aa3e9c3fe874705fa0c5450689f31f72283c2a98fc720e6013a014c6bb0246437429a867b0b325012007c00f004b00044ec82a514e6124c50f812303820012007c2a5004a01ac2be8553033e0014091800f141d00961c88019861a02d200ac07f14e5001601a8005171a2e2400a8b8f061a0164000861d0e5a18e454e802f034a3b8c585910b1dd500565c3830d0d76000454e80530e823f4450b85bb241213340b88b33006e1ed43dc87bd1f4e1f6c42a8b95073a15f47d54005800200144e5801518360c3435d867b109243747d384d9172a2d2a00ac00514b20d5418686bb0cf61d0442587b7012e0992002cc4521ba015413083810632173c1b380010dda215c10788290e2e1c6c002803b0bae4db487e820b02c20574836868900324e1c0229077090a10840148293004a091416193d1007a005491589ff140616f41c4402586d60f54012400586ce20a438d87170002083c0da88570632062403a8afd26da43f4105804102c20574002869b04b24d9c86085cd020200a400c8faf00960eca02ac26106ce412a01ac06514a603bc2dd803500de48240368c2300aa30ba037c34f050e173c5a7803724d2431a036c5bb040a48240d18c22806b019452980ef0b76124c0d2861706464eac23b821b0b7e08441ba826300da00d45a69209184101b6613846e80cb00044e54063896a018489082870f9e))) (q (q (ReplayFast.packedGroup 5 0xf63478165281900ee01c86cf00761c6401e90f90a12008a01ec0390d1a15442a5802712da008201dc02310ba00e4366801b0042163c37484a9046a457400b40398d9e1a3ca068165007214f452140398d9e00a2003c6f10156001a000c001056500de0008356806b0004301403380020562018c001011d00be0008aec805b0004870402b80021cda014c0011499009e0008a3e804b0004503402380022a02010c00114b5007e0008a1c8037000453c401980020dc200bc00113dd00560008a30802700044eb400f800229c2006c00114fd001650b85d91401000e5428001988a14d40018001000a272a001cc450a6a000c0079437000a00344f24003988a070400b801506da00143098013000a0d2c0018039088d00560e08015002f00144f28005001a296200acae50fb9004e19e8b72801f001452c400b8d6212fa002c005188a004c007800b0002048c00a89e110ea21cc4e089dd002e27ac396884f00c1005e0fe834b0dd618bc241826920361844419883b1f661eb418d874722720cac9ef84110826105c1cf828f051a51d40884015800a3114009800f0386179490194370b860c3c2fb849900f200545c9914f04f20f047ba8f7d0e3e132429781691c790056103871f09fe096a005c005001a007c15280130002048c4ea885b1436197c1c18062800b311400a836d00162a0c00289f08017003c00a836d0016048c0008c4500261554821886b1f66005c4e089dd013a44e44ef8155096d005e00689d52242286a005cc45148228f400589e0802b048c0008013001e184c00a85490ae6005c4ec8a1f14e62a0c9d589f0802f048c0008c450026003c00b800d147a275416f8a1a802f27044ee89e113da027417e89df10d6146476040158c26048c0008c45001e262400a8017001627044ee89e1013a277a00bca3d13aa28bc04e8a1a802b150451940138026006c00c8016802700542b2801306e6003c1b6865f188a007c00289eb13c6278408489e8803f010c53e401b86ce004e00981c3270e005400781232406184c2e1861d00360c7c0818bb909fe126403c82791ed239e403d8f7c8037048c000800f00f2168c00d833d1415006e375837503fa280c4ff8a0513ee00b44fa4019802a003c2b98195254d004e00a8373001e31140918013250e27844f4856510ae278c4f5810913d9004e00683730026010c42b8a7c802b005400d86430c3a0dcc0918067254e007c31e8018803700541b9800f0246006c95380671302007c0e382090be64f9a00dc01506e6311400789890932000483d898b09fe0bc403a936715fa09c200ac367003600541b992a700621b9200dc3670bfa) (ReplayFast.packedGroup 4 0xaa018c003004a003c02b80228057000c1bc89bf0e8a18d4013802b084600b2002c07d000900be325803280571104002401d8c420012006c61f0009002e2c6800a800b09ec0064003800a000a004c27b0025001e049801a800b001c01580070c8e000400e8381188a00144c3802e800f00d40038c450c7200242e28019a27e150400a4009800e002429280288013001c0118b0b0d4a00948b588490996129427f833f00460094360830b002e0c6414287ba800f311401d80290c7200c41d1802300021b44004831f09620824106800680131a9435f84a5003e1bac00b8037050e3eb4425883f08520064004403b835a0002013cc450a86009a015c02b109d00e635185bf047500be29a8020800b00ac84187250d9e0074017827900be001415f805b00021b24024402f8e521c94367801d2106311413c8005057e016c27f83c71f0e0f8490e8f8f177e11fc2b1401d988a0074017803b0a0a00e201dc6d113861b4435c8025140a1a841ac886110161b7c8ae84b4805f00bc00e80390da21a3c8c3819b0e421c6401d8f950a9627ea01dc6d10d9e19a2017c6cf09fd00762a1803b0e421b44367868f003a14548c7401d808200f401d87170e4200e436886cd0d1e00747e9835f005e35ac6b380230042142401f801680831b4434791350631)) (q (ReplayFast.packedGroup 3 0x7040104007801e003400080070006008c35d81950cde005a007c00702aa0cf400a81c11d820082006c0070002000c31a8631004e411400d400980120052003c00710da202c01480230002519400d8c450006008c01c800e8017000414c886d1016000c01186bb005e2b2400b835d0015001e00180010032007c0069073000d006600680031732008a006c0030052154c6224005801a0b24002400b811a003a004c53b004100060188001004a0024006802b10da202c6228b530045002600a8001001214ec8b88020801300c40078001004a005c00484a3094e008400c8c448013000c36386e70a7e002c4358009003a) (q (ReplayFast.packedGroup 1 0x16001800d00461aec000870d005a013480e40018002001c00f800b09b60014004400b8002001c00f886f104e000c049802f001600440094007800e) (ReplayFast.packedGroup 0 0x27b0006008c35d800d000240740028377003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29429 : (runProg 6 (evenMask 217) (s29429,get4 s29429 0) p29429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 43] [60] 0 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h64 h78 h79 h87 h96 h106 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29429 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4961 u15 15) u79 79),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1854 68),(R Z5800 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R Z6991 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4076 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1234 u96 96),(R (R (R Z5054 u15 15) u79 79) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2033,Z6006,Z2033,Z2033⟩,⟨(R u121 Z2930 121),(R Z7397 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4346 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5364,Z1392,Z1392⟩,⟨Z2241,Z6326,Z2241,Z2241⟩,⟨(R Z3207 u110 110),(R Z7626 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4666 u112 112),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u87 Z1594 87),Z5551,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u46 Z2465 46),Z6550,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3430,Z7810,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,(R (R Z4991 u15 15) u79 79),Z1104,Z1104⟩,⟨(R u117 Z1909 117),Z5828,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2783 117),Z7083,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4114 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5112 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u112 112),Z6094,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2947 57),Z7435,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4406,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5401 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2295,Z6390,Z2295,Z2295⟩,⟨Z3256,(R Z7666 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z859,(R Z4692 u114 114),Z859,Z859⟩,⟨(R (R u32 Z1631 32) u64 64),Z5586,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2582,Z6610,Z2582,Z2582⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1158 87),(R (R Z5011 u15 15) u79 79),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z1971 u110 110),(R Z5848 u112 112),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2844 117),Z7164,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,Z4174,Z334,Z334⟩,⟨Z1328,Z5161,Z1328,Z1328⟩,⟨(R u42 Z2145 42),Z6158,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3003 57),(R Z7467 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4504 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,Z5453,Z1497,Z1497⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6454,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨Z3325,Z7700,Z3325,Z3325⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z4905 u15 15) u79 79),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5691 u112 112),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2671,Z6682,Z2671,Z2671⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1181 87),(R (R (R Z5037 u15 15) u79 79) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2011,Z5914,Z2011,Z2011⟩,⟨Z2902,Z7248,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z372 68),Z4284,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,(R Z5191 u124 124),Z1364,Z1364⟩,⟨Z2219,Z6234,Z2219,Z2219⟩,⟨(R Z3077 u64 64),Z7514,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4602,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1533,(R Z5498 u114 114),Z1533,Z1533⟩,⟨(R Z2425 u15 15),Z6514,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3380,Z7743,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4941 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,Z5728,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z6839,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4965 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1862 68),Z5812,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R Z7015 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4088 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1248 57),Z5076,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z6030,Z2052,Z2052⟩,⟨(R u121 Z2934 121),Z7412,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4362,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1398,Z5382,Z1398,Z1398⟩,⟨Z2248,(R Z6346 u64 64),Z2248,Z2248⟩,⟨Z3230,Z7637,Z3230,Z3230⟩⟩,⟨⟨Z758,(R Z4670 u112 112),Z758,Z758⟩,⟨(R u32 Z1608 32),(R Z5560 u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2479 u64 64),(R Z6566 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3446,(R Z7831 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1116,Z1116⟩,⟨(R u117 Z1917 117),Z5833,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z7117 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z254 u14 14),Z4126,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1300,(R Z5131 u112 112),Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z6106,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),Z7442,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4416,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1464,Z5411,Z1464,Z1464⟩,⟨Z2336,Z6406,Z2336,Z2336⟩,⟨Z3261,(R Z7677 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z887,Z4704,Z887,Z887⟩,⟨(R u65 Z1689 65),(R Z5673 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6630,Z2634,Z2634⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1163 87),(R (R Z5024 u15 15) u79 79),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z1975 u110 110),(R (R Z5854 u114 114) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7189,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4184,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,(R Z5166 u114 114),Z1335,Z1335⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6182,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u57 Z3013 57),Z7477,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4512,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1501 32),(R Z5481 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2401,Z6474,Z2401,Z2401⟩,⟨Z3341,Z7718,Z3341,Z3341⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z4912 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1787,(R Z5697 u114 114),Z1787,Z1787⟩,⟨Z2677,Z6702,Z2677,Z2677⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1197 32),(R (R (R Z5041 u15 15) u79 79) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2016,Z5962,Z2016,Z2016⟩,⟨Z2906,Z7273,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z379 68),Z4296,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1373,(R Z5320 u112 112),Z1373,Z1373⟩,⟨Z2224,Z6266,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7547,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4621 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1543 78),Z5502,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2444,(R Z6530 u64 64),Z2444,Z2444⟩,⟨Z3386,Z7754,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5736 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R Z6873 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R (R Z4971 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5818 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z7030 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4096 u15 15) u79 79) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1265 121),(R Z5082 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2059,Z6050,Z2059,Z2059⟩,⟨(R u121 Z2939 121),Z7424,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,Z4367,Z493,Z493⟩,⟨Z1418,(R Z5390 u112 112),Z1418,Z1418⟩,⟨(R u42 Z2258 42),Z6361,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3234 u64 64),Z7646,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4676 u114 114),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1614 32),(R (R Z5566 u112 112) u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6578,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,Z7840,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3826,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1123,(R (R Z5000 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1937,Z5837,Z1937,Z1937⟩,⟨(R u53 Z2817 53),(R Z7127 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4134,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1311,Z5139,Z1311,Z1311⟩,⟨(R u121 Z2126 121),Z6122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z7448,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4488 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,Z5417,Z1472,Z1472⟩,⟨(R Z2346 u110 110),Z6418,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7687 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z913 u114 114),Z4716,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1700 65),(R Z5681 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6646,Z2659,Z2659⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3862,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1169 87),(R (R (R Z5029 u15 15) u79 79) u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1984,(R (R Z5861 u114 114) u124 124),Z1984,Z1984⟩,⟨(R Z2881 u64 64),Z7217,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4256,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,(R Z5173 u112 112),Z1339,Z1339⟩,⟨Z2196,Z6194,Z2196,Z2196⟩,⟨(R u121 Z3038 121),(R Z7482 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4536,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,Z5487,Z1507,Z1507⟩,⟨Z2406,(R Z6492 u64 64),Z2406,Z2406⟩,⟨Z3355,Z7725,Z3355,Z3355⟩⟩,⟨⟨Z970,(R (R Z4916 u15 15) u79 79),Z970,Z970⟩,⟨Z1791,(R Z5706 u124 124),Z1791,Z1791⟩,⟨Z2689,Z6782,Z2689,Z2689⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3886,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1205 u23 23),(R (R (R Z5045 u15 15) u79 79) u114 114),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2024,Z5978,Z2024,Z2024⟩,⟨Z2910,(R Z7292 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z398 1),Z4306,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z5331,Z1379,Z1379⟩,⟨Z2233,Z6298,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7578,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4646,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1548 u96 96),Z5508,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6534,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3417,(R Z7767 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5748,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z6900 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R Z4975 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u117 Z1900 117),(R Z5823 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),Z7071,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4108 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1274 121),(R Z5095 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u112 112),Z6070,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2943 121),Z7429,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4380,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5396,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6374,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3244,Z7654,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z843 65),(R Z4686 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1623 32),(R Z5571 u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6598 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R Z7852 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3830,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1127,(R (R (R Z5005 u15 15) u79 79) u112 112),Z1127,Z1127⟩,⟨Z1954,(R (R Z5842 u112 112) u114 114),Z1954,Z1954⟩,⟨(R u117 Z2834 117),(R Z7136 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4164 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨(R u42 Z2138 42),Z6138,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2999,Z7456,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),Z4496,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,(R Z5447 u112 112),Z1479,Z1479⟩,⟨(R u46 Z2351 46),Z6442,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3317,Z7692,Z3317,Z3317⟩⟩,⟨⟨Z917,(R Z4726 u124 124),Z917,Z917⟩,⟨Z1735,Z5685,Z1735,Z1735⟩,⟨Z2665,Z6666,Z2665,Z2665⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1177 87),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2007,(R Z5867 u124 124),Z2007,Z2007⟩,⟨Z2895,(R Z7237 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z365 68),Z4270,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,(R Z5182 u114 114),Z1347,Z1347⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨Z3072,Z7502,Z3072,Z3072⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4594 u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1515 32),(R Z5492 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2413,Z6497,Z2413,Z2413⟩,⟨Z3373,Z7735,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4920 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z5723,Z1808,Z1808⟩,⟨(R Z2715 u114 114),(R Z6828 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4062 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1215 87),(R (R Z5049 u15 15) u79 79),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2028,Z5990,Z2028,Z2028⟩,⟨(R u57 Z2920 57),Z7383,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4316,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5339,Z1388,Z1388⟩,⟨Z2237,Z6310,Z2237,Z2237⟩,⟨Z3197,Z7595,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z692 78),(R Z4656 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1560 32),Z5531,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2458 46),Z6542,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3424,(R Z7790 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4957 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z5795,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6958 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1056 117),(R (R Z4962 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R Z5801 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z6992,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4078 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1235,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1235,Z1235⟩,⟨Z2038,Z6010,Z2038,Z2038⟩,⟨(R u121 Z2931 121),Z7400,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4350,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5365,Z1393,Z1393⟩,⟨Z2242,Z6330,Z2242,Z2242⟩,⟨(R Z3208 u110 110),(R Z7631 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4667 u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u87 Z1597 87),(R Z5552 u112 112),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u46 Z2467 46),Z6557,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3441,(R Z7817 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z4993 u15 15) u79 79),Z1113,Z1113⟩,⟨(R u117 Z1911 117),(R Z5829 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2787 117),Z7084,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4116 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1282,Z5113,Z1282,Z1282⟩,⟨Z2083,(R Z6098 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2948 57),Z7438,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4408,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,(R Z5402 u112 112),Z1447,Z1447⟩,⟨(R u46 Z2299 46),Z6394,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3258,(R Z7672 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z864,Z4694,Z864,Z864⟩,⟨(R (R u32 Z1632 32) u64 64),Z5655,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2585,Z6618,Z2585,Z2585⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1160 87),(R (R Z5021 u15 15) u79 79),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z1972 u110 110),(R Z5849 u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7165,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4178 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1329,(R Z5162 u124 124),Z1329,Z1329⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6162,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 Z3010 57),(R Z7473 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4506,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,(R Z5474 u112 112),Z1498,Z1498⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6462,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨Z3331,(R Z7704 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u87 Z944 87),(R (R Z4906 u15 15) u79 79),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1765,(R Z5692 u112 112),Z1765,Z1765⟩,⟨Z2672,(R Z6685 u64 64),Z2672,Z2672⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,(R (R (R Z5038 u15 15) u79 79) u112 112),Z1182,Z1182⟩,⟨Z2012,Z5947,Z2012,Z2012⟩,⟨Z2903,(R Z7256 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z373 68),(R Z4288 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1366,Z5192,Z1366,Z1366⟩,⟨Z2220,Z6246,Z2220,Z2220⟩,⟨(R Z3078 u64 64),(R Z7521 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4609 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1534 78),Z5499,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2438,Z6515,Z2438,Z2438⟩,⟨Z3382,Z7746,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4943 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z5730,Z1817,Z1817⟩,⟨(R u53 Z2722 53),(R Z6847 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4967 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1863 68),(R Z5815 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),Z7017,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4090 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1250 57),Z5077,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2053,Z6034,Z2053,Z2053⟩,⟨(R u121 Z2936 121),Z7414,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4364,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1401 32),(R Z5383 u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u42 Z2253 42),Z6350,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3231,Z7638,Z3231,Z3231⟩⟩,⟨⟨(R u32 Z777 32),(R Z4671 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1609 32),Z5562,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2507,(R Z6568 u64 64),Z2507,Z2507⟩,⟨Z3469,Z7834,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨Z1117,(R (R Z4997 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z7118,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4128,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1302,(R Z5132 u114 114),Z1302,Z1302⟩,⟨(R u121 Z2121 121),Z6110,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7443 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z546,Z4418,Z546,Z546⟩,⟨Z1469,Z5414,Z1469,Z1469⟩,⟨(R Z2342 u110 110),Z6409,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3263,Z7679,Z3263,Z3263⟩⟩,⟨⟨Z888,Z4706,Z888,Z888⟩,⟨(R u65 Z1692 65),(R Z5674 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z6633,Z2645,Z2645⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1164 87),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z1976 u110 110),(R Z5855 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2859,Z7191,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),Z4186,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,Z5170,Z1336,Z1336⟩,⟨Z2189,Z6186,Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R Z7478 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4524,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1502 32),(R Z5482 u114 114),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2402,Z6482,Z2402,Z2402⟩,⟨Z3351,Z7720,Z3351,Z3351⟩⟩,⟨⟨Z958,(R (R Z4913 u15 15) u79 79),Z958,Z958⟩,⟨Z1788,(R Z5699 u124 124),Z1788,Z1788⟩,⟨Z2678,(R Z6706 u64 64),Z2678,Z2678⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1198,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1198,Z1198⟩,⟨Z2018,Z5966,Z2018,Z2018⟩,⟨Z2907,(R Z7282 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z387,Z4298,Z387,Z387⟩,⟨Z1375,Z5322,Z1375,Z1375⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7560 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4623 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1544,Z5505,Z1544,Z1544⟩,⟨(R Z2448 u112 112),(R Z6531 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3390,(R Z7758 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4948 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5737 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R Z6877 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R (R Z4972 u15 15) u79 79) u112 112),Z1076,Z1076⟩,⟨(R u53 Z1883 53),(R Z5819 u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2758 53),(R Z7036 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4101 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),Z5084,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2062,Z6054,Z2062,Z2062⟩,⟨(R u121 Z2940 121),Z7425,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4368,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1422,(R Z5391 u114 114),Z1422,Z1422⟩,⟨Z2267,Z6362,Z2267,Z2267⟩,⟨(R Z3235 u64 64),Z7647,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z811,(R Z4678 u114 114),Z811,Z811⟩,⟨(R u32 Z1617 32),(R Z5567 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6581,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3473,(R Z7841 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1124,(R (R Z5001 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u46 Z1939 46),(R (R Z5838 u112 112) u114 114),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2818 53),Z7129,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z277,Z4136,Z277,Z277⟩,⟨Z1312,Z5140,Z1312,Z1312⟩,⟨(R u121 Z2128 121),Z6126,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7450,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4490 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,Z5423,Z1473,Z1473⟩,⟨Z2347,Z6422,Z2347,Z2347⟩,⟨(R (R Z3314 u96 96) u112 112),Z7688,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R Z914 u114 114),Z4720,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1706,Z5682,Z1706,Z1706⟩,⟨Z2660,(R Z6650 u64 64),Z2660,Z2660⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3863,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u87 Z1172 87),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1986,(R Z5862 u114 114),Z1986,Z1986⟩,⟨(R Z2883 u64 64),Z7221,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4258,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,(R Z5174 u112 112),Z1340,Z1340⟩,⟨Z2198,Z6198,Z2198,Z2198⟩,⟨(R u121 Z3039 121),(R Z7487 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4544 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R Z5488 u112 112) u114 114),Z1509,Z1509⟩,⟨Z2407,Z6493,Z2407,Z2407⟩,⟨Z3357,(R Z7726 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4917 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z5707,Z1802,Z1802⟩,⟨Z2690,Z6787,Z2690,Z2690⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4057 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1209 87),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2025,Z5982,Z2025,Z2025⟩,⟨Z2911,Z7338,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z415 65),Z4310,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z5332,Z1381,Z1381⟩,⟨Z2234,Z6302,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7582,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4650 u112 112) u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1553,Z5524,Z1553,Z1553⟩,⟨(R (R Z2452 u79 79) u112 112),Z6537,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3418,(R Z7768 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4952 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5751 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z6916 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1098,Z1098⟩,⟨(R u117 Z1903 117),(R (R Z5825 u114 114) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z7072,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1276 121),Z5101,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2078 u112 112),Z6074,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2944 121),Z7431,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4394 u112 112),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5397 u112 112) u114 114),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6378,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3245,Z7655,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z845 65),(R Z4689 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5576 u114 114),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2576,(R Z6600 u64 64),Z2576,Z2576⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3832,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1128,(R (R Z5008 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1962,(R Z5843 u112 112),Z1962,Z1962⟩,⟨(R u117 Z2835 117),Z7153,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4166 u114 114),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1325,Z5146,Z1325,Z1325⟩,⟨(R u42 Z2140 42),Z6142,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3000 57),Z7462,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4498,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,(R Z5448 u114 114),Z1487,Z1487⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z6446 u64 64),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3318,Z7694,Z3318,Z3318⟩⟩,⟨⟨(R Z938 u23 23),(R Z4728 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1760 u106 106),Z5686,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R Z6670 u64 64),Z2666,Z2666⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1178 87),(R (R Z5034 u15 15) u79 79),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2008,Z5868,Z2008,Z2008⟩,⟨Z2897,Z7238,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z366 68),Z4272,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R Z5184 u124 124),Z1349,Z1349⟩,⟨Z2212,Z6222,Z2212,Z2212⟩,⟨(R Z3073 u64 64),(R Z7511 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4596 u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1518,(R Z5493 u112 112),Z1518,Z1518⟩,⟨Z2415,Z6498,Z2415,Z2415⟩,⟨Z3375,Z7736,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4937 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z5724,Z1813,Z1813⟩,⟨(R (R Z2716 u114 114) u124 124),Z6832,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4064 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1218 87),(R (R Z5050 u15 15) u79 79),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2029,Z5994,Z2029,Z2029⟩,⟨(R u57 Z2922 57),(R Z7387 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5355,Z1389,Z1389⟩,⟨Z2238,Z6314,Z2238,Z2238⟩,⟨Z3199,(R Z7596 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z695 78),(R Z4658 u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1566,Z5534,Z1566,Z1566⟩,⟨Z2459,Z6545,Z2459,Z2459⟩,⟨Z3425,Z7798,Z3425,Z3425⟩⟩,⟨⟨Z1023,(R (R Z4958 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5796 u112 112) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R Z6970 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),(R Z5802 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z7000 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4080 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),(R (R Z5056 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨(R u121 Z2932 121),Z7401,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z436,Z4354,Z436,Z436⟩,⟨Z1394,(R Z5366 u112 112),Z1394,Z1394⟩,⟨(R u42 Z2243 42),Z6338,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3209 u110 110),Z7633,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4668 u112 112),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5556 u124 124),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u46 Z2469 46),Z6561,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3443,(R Z7822 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z4994 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u117 Z1913 117),Z5830,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z7107,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z251,(R (R Z4118 u15 15) u79 79),Z251,Z251⟩,⟨Z1288,Z5114,Z1288,Z1288⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6100 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7439,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z543,(R Z4412 u124 124),Z543,Z543⟩,⟨Z1450,(R Z5403 u114 114),Z1450,Z1450⟩,⟨Z2332,(R Z6398 u64 64),Z2332,Z2332⟩,⟨Z3259,Z7673,Z3259,Z3259⟩⟩,⟨⟨Z882,(R Z4700 u124 124),Z882,Z882⟩,⟨Z1659,(R Z5657 u114 114),Z1659,Z1659⟩,⟨Z2621,Z6622,Z2621,Z2621⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1161 87),(R (R (R Z5022 u15 15) u79 79) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1973,(R (R Z5851 u112 112) u124 124),Z1973,Z1973⟩,⟨(R u117 Z2846 117),(R Z7166 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4180 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1330,Z5164,Z1330,Z1330⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6166 u64 64),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z3011 57),Z7474,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4508,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,Z5476,Z1499,Z1499⟩,⟨(R u46 Z2362 46),Z6466,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3337,Z7707,Z3337,Z3337⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z4907 u15 15) u79 79),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1776,(R Z5693 u114 114),Z1776,Z1776⟩,⟨Z2674,(R Z6686 u64 64),Z2674,Z2674⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1193 32),(R (R (R (R Z5039 u15 15) u79 79) u112 112) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2013,Z5954,Z2013,Z2013⟩,⟨Z2904,Z7259,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z377 68),(R Z4290 u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1370,Z5313,Z1370,Z1370⟩,⟨Z2221,Z6253,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7528,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4614,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1535,(R Z5500 u124 124),Z1535,Z1535⟩,⟨Z2439,Z6526,Z2439,Z2439⟩,⟨Z3384,(R Z7747 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4944 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z5731,Z1818,Z1818⟩,⟨(R u53 Z2723 53),(R Z6862 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4968 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1864 68),Z5816,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z7021 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4092 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),Z5080,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2056,Z6042,Z2056,Z2056⟩,⟨(R u121 Z2937 121),(R Z7422 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4365,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1407 32),Z5386,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u42 Z2254 42),Z6354,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3232 u64 64),Z7640,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4672 u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1611 32),(R Z5563 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6570,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,Z7835,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1118,(R (R Z4998 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1928,(R Z5835 u124 124),Z1928,Z1928⟩,⟨(R u53 Z2808 53),Z7120,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4130,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1305,(R Z5135 u124 124),Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z6114,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),Z7444,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4472,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R Z5415 u124 124),Z1470,Z1470⟩,⟨(R Z2344 u110 110),Z6410,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3292,(R Z7681 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z895,Z4708,Z895,Z895⟩,⟨(R u65 Z1694 65),Z5676,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z6634,Z2648,Z2648⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1165 87),(R (R Z5027 u15 15) u79 79),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1977,(R Z5856 u114 114),Z1977,Z1977⟩,⟨Z2878,Z7193,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4188,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,Z5171,Z1337,Z1337⟩,⟨Z2193,Z6190,Z2193,Z2193⟩,⟨(R u121 Z3036 121),Z7480,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4530 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1504 32),Z5484,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2403,Z6486,Z2403,Z2403⟩,⟨Z3352,(R Z7722 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u87 Z961 87),(R (R (R Z4914 u15 15) u79 79) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1789,Z5701,Z1789,Z1789⟩,⟨Z2680,(R Z6710 u64 64),Z2680,Z2680⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2021,Z5970,Z2021,Z2021⟩,⟨Z2908,(R Z7286 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),Z4300,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,Z5325,Z1377,Z1377⟩,⟨Z2228,Z6286,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7565 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4624 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),(R Z5506 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6532 u64 64),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3412,Z7760,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5741 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R Z6882 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1087,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1087,Z1087⟩,⟨(R u53 Z1885 53),(R Z5821 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z7068,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4102 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),Z5086,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,Z6058,Z2068,Z2068⟩,⟨(R u121 Z2941 121),Z7426,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4374,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1423,Z5392,Z1423,Z1423⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6366,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3237,Z7649,Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4682 u114 114) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1618 32),(R Z5568 u112 112),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6582,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3475,(R Z7847 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3828,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1125,(R (R Z5003 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u46 Z1942 46),(R (R Z5839 u112 112) u114 114),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2820 53),Z7132,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,Z4142,Z281,Z281⟩,⟨Z1316,(R Z5141 u112 112),Z1316,Z1316⟩,⟨(R Z2131 u106 106),Z6129,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2979 121),(R Z7452 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4492 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1475,(R Z5424 u112 112),Z1475,Z1475⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6430,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7689,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4722 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨Z2661,Z6653,Z2661,Z2661⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3864,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1174 87),(R (R Z5031 u15 15) u79 79),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1995,Z5864,Z1995,Z1995⟩,⟨(R Z2885 u64 64),(R Z7226 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4260,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1341,(R Z5176 u112 112),Z1341,Z1341⟩,⟨Z2200,Z6202,Z2200,Z2200⟩,⟨(R u121 Z3040 121),(R Z7488 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z599,Z4546,Z599,Z599⟩,⟨(R u32 Z1511 32),(R Z5489 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2409,Z6494,Z2409,Z2409⟩,⟨Z3359,(R Z7731 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z5717,Z1803,Z1803⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6792 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4059 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1211 87),(R (R Z5047 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2026,Z5986,Z2026,Z2026⟩,⟨(R u57 Z2914 57),(R Z7342 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4312,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5333 u112 112),Z1384,Z1384⟩,⟨Z2235,Z6306,Z2235,Z2235⟩,⟨Z3158,(R Z7587 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4652 u112 112) u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1554 32),(R Z5525 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2455 46),Z6538,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3420,Z7782,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4954 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5789 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6941,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R (R Z4977 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u117 Z1905 117),(R Z5826 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2781 117),Z7076,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z225,(R (R (R Z4112 u15 15) u79 79) u124 124),Z225,Z225⟩,⟨(R u121 Z1277 121),Z5107,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u112 112),Z6078,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2945 121),(R Z7433 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z529,(R Z4396 u112 112),Z529,Z529⟩,⟨(R Z1444 u124 124),(R Z5398 u112 112),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6382,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3246,(R Z7659 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z849 65),(R Z4690 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5583,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2580,Z6602,Z2580,Z2580⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨(R u87 Z1156 87),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1963,(R Z5845 u112 112),Z1963,Z1963⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7158,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u87 Z317 87),Z4170,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1326,(R Z5158 u112 112),Z1326,Z1326⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6146,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u57 Z3001 57),Z7465,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4502 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,Z5449,Z1495,Z1495⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6450,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨Z3319,(R Z7696 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z940 u23 23),Z4730,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5687 u112 112) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2667,Z6677,Z2667,Z2667⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1179 87),(R (R Z5035 u15 15) u79 79),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2009,Z5871,Z2009,Z2009⟩,⟨Z2899,Z7242,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z367 68),Z4278,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,Z5186,Z1358,Z1358⟩,⟨Z2213,Z6226,Z2213,Z2213⟩,⟨(R Z3074 u64 64),Z7512,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4599 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1531,(R Z5494 u114 114),Z1531,Z1531⟩,⟨Z2418,Z6502,Z2418,Z2418⟩,⟨Z3376,Z7738,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4938 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z5725 u112 112),Z1814,Z1814⟩,⟨(R Z2717 u124 124),Z6837,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4066 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1221,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1221,Z1221⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z7390,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4326,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5356 u112 112),Z1390,Z1390⟩,⟨Z2239,Z6318,Z2239,Z2239⟩,⟨(R Z3205 u110 110),Z7599,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4660 u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 Z1590 87),(R Z5535 u112 112),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2461,Z6546,Z2461,Z2461⟩,⟨Z3427,Z7803,Z3427,Z3427⟩⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z4959 u15 15) u79 79) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),(R Z5797 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z6977,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R (R Z4964 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R (R Z5804 u114 114) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R Z7008 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4086 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1242 57),Z5074,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,Z6022,Z2047,Z2047⟩,⟨(R u121 Z2933 121),Z7406,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,(R Z4360 u124 124),Z440,Z440⟩,⟨(R u32 Z1395 32),Z5371,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u42 Z2245 42),Z6342,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3211,Z7634,Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4669 u112 112),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1607 32),(R Z5559 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2472,Z6562,Z2472,Z2472⟩,⟨Z3445,(R Z7826 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R (R (R Z4995 u15 15) u79 79) u112 112),Z1115,Z1115⟩,⟨(R u117 Z1914 117),Z5831,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),Z7108,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4120 u15 15) u79 79),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1299,Z5129,Z1299,Z1299⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6102,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2950 57),Z7441,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4414,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1459,(R Z5407 u114 114),Z1459,Z1459⟩,⟨Z2334,Z6402,Z2334,Z2334⟩,⟨Z3260,Z7675,Z3260,Z3260⟩⟩,⟨⟨Z885,Z4702,Z885,Z885⟩,⟨(R u1 Z1663 1),(R Z5660 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6626 u64 64),Z2623,Z2623⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1162 87),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z1974 u110 110),(R Z5852 u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7172 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4182,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1334,(R Z5165 u112 112),Z1334,Z1334⟩,⟨(R u42 Z2151 42),Z6174,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3012 57),Z7476,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4510,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R Z5478 u124 124),Z1500,Z1500⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6470,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨Z3339,(R Z7711 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u87 Z954 87),(R (R Z4909 u15 15) u79 79),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1782,(R (R Z5695 u114 114) u124 124),Z1782,Z1782⟩,⟨Z2675,(R Z6688 u64 64),Z2675,Z2675⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1196 32),(R (R (R Z5040 u15 15) u79 79) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2014,Z5958,Z2014,Z2014⟩,⟨Z2905,(R Z7264 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z378 68),Z4294,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1372,Z5319,Z1372,Z1372⟩,⟨Z2222,Z6262,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4616,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1536 78),Z5501,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2441,(R Z6529 u64 64),Z2441,Z2441⟩,⟨Z3385,(R Z7753 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4945 u15 15) u79 79) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R (R Z5732 u112 112) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6864,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R (R Z5817 u112 112) u114 114),Z1871,Z1871⟩,⟨(R u53 Z2756 53),(R Z7026 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4094 u15 15) u79 79) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1254 57),(R Z5081 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2057,Z6046,Z2057,Z2057⟩,⟨(R u121 Z2938 121),Z7423,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4366,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1413 32),Z5388,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u42 Z2256 42),Z6358,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3233 u64 64),(R Z7642 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4674 u114 114),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),Z5565,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6574,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,(R Z7836 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1119,Z1119⟩,⟨(R u46 Z1935 46),(R Z5836 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2809 53),Z7123,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4132,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1310,Z5137,Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z6118,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7447,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4486 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R Z5416 u124 124),Z1471,Z1471⟩,⟨(R Z2345 u110 110),Z6414,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7686 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z911,Z4714,Z911,Z911⟩,⟨(R u65 Z1698 65),(R Z5680 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6642,Z2649,Z2649⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3861,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1167 87),(R (R Z5028 u15 15) u79 79),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1982,(R Z5859 u114 114),Z1982,Z1982⟩,⟨(R Z2880 u64 64),(R Z7201 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4254,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,(R (R Z5172 u112 112) u114 114),Z1338,Z1338⟩,⟨Z2194,Z6193,Z2194,Z2194⟩,⟨(R u121 Z3037 121),Z7481,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4534,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,(R Z5485 u124 124),Z1505,Z1505⟩,⟨Z2404,(R Z6490 u64 64),Z2404,Z2404⟩,⟨Z3353,Z7724,Z3353,Z3353⟩⟩,⟨⟨Z967,(R (R (R Z4915 u15 15) u79 79) u114 114),Z967,Z967⟩,⟨Z1790,Z5704,Z1790,Z1790⟩,⟨Z2681,Z6781,Z2681,Z2681⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1202 32),(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2023,Z5974,Z2023,Z2023⟩,⟨Z2909,(R Z7291 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z392 1),(R Z4302 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z5326,Z1378,Z1378⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7577 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4638 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1546 78),(R Z5507 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6533,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3413,(R Z7762 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5745,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2734 53),(R Z6883 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z4974 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u53 Z1887 53),(R Z5822 u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2760 53),Z7070,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4104 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),Z5087,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z6061,Z2072,Z2072⟩,⟨(R u121 Z2942 121),Z7428,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,Z4376,Z517,Z517⟩,⟨(R Z1441 u96 96),(R Z5394 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6370,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3243,(R Z7651 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4683 u114 114) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1620 32),(R Z5570 u112 112),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6594,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,(R Z7848 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3829,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1126,(R (R Z5004 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1951,(R (R Z5841 u112 112) u114 114),Z1951,Z1951⟩,⟨(R u117 Z2833 117),Z7134,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4158,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1317,(R Z5142 u114 114),Z1317,Z1317⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6130,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z7455,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4494,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,Z5430,Z1476,Z1476⟩,⟨(R u46 Z2350 46),Z6438,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7691,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4724 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u42 Z1729 42),(R Z5684 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2662,Z6654,Z2662,Z2662⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1176 87),(R (R Z5032 u15 15) u79 79),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2004,Z5865,Z2004,Z2004⟩,⟨Z2893,Z7233,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z361 68),Z4266,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,(R Z5177 u112 112),Z1346,Z1346⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R u121 Z3041 121),Z7501,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4548,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1513 32),(R Z5490 u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2412,Z6495,Z2412,Z2412⟩,⟨Z3372,(R Z7732 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4919 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R Z5718 u112 112),Z1805,Z1805⟩,⟨(R (R Z2714 u114 114) u124 124),Z6823,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4060 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1212 87),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2027,Z5989,Z2027,Z2027⟩,⟨(R u57 Z2918 57),(R Z7361 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4314,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z5338,Z1387,Z1387⟩,⟨Z2236,Z6309,Z2236,Z2236⟩,⟨(R Z3180 u64 64),Z7588,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4654 u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1557 32),Z5530,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2456 46),Z6541,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3422,Z7789,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4955 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),Z5794,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6945 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R (R Z4978 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R Z5827 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2782 117),Z7080,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z228,(R (R Z4113 u15 15) u79 79),Z228,Z228⟩,⟨(R u121 Z1279 121),(R Z5108 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u112 112),Z6082,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2946,Z7434,Z2946,Z2946⟩⟩,⟨⟨Z535,(R Z4398 u114 114),Z535,Z535⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5399 u112 112),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6383,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3247,Z7664,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z851 65),(R Z4691 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5585 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2581,Z6606,Z2581,Z2581⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1157 87),(R (R Z5010 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1966,(R Z5846 u112 112),Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z7162 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4172,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1327,(R Z5159 u114 114),Z1327,Z1327⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6150,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u57 Z3002 57),Z7466,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4503 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,(R Z5451 u124 124),Z1496,Z1496⟩,⟨(R u46 Z2356 46),Z6453,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3323,Z7699,Z3323,Z3323⟩⟩,⟨⟨Z941,Z4732,Z941,Z941⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5689 u112 112),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2668,Z6678,Z2668,Z2668⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1180 87),(R (R (R (R Z5036 u15 15) u79 79) u112 112) u114 114),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2010,(R Z5872 u124 124),Z2010,Z2010⟩,⟨Z2901,(R Z7247 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z371 68),Z4282,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,Z5189,Z1363,Z1363⟩,⟨Z2217,(R Z6230 u64 64),Z2217,Z2217⟩,⟨(R Z3075 u64 64),Z7513,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4600 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),(R (R Z5496 u114 114) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2423 u15 15),Z6513,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3378,(R Z7740 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4940 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R Z5726 u114 114),Z1815,Z1815⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6838 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4068 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1224,(R (R Z5052 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2032,Z6002,Z2032,Z2032⟩,⟨(R u57 Z2929 57),(R Z7391 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4338,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5362,Z1391,Z1391⟩,⟨Z2240,Z6322,Z2240,Z2240⟩,⟨Z3206,(R Z7604 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4665 u112 112),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1592,(R Z5536 u114 114),Z1592,Z1592⟩,⟨Z2463,Z6549,Z2463,Z2463⟩,⟨Z3428,(R Z7807 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R Z5798 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R Z6981 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29429 ok29429)
