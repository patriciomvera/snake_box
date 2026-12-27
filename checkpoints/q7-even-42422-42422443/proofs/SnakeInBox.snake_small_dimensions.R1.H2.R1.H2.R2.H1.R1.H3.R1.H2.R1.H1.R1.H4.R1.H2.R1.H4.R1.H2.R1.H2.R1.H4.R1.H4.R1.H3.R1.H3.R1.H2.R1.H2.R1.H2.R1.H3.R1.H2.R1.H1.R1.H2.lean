import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s39975 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2089213) (lf 990895281644732430) (lf 90117)) (node (lf 100617059377319) (lf 12214255621) (lf 999913479639531588) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 8855473078959908634670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709890896033) (lf 1022431474018287628) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454317793767374980) (lf 3457327) (lf 846767999477399574) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 14362386518) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 9297996782744185028662) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145189) (lf 1022438072430329888) (lf 16175145189) (lf 16175145189))) (node (node (lf 1237139) (lf 3375457) (lf 990895282852692000) (lf 1237139)) (node (lf 103916265447589) (lf 1144039658604183652) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556881) (lf 9371972912422530613306) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718415) (lf 124809066807384) (lf 17114718415) (lf 17114718415))) (node (node (lf 1810573) (lf 123154228576300) (lf 882809992380973104) (lf 1810573)) (node (lf 12819325099) (lf 15301640236) (lf 12819325099) (lf 12819325099)) (node (lf 1558312547387064394) (lf 126458870415456) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 8523800663) (lf 7231844329804901122060) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335431) (lf 3514795) (lf 999913476015652878) (lf 1335431)) (node (lf 3288670245) (lf 12482723845) (lf 1044957174105440348) (lf 3288670245)) (node (lf 14027399365) (lf 9371783757939645825076) (lf 14027399365) (lf 14027399365)) (node (lf 64328477483045) (lf 936826794463068174) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 9887652990688889487364) (lf 3440955) (lf 972880883672088598) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 16107217008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945547) (lf 125356540198966) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056429) (lf 1044959919126413348) (lf 2056429) (lf 2056429))) (node (node (lf 5838659603) (lf 3342697) (lf 8117459193125526880288) (lf 5838659603)) (node (lf 11437512781245968695318) (lf 1144052852743716988) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14430134419) (lf 8265123241897275113548) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 1022425980218163268) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 157232310435854) (lf 819750798618968110) (lf 999913478297354288) (lf 157232310435854)) (node (lf 139650796011694) (lf 1035953265466703916) (lf 139650796011694) (lf 139650796011694)) (node (lf 12839492374438441861196) (lf 8855446079352376918102) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2023641) (lf 7674674273965792755724) (lf 2023641) (lf 2023641)))) (node (node (node (lf 1613957) (lf 3211535) (lf 7969714097152671875092) (lf 1613957)) (node (lf 8560118009301034123428) (lf 1144016568860000314) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 119858847760436) (lf 14698520779) (lf 14698520779)) (node (lf 9003056068993060733092) (lf 1022431474555158548) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 927820697673220230) (lf 3342661) (lf 999920073622388758) (lf 927820697673220230)) (node (lf 131953275027600) (lf 1135024762163740679) (lf 131953275027600) (lf 131953275027600)) (node (lf 8781587041621250719886) (lf 7600977394952135344186) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194637) (lf 138001327194160) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797333) (lf 3187075) (lf 8560081973902582349860) (lf 2214797333)) (node (lf 135801968320663) (lf 963869282075574316) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 139651802185806) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 1022438076188426328) (lf 811091) (lf 811091))) (node (node (lf 11476983971) (lf 1035923580733145134) (lf 8117450199120411656248) (lf 11476983971)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 140202699612367) (lf 8486529214475047567450) (lf 140202699612367) (lf 140202699612367)) (node (lf 1024123) (lf 999880490666328078) (lf 1024123) (lf 1024123)))) (node (node (node (lf 79791760605869320014184452) (lf 3522847) (lf 1044939577087557652) (lf 79791760605869320014184452)) (node (lf 11068532859376786292772) (lf 1135019265344110668) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59929625468997) (lf 8486511179185817124916) (lf 59929625468997) (lf 59929625468997)) (node (lf 9076843046387410583718) (lf 1022438071759241238) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715087) (lf 3178841) (lf 7674638256163890004000) (lf 10805715087)) (node (lf 12550824099) (lf 1080987064931844192) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 126456320278586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 936849884207251512) (lf 8523751535) (lf 8523751535))) (node (node (lf 7969822190145161576596) (lf 113258757996549) (lf 1044938478783889446) (lf 7969822190145161576596)) (node (lf 12416639145) (lf 1135009369000722476) (lf 12416639145) (lf 12416639145)) (node (lf 12691792317210438467608) (lf 9371981930616901648462) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795))) (node (node (lf 8412526037914533249156) (lf 1008905279020367877) (lf 122060287737944) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 123156980039726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401054597152) (lf 9298240003512342544486) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 16980549853) (lf 8117306060842591354894) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 155659) (lf 17114734817) (lf 972881982646845454) (lf 155659)) (node (lf 127005875298467) (lf 1008906381149601846) (lf 8560226107782356140102) (lf 127005875298467)) (node (lf 5973286983) (lf 9372080992216517935150) (lf 5973286983) (lf 5973286983)) (node (lf 15101272225) (lf 1044959917515800588) (lf 15101272225) (lf 15101272225))) (node (node (lf 5033271307) (lf 3424565) (lf 855780696290361366) (lf 5033271307)) (node (lf 131403519221903) (lf 14630838362) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 8265060179407863906358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145129) (lf 1044959918857977888) (lf 16175145129) (lf 16175145129))) (node (node (lf 1728659) (lf 3375461) (lf 891817190561988640) (lf 1728659)) (node (lf 134702591025301) (lf 1135033558256893957) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609906966728) (lf 8265069198701746569292) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129454063665) (lf 15235530940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832378005) (lf 126452897726508) (lf 990896383438061616) (lf 14832378005)) (node (lf 139100906021045) (lf 17046683692) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853203) (lf 131956697071716) (lf 14832853203) (lf 14832853203)) (node (lf 7986667575) (lf 999887087601975308) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3211529) (lf 1044957168870948878) (lf 1597579)) (node (lf 7046832169) (lf 1008908580038639674) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 8265060178308352278580) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076773038304280612) (lf 1044959917650018318) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758472331) (lf 3350935) (lf 936853186164686870) (lf 13758472331)) (node (lf 7583703087) (lf 16912449543) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 8486466144289054965814) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056431) (lf 124807187578918) (lf 2056431) (lf 2056431))) (node (node (lf 118209782161559) (lf 3506539) (lf 999913477223612448) (lf 118209782161559)) (node (lf 101717107957911) (lf 918829986595848236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 8855446073854818779212) (lf 1761367) (lf 1761367)) (node (lf 16175145169) (lf 124809469526084) (lf 16175145169) (lf 16175145169))) (node (node (lf 270353) (lf 918829990421299246) (lf 936852088934760504) (lf 270353)) (node (lf 21475229728) (lf 1135039055815114796) (lf 21475229728) (lf 21475229728)) (node (lf 14832853197) (lf 8855464093750886432854) (lf 14832853197) (lf 14832853197)) (node (lf 16577667257) (lf 882809989965053964) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 581639) (lf 3227925) (lf 846773496901402644) (lf 581639)) (node (lf 3959791659) (lf 13691297868) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 138550545711156) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798918) (lf 1022405086409916438) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3342663) (lf 855774099891585056) (lf 1187857)) (node (lf 3691421747) (lf 1008926172358901850) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 9371864826031473524794) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 936845486160740400) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972959257) (lf 3416479) (lf 104466222448676) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 1144013269854748716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 8486484171881704013902) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 1044959922616074328) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1135002772669693998) (lf 108864403374150) (lf 1351717)) (node (lf 11953940561512800755716) (lf 8043699246124900122670) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1144037465621479638) (lf 9298239996915272777818) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072827) (lf 7305586271203111387150) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384583) (lf 3309861) (lf 6493974572352735019030) (lf 1384583)) (node (lf 11068532859376786243596) (lf 963883579015348302) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082885) (lf 8486529193584326639668) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243913) (lf 1022407286104293408) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456909) (lf 3293529) (lf 846777895753285664) (lf 11879456909)) (node (lf 31339638464533) (lf 1144037459580928096) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858317001) (lf 8265105217603160948794) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449927759) (lf 124809469427768) (lf 7449927759) (lf 7449927759))) (node (node (lf 1794187) (lf 95666571690028) (lf 999913477626265638) (lf 1794187)) (node (lf 833265998702641304) (lf 1008918473160097836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1549291054346862616) (lf 123159664394326) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2007157) (lf 846759202713157644) (lf 2007157) (lf 2007157))) (node (node (lf 30239724216359) (lf 1026919680147488820) (lf 122058945577028) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 139649654702126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321437) (lf 1022398488668962828) (lf 15101321437) (lf 15101321437)) (node (lf 2089087) (lf 999890386271125518) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 139654890127584) (lf 7674728318260832927758) (lf 548883)) (node (lf 8486322021408760414342) (lf 1080963975187660854) (lf 1044957172629045318) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 8264961099116549947444) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 1022407284896333838) (lf 843875) (lf 843875))) (node (node (lf 13624254603) (lf 3178809) (lf 999895884366217238) (lf 13624254603)) (node (lf 105015105872015) (lf 15033491552) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 8043708257722201391158) (lf 1695823) (lf 1695823)) (node (lf 892971) (lf 103365099675684) (lf 892971) (lf 892971))) (node (node (lf 10182836929063844724740) (lf 3359079) (lf 122058542678048) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 1144040758115811430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855446076609906933904) (lf 119860458373196) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488242360368) (lf 124807724646468) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12684796045) (lf 131950455947308) (lf 7674728336952530599984) (lf 12684796045)) (node (lf 105015911309487) (lf 1035947767908483116) (lf 105015911309487) (lf 105015911309487)) (node (lf 14698569931) (lf 138553901154406) (lf 14698569931) (lf 14698569931)) (node (lf 2023607) (lf 846773496364531724) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7674521155976508391444) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1080966172666970117) (lf 12416524455) (lf 12416524455)) (node (lf 5167996995) (lf 9298077846437966217268) (lf 5167996995) (lf 5167996995)) (node (lf 130307766132901) (lf 1022413882368851988) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5301739535) (lf 3506497) (lf 1044939577221775382) (lf 5301739535)) (node (lf 7583703081) (lf 17046683655) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 8412724203990356328502) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859755) (lf 936839988602601510) (lf 1859755) (lf 1859755))) (node (node (lf 7896026202252887867526) (lf 3441009) (lf 999920074293477408) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 981880382318559276) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 9298185946023162839116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8892402629997261095088) (lf 124809469542470) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15100813465) (lf 11678031918) (lf 1044938479991849016) (lf 15100813465)) (node (lf 4765294659) (lf 98967723868206) (lf 4765294659) (lf 4765294659)) (node (lf 16980353229) (lf 9298194958719975735382) (lf 16980353229) (lf 16980353229)) (node (lf 16443580633) (lf 999906878811570188) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1630343) (lf 3162391) (lf 7969822183543728963604) (lf 1630343)) (node (lf 11745452195) (lf 1008918475643289676) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 8412679166894570913844) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 1022418280549646358) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957263) (lf 3457359) (lf 8560027928508030550048) (lf 5435957263)) (node (lf 3959840787) (lf 1135026961925505114) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192783) (lf 8412643141396086767674) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517101) (lf 1022438073504071728) (lf 16980517101) (lf 16980517101))) (node (node (lf 12416393367) (lf 3539325) (lf 990896382632755236) (lf 12416393367)) (node (lf 3825655861) (lf 1135007169977434156) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 8855446074954330406990) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007219) (lf 127558584352872) (lf 2007219) (lf 2007219))) (node (node (lf 88253503491431971867082756) (lf 837768495663366196) (lf 14899724476) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 113261375242286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 9372026976508780085344) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 855771899660337166) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384581) (lf 3326247) (lf 7674566193072293806102) (lf 1384581)) (node (lf 26941189316623) (lf 1035941173053407310) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 9371981916323250487348) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 103364831240224) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14027202705) (lf 3440987) (lf 8117396142730743578656) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 1035953267681312868) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085573321) (lf 8412697184591615311930) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 16845881532) (lf 7449731119) (lf 7449731119))) (node (node (lf 1319061) (lf 102263507337260) (lf 104466222546992) (lf 1319061)) (node (lf 172631513325610) (lf 963883575726948396) (lf 172631513325610) (lf 172631513325610)) (node (lf 15101272265) (lf 139652339056726) (lf 15101272265) (lf 15101272265)) (node (lf 2072821) (lf 8117243009348296425484) (lf 2072821) (lf 2072821))) (node (node (lf 56628540203047) (lf 1135006070465789959) (lf 122059750883408) (lf 56628540203047)) (node (lf 118211393151171) (lf 8855419035764380090414) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179297) (lf 1022408384273760268) (lf 123710025179297) (lf 123710025179297)) (node (lf 210015244730478) (lf 999895883829346318) (lf 210015244730478) (lf 210015244730478))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 8117459183229922230286) (lf 1335429)) (node (lf 2751782949) (lf 1144014369836744758) (lf 8560280156475442823248) (lf 2751782949)) (node (lf 13490512069) (lf 8043618184630142189620) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 103363623280654) (lf 1892579) (lf 1892579))) (node (node (lf 1400971) (lf 3309881) (lf 999900282412793878) (lf 1400971)) (node (lf 8781505959783715651750) (lf 15435874309) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364581849158054887438) (lf 9371873831031705026614) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 614443) (lf 1022425978070679588) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 3178857) (lf 8117450185926272122912) (lf 810731505810817156)) (node (lf 1499191) (lf 1135039056419192944) (lf 1499191) (lf 1499191)) (node (lf 6107586627) (lf 131955086458956) (lf 6107586627) (lf 6107586627)) (node (lf 16175194321) (lf 124809335259228) (lf 16175194321) (lf 16175194321))) (node (node (lf 990895282853150860) (lf 138547525812268) (lf 8117459201921619902512) (lf 990895282853150860)) (node (lf 105015844192430) (lf 1035951066443415596) (lf 105015844192430) (lf 105015844192430)) (node (lf 68725987057755) (lf 139654889193596) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781975) (lf 8117360102938608271372) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 565253) (lf 3260685) (lf 6789122476433113088020) (lf 565253)) (node (lf 15637749925) (lf 1135009369000722437) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 8855364995867386429492) (lf 6107521091) (lf 6107521091)) (node (lf 130307497435301) (lf 124807321649172) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723237347941498886) (lf 3195205) (lf 999907978994302998) (lf 81605370723237347941498886)) (node (lf 132503030849681) (lf 1026938369496236037) (lf 132503030849681) (lf 132503030849681)) (node (lf 131405532684431) (lf 9371954895824997842998) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023323630321834) (lf 1044959919260631078) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1677910037) (lf 3391859) (lf 846773497975144484) (lf 1677910037)) (node (lf 100617327796375) (lf 1144009971319816236) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 123159127523406) (lf 122610110881991) (lf 122610110881991)) (node (lf 958515) (lf 1130524466708447312) (lf 958515) (lf 958515))) (node (node (lf 2886000675) (lf 1008901983103090734) (lf 990896383974932536) (lf 2886000675)) (node (lf 13624729795) (lf 9297969756748374245422) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 8486511200076538052698) (lf 123710025162959) (lf 123710025162959)) (node (lf 1908921) (lf 8117540246923703418892) (lf 1908921) (lf 1908921)))) (node (node (node (lf 598033) (lf 3293463) (lf 122058408362004) (lf 598033)) (node (lf 12550758539) (lf 1035940073541779532) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688525) (lf 8412697181293080428596) (lf 51132458688525) (lf 51132458688525)) (node (lf 135805189808295) (lf 1022424877619511318) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 3260753) (lf 6789194540624220913696) (lf 3288604689)) (node (lf 12148170899) (lf 1035951066443415559) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 117660227125306) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980484301) (lf 124807187726392) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563877013) (lf 3441023) (lf 846773498109362214) (lf 14563877013)) (node (lf 3825639449) (lf 12482723884) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 8855464089352839921742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 855762003921321996) (lf 2023603) (lf 2023603))) (node (node (lf 125906229436579) (lf 12080685108) (lf 972891881338503248) (lf 125906229436579)) (node (lf 1630279) (lf 8855364992568851546158) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 9371981942711529554020) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436586065756252) (lf 999887087736193038) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1646737) (lf 3457325) (lf 8560009908611962896406) (lf 1646737)) (node (lf 11142328842871013425166) (lf 1135020364855738446) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 121510062301325) (lf 7600896327959819272246) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257893) (lf 1022424878290599968) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 3244381) (lf 882808891795603488) (lf 10134659219)) (node (lf 101716973740181) (lf 1135032458745249797) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595473) (lf 9298167921729048674362) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 124807858847814) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220749) (lf 360453) (lf 972880885416919088) (lf 1220749)) (node (lf 103916399648939) (lf 1144027563506122796) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374922) (lf 131956025983066) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16980549813) (lf 6493974566855176880140) (lf 16980549813) (lf 16980549813))) (node (node (lf 88859811120685952419553286) (lf 837769595309211702) (lf 122060556189788) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 9371954891426951331886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890961617) (lf 124807187365900) (lf 123709890961617) (lf 123709890961617)) (node (lf 17114718431) (lf 8560117990604973473806) (lf 17114718431) (lf 17114718431)))))) (node (node (node (node (node (lf 90119) (lf 17114833137) (lf 122058408312846) (lf 90119)) (node (lf 127005338443943) (lf 12214902838) (lf 999920076709396548) (lf 127005338443943)) (node (lf 1646665) (lf 9298194936729743179822) (lf 1646665) (lf 1646665)) (node (lf 15101304993) (lf 1022435872064864268) (lf 15101304993) (lf 15101304993))) (node (node (lf 1138699) (lf 3506479) (lf 7305658333195195957270) (lf 1138699)) (node (lf 131403519221927) (lf 14362402902) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629901) (lf 9371783759039157452854) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638241481) (lf 1130524463487221792) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3408225) (lf 122058408460320) (lf 12013723795)) (node (lf 103916265447573) (lf 1144039658738401380) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579089) (lf 8855473085556978401338) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718383) (lf 120958896332892) (lf 17114718383) (lf 17114718383))) (node (node (lf 1810621) (lf 123154362794028) (lf 891817191635730480) (lf 1810621)) (node (lf 12550824107) (lf 15435874348) (lf 12550824107) (lf 12550824107)) (node (lf 122610379350227) (lf 131956428636256) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800631) (lf 7674566187574735667212) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597575) (lf 3547567) (lf 8117540248023215046670) (lf 1597575)) (node (lf 3825541157) (lf 12483338298) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 7600977391653600460852) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 1022431474152505358) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797105876965343236) (lf 3473723) (lf 990895282181603350) (lf 9887797105876965343236)) (node (lf 1450033) (lf 16107233392) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 131953610063926) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941707) (lf 1022413883576811558) (lf 1941707) (lf 1941707))) (node (node (lf 5838921751) (lf 3359083) (lf 999907979665391648) (lf 5838921751)) (node (lf 11437512780695877238806) (lf 1144052852273938439) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 9371927886321861476428) (lf 14698569923) (lf 14698569923)) (node (lf 16175177937) (lf 1022431477776384068) (lf 16175177937) (lf 16175177937))) (node (node (lf 19193315342) (lf 819750798753185838) (lf 999917876343930928) (lf 19193315342)) (node (lf 3825606689) (lf 1135032458745249836) (lf 3825606689) (lf 3825606689)) (node (lf 123709890977997) (lf 9298167937122211463254) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023609) (lf 8117396131735627300876) (lf 2023609) (lf 2023609)))) (node (node (node (lf 122887) (lf 3244303) (lf 8117288049742616723476) (lf 122887)) (node (lf 1400875) (lf 1144016568994218042) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 123157382692916) (lf 13758980235) (lf 13758980235)) (node (lf 9003074083391570215076) (lf 1022435872601735188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842263877932630150) (lf 3162439) (lf 1044957169407819798) (lf 7600842263877932630150)) (node (lf 1080961229026295952) (lf 1135024762902249558) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8781650092566125297806) (lf 112162668904506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194605) (lf 124807321878576) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410069) (lf 3219847) (lf 846777896021721124) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 1008905279020367916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 8855401038958056620110) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 1130524467245318232) (lf 811059) (lf 811059))) (node (node (lf 12013854883) (lf 1080959577006932014) (lf 8117504242315940200504) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 9371783754641110941742) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140202699579599) (lf 8855464095949909688410) (lf 140202699579599) (lf 140202699579599)) (node (lf 1040507) (lf 5903633721598635327502) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1106053) (lf 3178789) (lf 999907978860085268) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 1144026464464650316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132458639373) (lf 8855446060660679245876) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 124809469149206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456911) (lf 3211609) (lf 8117360113933724549152) (lf 11879456911)) (node (lf 12550824083) (lf 1135030260326170720) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 131953878499386) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 1022431476971077688) (lf 7584211023) (lf 7584211023))) (node (node (lf 1532051) (lf 1105925) (lf 936853187238428710) (lf 1532051)) (node (lf 12416639129) (lf 1144016568389681196) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054346977304) (lf 9372026966613175435342) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 1026919682161262724) (lf 1008905279020367879) (lf 122060556173404) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 125356003328046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944727638820388896) (lf 9372081023002843512934) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 16980484285) (lf 999889286759481358) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 286731) (lf 2072817) (lf 990896381156360206) (lf 286731)) (node (lf 127005875364007) (lf 1026920779524898870) (lf 999917877820325958) (lf 127005875364007)) (node (lf 7047028807) (lf 6863008549512073887796) (lf 7047028807) (lf 7047028807)) (node (lf 15101206689) (lf 1022398488803180558) (lf 15101206689) (lf 15101206689))) (node (node (lf 9597722763) (lf 3473717) (lf 7305703369191469744150) (lf 9597722763)) (node (lf 105015105904807) (lf 15033171973) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898132620) (lf 8412634131997808754742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 1022408385884373028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 3391845) (lf 936853186835775520) (lf 1220629)) (node (lf 134702322458773) (lf 1135033558861054054) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265082710607389065360) (lf 8412643151291691417676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 16846143676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12684894349) (lf 131948911886341) (lf 122058542809136) (lf 12684894349)) (node (lf 16980091067) (lf 1008923970718318636) (lf 16980091067) (lf 16980091067)) (node (lf 14832853195) (lf 138553766936676) (lf 14832853195) (lf 14832853195)) (node (lf 2089207) (lf 6493992581253686394892) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335443) (lf 3227913) (lf 5903633724897170210836) (lf 1335443)) (node (lf 7046897705) (lf 1008908580172857402) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 8412634130898297126964) (lf 15638143177) (lf 15638143177)) (node (lf 107598382910851810972958756) (lf 1022405086275698708) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13758505101) (lf 3375425) (lf 972881983183716374) (lf 13758505101)) (node (lf 3288703017) (lf 16912539772) (lf 3288703017) (lf 3288703017)) (node (lf 131406606508239) (lf 9298122883533751631926) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958091) (lf 124807321796646) (lf 1958091) (lf 1958091))) (node (node (lf 118209782145171) (lf 3285391) (lf 8560226086891635212320) (lf 118209782145171)) (node (lf 105015777091751) (lf 927837185984806956) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 9298167931624653324364) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145137) (lf 1044959921273897028) (lf 16175145137) (lf 16175145137))) (node (node (lf 794657) (lf 927837189676056622) (lf 972880885953790008) (lf 794657)) (node (lf 175925618933792) (lf 1144046255204073516) (lf 175925618933792) (lf 175925618933792)) (node (lf 16980353243) (lf 9298185951520720978006) (lf 16980353243) (lf 16980353243)) (node (lf 2007273) (lf 936853185493598220) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1171591) (lf 3277077) (lf 855780696156143636) (lf 1171591)) (node (lf 3020251147) (lf 13690830855) (lf 3020251147) (lf 3020251147)) (node (lf 14698504387) (lf 139650057355316) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 1022407285433204758) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140973581) (lf 3457357) (lf 7674584212968361459744) (lf 1140973581)) (node (lf 3959857203) (lf 1035947770123173978) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 113262180548666) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389500973) (lf 1022431476434206768) (lf 8389500973) (lf 8389500973))) (node (node (lf 5973155865) (lf 3441021) (lf 936852087592583204) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 837769590141796396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 9371927887421373104206) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056437) (lf 124809469722716) (lf 2056437) (lf 2056437))) (node (node (lf 55528357404707) (lf 1144009971790233646) (lf 114361961513040) (lf 55528357404707)) (node (lf 125907840311491) (lf 8265060175009817395246) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144037465621479630) (lf 9298185957018279116896) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 2089211) (lf 999881590177972238) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646727) (lf 3162407) (lf 6789122477532624715798) (lf 1646727)) (node (lf 1433647) (lf 981897977524863054) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 9298185932829023305780) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243881) (lf 1022408385615937568) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14026940557) (lf 3342681) (lf 855785095008026656) (lf 14026940557)) (node (lf 64324987297813) (lf 1035953265466703877) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573325) (lf 8855401027962940342330) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927727) (lf 1044959920468590648) (lf 7449927727) (lf 7449927727))) (node (node (lf 1794235) (lf 98964972404780) (lf 846777896827027504) (lf 1794235)) (node (lf 1531963) (lf 1035940071326973996) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 125358687682646) (lf 15101272279) (lf 15101272279)) (node (lf 8389566565) (lf 855766401967898636) (lf 8389566565) (lf 8389566565))) (node (node (lf 56628003282983) (lf 1080962875541815348) (lf 122059079794758) (lf 56628003282983)) (node (lf 118210990497987) (lf 8855401021365870575662) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025212065) (lf 1022399588180606988) (lf 123710025212065) (lf 123710025212065)) (node (lf 1720444884832141422) (lf 846773496498749454) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 8117450176030667472910) (lf 77978150488493595035746308)) (node (lf 8486322024707362447494) (lf 1135007170581987382) (lf 999917878491414608) (lf 8486322024707362447494)) (node (lf 5973352521) (lf 9297978767246163886132) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 1022408384407977998) (lf 811075) (lf 811075))) (node (node (lf 1171595) (lf 3211577) (lf 855785094336938006) (lf 1171595)) (node (lf 131403384938639) (lf 15301640197) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 8265069186607118663734) (lf 44535523139599) (lf 44535523139599)) (node (lf 909387) (lf 124807187562532) (lf 909387) (lf 909387))) (node (node (lf 1243022086067363844) (lf 3408231) (lf 1044939577892864032) (lf 1243022086067363844)) (node (lf 9002839869819446395028) (lf 1144040757645852679) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609772716176) (lf 123158993305676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312604388730732592) (lf 114361960783952) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832279693) (lf 138546786959365) (lf 8117450194722365145136) (lf 14832279693)) (node (lf 140200551866551) (lf 1080983764853276716) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956933029675210) (lf 139653412798566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783975) (lf 855780695619272716) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 106501) (lf 3178765) (lf 7969669061156398088212) (lf 106501)) (node (lf 15637749927) (lf 1080966174076698682) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 8043708256622689763380) (lf 6107537483) (lf 6107537483)) (node (lf 134705812644037) (lf 1022418280415428628) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3154239499) (lf 3522881) (lf 7674728322658879438870) (lf 3154239499)) (node (lf 7583703057) (lf 17046757502) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 8486511180285328752694) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056395) (lf 1022431475763118118) (lf 2056395) (lf 2056395))) (node (node (lf 963870386017198214) (lf 3457393) (lf 8560280130087163756576) (lf 963870386017198214)) (node (lf 135802102669463) (lf 1008901980485435436) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110882003) (lf 9298194953222417596492) (lf 122610110882003) (lf 122610110882003)) (node (lf 974965) (lf 1044959921408114758) (lf 974965) (lf 974965))) (node (node (lf 15100813457) (lf 11678048302) (lf 882809992917844024) (lf 15100813457)) (node (lf 13356277955) (lf 8043591159733843034158) (lf 13356277955) (lf 13356277955)) (node (lf 1135030266232520908) (lf 9372026971011221946454) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16443580601) (lf 7969885229540465754124) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 139269) (lf 3211543) (lf 8117396136133673811988) (lf 139269)) (node (lf 12550791339) (lf 1008918475777507404) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140427) (lf 8486466143189543338036) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805324288167) (lf 103364160151574) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731789) (lf 3490127) (lf 846768000148488224) (lf 2214731789)) (node (lf 12282405043) (lf 1144034161046044762) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434513) (lf 8855364999165921312826) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177933) (lf 124809469362224) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563877015) (lf 3359103) (lf 1044939578161299492) (lf 14563877015)) (node (lf 3825655849) (lf 1144014369366392876) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 9298167932724164952142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056439) (lf 5903597691702104670220) (lf 2056439) (lf 2056439))) (node (node (lf 88255274378863047984037892) (lf 918833288956182580) (lf 127556101046376) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 8043708253324154880046) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555800657) (lf 9372081019704308629600) (lf 53332555800657) (lf 53332555800657)) (node (lf 68727329366109) (lf 7674566188674247294990) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1646725) (lf 3375405) (lf 7969714098252183502870) (lf 1646725)) (node (lf 11142049619144025096206) (lf 1080977169192976462) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 130306155323589) (lf 9298239976024551850036) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960348811304) (lf 124807187529760) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7674638256168252850316) (lf 3473755) (lf 999900283083882528) (lf 7674638256168252850316)) (node (lf 11363716797751741415444) (lf 1080989263820882020) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 132505178595529) (lf 9298140900131284402234) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 107764756799556) (lf 16175194343) (lf 16175194343))) (node (node (lf 1319053) (lf 112155286667271) (lf 882808892869345328) (lf 1319053)) (node (lf 1414197357163462698) (lf 1008919572671741996) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 15101272217) (lf 123159932829786) (lf 15101272217) (lf 15101272217)) (node (lf 2007269) (lf 999881590043754508) (lf 2007269) (lf 2007269))) (node (node (lf 88858040197222780681601030) (lf 1135006071204577332) (lf 1044949475510779984) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 9298140893534214635566) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321425) (lf 1022413881831981068) (lf 15101321425) (lf 15101321425)) (node (lf 1720444884832141422) (lf 855785093800067086) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 999907978457432078) (lf 1597573)) (node (lf 3288670247) (lf 1144014369970962486) (lf 1044957173300133968) (lf 3288670247)) (node (lf 14027399367) (lf 8264979113515059462196) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 124807187382286) (lf 1859779) (lf 1859779))) (node (node (lf 1663115) (lf 3326265) (lf 8560117995003019984918) (lf 1663115)) (node (lf 8781442908838841073806) (lf 15436128358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551566) (lf 117659958689846) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 109412288176133264657432618) (lf 936838889090973732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 3211625) (lf 999906880153747488) (lf 1237015)) (node (lf 31339772796967) (lf 1135039056553410672) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107586579) (lf 138552156323916) (lf 6107586579) (lf 6107586579)) (node (lf 16175194289) (lf 15235530942) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214780943) (lf 139646903238700) (lf 999907980739133488) (lf 2214780943)) (node (lf 1144019321196298414) (lf 1080987063388209196) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 68725718605901) (lf 8265123247394833252438) (lf 68725718605901) (lf 68725718605901)) (node (lf 16577781943) (lf 846777894411108364) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1155205) (lf 3293453) (lf 846764700808249364) (lf 1155205)) (node (lf 12416589993) (lf 1135009369605242938) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 9298086853637220974644) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229124) (lf 1022424877485293588) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113811198713999) (lf 3227973) (lf 8117504223624242528278) (lf 113811198713999)) (node (lf 97318457376912) (lf 1026938369496236039) (lf 97318457376912) (lf 97318457376912)) (node (lf 131406606491791) (lf 8486529194683838267446) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941613) (lf 1022418282294476848) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 3424627) (lf 855780697229885476) (lf 2214797335)) (node (lf 105015642742935) (lf 837768490630152236) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 126457662455886) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 124809469624400) (lf 974947) (lf 974947))) (node (node (lf 11208532131) (lf 1026916379263352837) (lf 122058542874680) (lf 11208532131)) (node (lf 14161600707) (lf 9371756733043346669614) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862863) (lf 8855446081551400173658) (lf 140202833862863) (lf 140202833862863)) (node (lf 1777849) (lf 999920072951300108) (lf 1777849) (lf 1777849)))) (node (node (node (lf 335897) (lf 3326231) (lf 882809990501924884) (lf 335897)) (node (lf 837765199679471754) (lf 1080976069681348684) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140421) (lf 8486484157588052852788) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394310) (lf 1022425977131155478) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 3342673) (lf 846773497706709024) (lf 5436088337)) (node (lf 12550856883) (lf 1035951068658057312) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418129) (lf 119859250413626) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135039063399366860) (lf 124807321944120) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12416458905) (lf 3473791) (lf 8560081975002093977638) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 963872580610506796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061472918) (lf 9298185947122674466894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056419) (lf 7674485122781442850828) (lf 2056419) (lf 2056419))) (node (node (lf 125906229469349) (lf 963869282075574277) (lf 990906279848018000) (lf 125906229469349)) (node (lf 56630687899719) (lf 9298086850338686091310) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401323098192) (lf 9298240002412830916708) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1711436586065690716) (lf 6493992582353198022670) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1384601) (lf 3522861) (lf 855774099220496406) (lf 1384601)) (node (lf 105015240155307) (lf 1144027563976278094) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306155323533) (lf 102266795671606) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145191) (lf 1022425977802244128) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220755) (lf 3277149) (lf 891816091050360864) (lf 1220755)) (node (lf 103915996995749) (lf 1135032459349426276) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085556937) (lf 9371954898024021098554) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 114361826566224) (lf 17114718439) (lf 17114718439))) (node (node (lf 1548437) (lf 1089580) (lf 990895283926433840) (lf 1548437)) (node (lf 12685107379) (lf 14362001452) (lf 12685107379) (lf 12685107379)) (node (lf 1558312547454246994) (lf 138553095848026) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 16443547829) (lf 6789122472035066576908) (lf 16443547829) (lf 16443547829))) (node (node (lf 88859811120685952352403462) (lf 927841584031383557) (lf 1044956072580546652) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 8486529190285791756334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101305049) (lf 124807321583628) (lf 15101305049) (lf 15101305049)) (node (lf 17114718399) (lf 104466222268430) (lf 17114718399) (lf 17114718399)))))) (node (node (node (node (node (lf 155655) (lf 2089201) (lf 891817189354029070) (lf 155655)) (node (lf 100617059360931) (lf 12214919222) (lf 7969930297422576746566) (lf 100617059360931)) (node (lf 4899528773) (lf 9298239972726016966702) (lf 4899528773) (lf 4899528773)) (node (lf 15101272273) (lf 1022438071088152588) (lf 15101272273) (lf 15101272273))) (node (node (lf 1006739467) (lf 3309873) (lf 999890386807996438) (lf 1006739467)) (node (lf 105015240155279) (lf 14630469637) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132676) (lf 7600977392753112088630) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241449) (lf 124809469231136) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161207443) (lf 3490145) (lf 1044938478381236256) (lf 14161207443)) (node (lf 101716973625493) (lf 1080990363332509798) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 9372026955618059157562) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040714415) (lf 124809335242844) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805747853) (lf 125353251864620) (lf 936853187909517360) (lf 10805747853)) (node (lf 9224227824150620029098) (lf 16107044908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967087323) (lf 138553498501216) (lf 14967087323) (lf 14967087323)) (node (lf 7986798679) (lf 7969714092754625363980) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3383707) (lf 999917874062229518) (lf 1204363)) (node (lf 7046766629) (lf 12482723847) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 112162266251316) (lf 15638012101) (lf 15638012101)) (node (lf 64328208785445) (lf 1022435872199081998) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 122058408378390) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 16912449541) (lf 3288719405) (lf 3288719405)) (node (lf 122609573945543) (lf 138550679928886) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941675) (lf 1022418281623388198) (lf 1941675) (lf 1941675))) (node (node (lf 84023517546404981246148614) (lf 3391851) (lf 8560181050895361425440) (lf 84023517546404981246148614)) (node (lf 105015777091763) (lf 1144052852877934716) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 8412724216084984234060) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 1022435875822960708) (lf 16175177905) (lf 16175177905))) (node (node (lf 1318945) (lf 837765197128482862) (lf 999920075367219248) (lf 1318945)) (node (lf 21475295280) (lf 1144039658134208556) (lf 21475295280) (lf 21475295280)) (node (lf 15101305051) (lf 9371954913417183887446) (lf 15101305051) (lf 15101305051)) (node (lf 16577798361) (lf 104466222252044) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 188423) (lf 3178773) (lf 999887088138846228) (lf 188423)) (node (lf 3154485291) (lf 927853682350473292) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 125356405981236) (lf 13893198019) (lf 13893198019)) (node (lf 1892455) (lf 1022438071625023508) (lf 1892455) (lf 1892455))) (node (node (lf 927837190414786694) (lf 3211591) (lf 6493992592248802672672) (lf 927837190414786694)) (node (lf 131953274978448) (lf 1008926169741606917) (lf 131953274978448) (lf 131953274978448)) (node (lf 8781650092566125265038) (lf 8265060181606887161914) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501029) (lf 1022424879364341808) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893717) (lf 3375485) (lf 8117396144929766834212) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 1080962874132037676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 9298122896727891165262) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 124809469689944) (lf 679987) (lf 679987))) (node (node (lf 12013887651) (lf 1080959577141149742) (lf 8560280143281303289912) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 7600977388355065577518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918371161194702) (lf 9298185953719744233562) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1007707) (lf 6493929531958414721038) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187975) (lf 3195173) (lf 999913476418306068) (lf 1187975)) (node (lf 11068532859376786292748) (lf 13825515598) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939109294114947140) (lf 9298167918430513791028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 138003608682518) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3227993) (lf 999895885037305888) (lf 14026940559)) (node (lf 6863008549520194945170) (lf 1135030260460388448) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 138550948364346) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584210991) (lf 1022435875017654328) (lf 7584210991) (lf 7584210991))) (node (node (lf 1794195) (lf 139646903238663) (lf 990896382766972966) (lf 1794195)) (node (lf 12416622761) (lf 927853678659469356) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205854838808) (lf 9372081009808703979598) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 1026919682362613892) (lf 1026919680013271092) (lf 127558248530024) (lf 1026919682362613892)) (node (lf 98531217821732469624815622) (lf 131953073193006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212121) (lf 16845865059) (lf 123710025212121) (lf 123710025212121)) (node (lf 16980353213) (lf 7305658328797149446158) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 548875) (lf 2072801) (lf 122058542530574) (lf 548875)) (node (lf 6715398561535624495238) (lf 1035927978913873974) (lf 8560262136579375169606) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 7600878312461798129716) (lf 5436416069) (lf 5436416069)) (node (lf 8302034753247350751392) (lf 1022399588314824718) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1155211) (lf 3408183) (lf 7674638250666331865110) (lf 1155211)) (node (lf 96218744414351) (lf 15033475168) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 9298077847537477845046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 1022413883442593828) (lf 909421) (lf 909421))) (node (node (lf 10182836929063844724740) (lf 3424613) (lf 972881983854805024) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 1135033558256893959) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855378520966094717072) (lf 9371873843126332932172) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992432) (lf 127555966140515) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14832377997) (lf 131950321729580) (lf 1044939578966605872) (lf 14832377997)) (node (lf 16980091061) (lf 1026938369496236076) (lf 16980091061) (lf 16980091061)) (node (lf 14967070931) (lf 139653278580836) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 7674584201973245181964) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3260681) (lf 6789077440436839301140) (lf 1597587)) (node (lf 11342766245) (lf 1026922978548154426) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 8486421107193269551156) (lf 1663051) (lf 1663051)) (node (lf 107598678076771388835266596) (lf 1022407285298987028) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 3408193) (lf 990896381693231126) (lf 918813498284261508)) (node (lf 3288702993) (lf 17046683653) (lf 3288702993) (lf 3288702993)) (node (lf 122609573945487) (lf 8265123229802647207990) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958059) (lf 1022424878693253158) (lf 1958059) (lf 1958059))) (node (node (lf 819738705199775878) (lf 3375473) (lf 999917875270189088) (lf 819738705199775878)) (node (lf 105015777091735) (lf 11677319212) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788998) (lf 9371954907919625748556) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 132506789224625) (lf 1022431477910601798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6509830169) (lf 927837189810274350) (lf 990895284463304760) (lf 6509830169)) (node (lf 175925618933792) (lf 1144052852273938476) (lf 175925618933792) (lf 175925618933792)) (node (lf 15101305037) (lf 9371972927815693402198) (lf 15101305037) (lf 15101305037)) (node (lf 2007257) (lf 990896381022142476) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1237127) (lf 3293461) (lf 7674638249566820237332) (lf 1237127)) (node (lf 3154468899) (lf 13691314252) (lf 3154468899) (lf 3154468899)) (node (lf 14698504331) (lf 8043744285419708792884) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 1022408384944848918) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3359055) (lf 8117306070738196004896) (lf 2214731791)) (node (lf 3959873587) (lf 1080983766396960858) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 7896134307331279798330) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315497005) (lf 936845487771353136) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893333) (lf 3473789) (lf 122058408493092) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 12214255660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 8412724217184495861838) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 138003609256028) (lf 2007267) (lf 2007267))) (node (node (lf 55528894308389) (lf 1144009971924451374) (lf 118760008024152) (lf 55528894308389)) (node (lf 125907840344261) (lf 8855355985369596788782) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144037465621446862) (lf 9371972933313251541088) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2056411) (lf 6493974567954688507918) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1187973) (lf 3211559) (lf 846764700942467094) (lf 1187973)) (node (lf 26941189349415) (lf 1008919575289135182) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 9371972909123995729972) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 1022413883174158368) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879587985) (lf 3359067) (lf 7674674284960909033504) (lf 11879587985)) (node (lf 11363716797751741530148) (lf 1035953267547095140) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 132505178595533) (lf 9298122885732774887482) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 12752224355) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698373267) (lf 98965106622508) (lf 855785096081768496) (lf 14698373267)) (node (lf 1414197357163462698) (lf 1080976068271767596) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14564384969) (lf 131955757547606) (lf 14564384969) (lf 14564384969)) (node (lf 8389566517) (lf 7231799293808627335180) (lf 8389566517) (lf 8389566517))) (node (node (lf 56628540153895) (lf 1080962875676033076) (lf 972891881472720976) (lf 56628540153895)) (node (lf 118211393167559) (lf 9298122879135705120814) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025179345) (lf 1022405085738827788) (lf 123710025179345) (lf 123710025179345)) (node (lf 1720444884832141422) (lf 855780695753490446) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 999906878945787918) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1135007169977434119) (lf 8560262142076933308496) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 7600896326860307644468) (lf 7047094345) (lf 7047094345)) (node (lf 811043) (lf 1022413881966198798) (lf 811043) (lf 811043))) (node (node (lf 11476787339) (lf 3227961) (lf 7674674279463350894614) (lf 11476787339)) (node (lf 131404458745999) (lf 15301910628) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 8486430115492035936310) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 124807321780260) (lf 909355) (lf 909355))) (node (node (lf 12147925139) (lf 3424615) (lf 7305793446681575456800) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 1144040758250029158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 125358016593996) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 124808529952848) (lf 16175194345) (lf 16175194345))) (node (node (lf 14832607381) (lf 138547391594540) (lf 999906881227489328) (lf 14832607381)) (node (lf 140200551866543) (lf 1135026961187029036) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810525) (lf 138554572243056) (lf 1810525) (lf 1810525)) (node (lf 17114783959) (lf 7231916387398939181068) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 172037) (lf 3195149) (lf 999881590580625428) (lf 172037)) (node (lf 11879653541) (lf 1080966172666970119) (lf 11879653541) (lf 11879653541)) (node (lf 5167996939) (lf 8265069185507607035956) (lf 5167996939) (lf 5167996939)) (node (lf 134705812644005) (lf 103364025933844) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5301723147) (lf 3547567) (lf 8117450180428713984022) (lf 5301723147)) (node (lf 91882494582086001678942224) (lf 981902375571374166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439694991) (lf 8855446061760190873654) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056363) (lf 1022435873809694758) (lf 2056363) (lf 2056363))) (node (node (lf 963870385950048390) (lf 3482023) (lf 1044957170078908448) (lf 963870385950048390)) (node (lf 105015642841255) (lf 1080959575597105196) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 9372026965513663807564) (lf 119311441748167) (lf 119311441748167)) (node (lf 958563) (lf 1022435876628267088) (lf 958563) (lf 958563))) (node (node (lf 123156108083344) (lf 981880385338818606) (lf 936853188446388280) (lf 123156108083344)) (node (lf 13624713411) (lf 8264952088618760306734) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 9372081014206750490710) (lf 123710025195735) (lf 123710025195735)) (node (lf 16443449529) (lf 7969930265536739541004) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 204817) (lf 3227927) (lf 104466222317588) (lf 204817)) (node (lf 11745452171) (lf 1026932874152804428) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 9298122882434240004148) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608413863) (lf 124807187447830) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 3211601) (lf 855775199403229216) (lf 3288473613)) (node (lf 12550840499) (lf 1026943869269082208) (lf 12550840499) (lf 12550840499)) (node (lf 53331750395977) (lf 9298086856935755857978) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484325) (lf 1044959919931719728) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780629) (lf 3383707) (lf 8560280132286187012132) (lf 10805780629)) (node (lf 3825655833) (lf 918836583665713196) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 9371954909019137376334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 6493893502061884063756) (lf 2023651) (lf 2023651))) (node (node (lf 88255274414891845003001860) (lf 918833289090400308) (lf 122058945560644) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 8265069182209072152622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332555800609) (lf 8855473108646722584676) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020088513050675347548) (lf 7969714093854136991758) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1253521) (lf 3391789) (lf 8117288050842128351254) (lf 1253521)) (node (lf 11142328842871013457958) (lf 1080977169327194190) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 114912724033677) (lf 9372026952319524274228) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960214593576) (lf 124807321747488) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1204243) (lf 3490139) (lf 8560118000500578123808) (lf 1204243)) (node (lf 103916265447603) (lf 1080989262411497479) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353743) (lf 8412724206189379584058) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 124807724630084) (lf 17114734831) (lf 17114734831))) (node (node (lf 1548449) (lf 113258623778860) (lf 891816092124102704) (lf 1548449)) (node (lf 105016045559987) (lf 1080977167783411756) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008925627905540248) (lf 125358956118106) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007221) (lf 6051252709085342334988) (lf 2007221) (lf 2007221))) (node (node (lf 88859811084653856798556166) (lf 1144013270325116980) (lf 990910678028746840) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 8855446057362144362542) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025113761) (lf 1022418279878557708) (lf 123710025113761) (lf 123710025113761)) (node (lf 17114783967) (lf 7674674275065304383502) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 7969930266636251168782) (lf 1138823)) (node (lf 3825541159) (lf 918836587491065914) (lf 999920078051573848) (lf 3825541159)) (node (lf 14564270279) (lf 8412553066105004310580) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 1022424877082640398) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 3359035) (lf 104466222333974) (lf 1155085)) (node (lf 8781505959783715651726) (lf 15436144742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920480632667160590) (lf 119858981978166) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958125) (lf 1022431475628900388) (lf 1958125) (lf 1958125))) (node (node (lf 5838675991) (lf 3228009) (lf 8560172043696106668064) (lf 5838675991)) (node (lf 31339772698647) (lf 1144046255673950320) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 139651667968076) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 16846143678) (lf 16175177961) (lf 16175177961))) (node (node (lf 19193397270) (lf 139647037456428) (lf 8560181059691454447664) (lf 19193397270)) (node (lf 139650796044470) (lf 1135030259721961516) (lf 139650796044470) (lf 139650796044470)) (node (lf 68725987057741) (lf 9371927891819419615318) (lf 68725987057741) (lf 68725987057741)) (node (lf 16577650871) (lf 855785093665849356) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1220741) (lf 3326221) (lf 855771900062990356) (lf 1220741)) (node (lf 15637815465) (lf 1135009369000722439) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 9371873829932193398836) (lf 13893214411) (lf 13893214411)) (node (lf 9003074085041039229092) (lf 1022425976996937748) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 113811198697611) (lf 3260741) (lf 999913476552523798) (lf 113811198697611)) (node (lf 131953275027624) (lf 1035945571099918422) (lf 131953275027624) (lf 131953275027624)) (node (lf 8781650092566125297862) (lf 9298194941127789690934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194661) (lf 103365904982064) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410071) (lf 3252619) (lf 7231916400593078714404) (lf 3825410071)) (node (lf 135802505322663) (lf 918833285130780716) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 131955220676686) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 138003609157712) (lf 974931) (lf 974931))) (node (node (lf 11476967587) (lf 1026916381478387758) (lf 1044939579503476792) (lf 11476967587)) (node (lf 14161633475) (lf 8264961095818015064110) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 9298167939321234718810) (lf 122610245099727) (lf 122610245099727)) (node (lf 15638143161) (lf 855765302590472206) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 598041) (lf 3408159) (lf 936853186030469140) (lf 598041)) (node (lf 26941055082509) (lf 1080976068271767559) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9298140896832749518900) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 1022431474689376278) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 3408215) (lf 855780696961450016) (lf 5436219409)) (node (lf 12282388643) (lf 1080987064797626464) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 123157785346106) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1022424879901212728) (lf 1957999) (lf 1957999))) (node (node (lf 14563942553) (lf 3506559) (lf 8560118003799113007142) (lf 14563942553)) (node (lf 101717107974297) (lf 1008908577555300396) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 9371972923417646891086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 999877191997177868) (lf 2056403) (lf 2056403))) (node (node (lf 810740302977712260) (lf 963869282075574279) (lf 122059750867024) (lf 810740302977712260)) (node (lf 56630687883331) (lf 117659421818926) (lf 56630687883331) (lf 56630687883331)) (node (lf 1585320401323098144) (lf 9372026978707803340900) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 14020088513050675347548) (lf 855774098683625486) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1646745) (lf 3359023) (lf 7674584207470803320854) (lf 1646745)) (node (lf 97318524510351) (lf 1144027564110495822) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629957) (lf 8264979114614571089974) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257865) (lf 1022431475360464928) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3342685) (lf 936852087324147744) (lf 12013707411)) (node (lf 103915996995733) (lf 1135032458745249799) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579145) (lf 8855464078357723643962) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 124808529936464) (lf 16040911055) (lf 16040911055))) (node (node (lf 1810581) (lf 1105964) (lf 122058408591408) (lf 1810581)) (node (lf 12685107371) (lf 14630469676) (lf 12685107371) (lf 12685107371)) (node (lf 1558312547454246986) (lf 139652607492186) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 2023543) (lf 846764700271378444) (lf 2023543) (lf 2023543))) (node (node (lf 96218610196643) (lf 927841584031383559) (lf 127558248546408) (lf 96218610196643)) (node (lf 8486466154191170060422) (lf 9298185929530488422446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 1022424876948422668) (lf 123709890961569) (lf 123709890961569)) (node (lf 17114587327) (lf 936852086116188174) (lf 17114587327) (lf 17114587327)))))) (node (node (node (node (node (lf 548871) (lf 2089185) (lf 936853185627815950) (lf 548871)) (node (lf 127005338427555) (lf 1008906381015384118) (lf 999913479773749318) (lf 127005338427555)) (node (lf 5436416071) (lf 9372026949020989390894) (lf 5436416071) (lf 5436416071)) (node (lf 123709622460577) (lf 124809469067276) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2885787659) (lf 3375413) (lf 846773497035620374) (lf 2885787659)) (node (lf 131404458762415) (lf 14630821978) (lf 131404458762415) (lf 131404458762415)) (node (lf 8117504253868195217548) (lf 112162400469046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145161) (lf 138003608764448) (lf 16175145161) (lf 16175145161))) (node (node (lf 1466515) (lf 3514795) (lf 882809991307231264) (lf 1466515)) (node (lf 134702591025317) (lf 1080990363466727526) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353681) (lf 113263388508236) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 14899708003) (lf 1974385) (lf 1974385))) (node (node (lf 12684894357) (lf 125351036813319) (lf 972881984928546864) (lf 12684894357)) (node (lf 12685107381) (lf 16912449580) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 139653010145376) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986798647) (lf 8117288045344570212364) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 3178761) (lf 999920073085517838) (lf 1335435)) (node (lf 3825606697) (lf 12483354682) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 8043699249423435006004) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280644) (lf 124809469083662) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797121270329483268) (lf 3522875) (lf 882809990636142614) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 16912523388) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967751) (lf 139650191573046) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958115) (lf 103365233893414) (lf 1958115) (lf 1958115))) (node (node (lf 118207768879251) (lf 3457387) (lf 8117504229121800667168) (lf 118207768879251)) (node (lf 101717107957927) (lf 810743593928343596) (lf 101717107957927) (lf 101717107957927)) (node (lf 981902380672499858) (lf 8486511192379956658252) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 1022438074846249028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 270361) (lf 837765197262700590) (lf 104466222612536) (lf 270361)) (node (lf 21475295264) (lf 1135033558256893996) (lf 21475295264) (lf 21475295264)) (node (lf 139103053766861) (lf 8486529212276024311894) (lf 139103053766861) (lf 139103053766861)) (node (lf 16577798329) (lf 122058408296460) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 319495) (lf 3195157) (lf 8560009907512451268628) (lf 319495)) (node (lf 3020251171) (lf 13690830853) (lf 3020251171) (lf 3020251171)) (node (lf 14698537163) (lf 131953475846196) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 1044959918052671508) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927837190347636870) (lf 3293511) (lf 846766900636844064) (lf 927837190347636870)) (node (lf 1466419) (lf 1008926169741606919) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 8855355991966666555450) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693613) (lf 1022425978875985968) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825475609) (lf 3391869) (lf 8560118002699601379364) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 1135006070465789996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 8265123242996786741326) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 138003609223256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8338730055520019054755) (lf 1135002772535476270) (lf 107764891746372) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 112161863598126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1008928926708973774) (lf 9298194960918998990938) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 1007675) (lf 846759202847375374) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253511) (lf 3260709) (lf 999920073488171028) (lf 1253511)) (node (lf 11068532857727317475340) (lf 13825531982) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939107644646129676) (lf 9371954894725486215220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243941) (lf 1044959918186889238) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 3277145) (lf 8560081971703559094304) (lf 10805715085)) (node (lf 1482805) (lf 1144037459110920197) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 139650460008506) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735143) (lf 1022438074040942648) (lf 8523735143) (lf 8523735143))) (node (node (lf 1532043) (lf 95666437472300) (lf 122058542727206) (lf 1532043)) (node (lf 12416622745) (lf 13690830892) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 119861129461846) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9224480056518695862450) (lf 5903633720499123699724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1368103) (lf 1026919677798285319) (lf 990899682912469060) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 138550143057966) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212113) (lf 1022395190134030348) (lf 123710025212113) (lf 123710025212113)) (node (lf 9335178535360133824700) (lf 7674593210272011567118) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 286739) (lf 1974497) (lf 1044939576684904462) (lf 286739)) (node (lf 8486285992611741450374) (lf 1080963975053443126) (lf 999920076843614278) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 100067638165556) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 1022405085873045518) (lf 827491) (lf 827491))) (node (node (lf 11476770955) (lf 3424567) (lf 7969786155846221561878) (lf 11476770955)) (node (lf 105015105904783) (lf 15033171975) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 113261912113206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893003) (lf 1022418281489170468) (lf 893003) (lf 893003))) (node (node (lf 1243006692703223812) (lf 3457381) (lf 990896382364319776) (lf 1243006692703223812)) (node (lf 9002857885867424759972) (lf 1135033558995271782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609906966672) (lf 117661435084876) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510795824) (lf 127558584074344) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832607393) (lf 131948911886343) (lf 7305793455477668479024) (lf 14832607393)) (node (lf 138551150198964) (lf 1080981565829988396) (lf 138551150198964) (lf 138551150198964)) (node (lf 14967070923) (lf 131956831289446) (lf 14967070923) (lf 14967070923)) (node (lf 2023639) (lf 7674593209172499939340) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597603) (lf 3293449) (lf 855766402504769556) (lf 1597603)) (node (lf 11879653543) (lf 1035930177802911802) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 8855355988668131672116) (lf 5302231115) (lf 5302231115)) (node (lf 130307766132933) (lf 1022408384810631188) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1171471) (lf 3473729) (lf 122058542596118) (lf 1171471)) (node (lf 7583703085) (lf 17046741118) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 9298140897932261146678) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859787) (lf 1022425978204897318) (lf 1859787) (lf 1859787))) (node (node (lf 963853893275631750) (lf 3408241) (lf 8560262115688654241824) (lf 963853893275631750)) (node (lf 135802505339063) (lf 963865983540641836) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557713788950) (lf 8855464088253328293964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16174948529) (lf 1022435875957178438) (lf 16174948529) (lf 16174948529))) (node (node (lf 6509830161) (lf 11677319173) (lf 122058408656952) (lf 6509830161)) (node (lf 1597507) (lf 7527082325669036064814) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 8855473100950141190230) (lf 16980386013) (lf 16980386013)) (node (lf 2007225) (lf 122058542514188) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1368199) (lf 3326229) (lf 999895884231999508) (lf 1368199)) (node (lf 3959808043) (lf 981896878013235276) (lf 3959808043) (lf 3959808043)) (node (lf 8043708269824413548682) (lf 8265105214304626065460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777095) (lf 1022413882503069718) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473615) (lf 3408207) (lf 999889287967440928) (lf 3288473615)) (node (lf 3959840803) (lf 1135026961187028999) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434569) (lf 8265069188806141919290) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177957) (lf 1022435874480783408) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805780631) (lf 3506557) (lf 936853187104210980) (lf 10805780631)) (node (lf 1515577) (lf 1008906378532012076) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 8486511193479468286030) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007251) (lf 1044959922884509788) (lf 2007251) (lf 2007251))) (node (node (lf 55528894341157) (lf 819754097288069172) (lf 120959031279708) (lf 55528894341157)) (node (lf 918844288368394372) (lf 9298077843139431333934) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1144036915530088654) (lf 9371981940512506298464) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 2056379) (lf 846764700405596174) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253509) (lf 3309863) (lf 855771900197208086) (lf 1253509)) (node (lf 26941189349391) (lf 1026933973664432206) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849485) (lf 9298194940028278063156) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454227497) (lf 1022418281220735008) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14027071633) (lf 3391835) (lf 7969822190140798730272) (lf 14027071633)) (node (lf 11363716797751741530132) (lf 1035953265466703879) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912858316945) (lf 9371909862027747311674) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735087) (lf 15235268796) (lf 8523735087) (lf 8523735087))) (node (node (lf 119859250872458) (lf 100064484048940) (lf 8560118009296671146032) (lf 119859250872458)) (node (lf 172631513325618) (lf 1144026463994478636) (lf 172631513325618) (lf 172631513325618)) (node (lf 14564384921) (lf 138552827412566) (lf 14564384921) (lf 14564384921)) (node (lf 7852564533) (lf 7674521151578461880332) (lf 7852564533) (lf 7852564533))) (node (node (lf 56628003266595) (lf 1135006071070359604) (lf 990906279982235728) (lf 56628003266595)) (node (lf 127007486189767) (lf 8265123225404600696878) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101321433) (lf 1022407284762116108) (lf 15101321433) (lf 15101321433)) (node (lf 210015244730486) (lf 7674638246268285353998) (lf 210015244730486) (lf 210015244730486))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 7674737325460087685134) (lf 1204357)) (node (lf 1384489) (lf 1135007170716205110) (lf 999920077514702928) (lf 1384489)) (node (lf 7047159881) (lf 102266661453876) (lf 7047159881) (lf 7047159881)) (node (lf 1876195) (lf 1022418280012775438) (lf 1876195) (lf 1876195))) (node (node (lf 13624270987) (lf 3277113) (lf 7969822184643240591382) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 15301927012) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920481182758551622) (lf 9298086854736732602422) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811051) (lf 1022424878559035428) (lf 811051) (lf 811051))) (node (node (lf 12147957909) (lf 3457383) (lf 7674728328156437577760) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 1135039055815114757) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107619411) (lf 126457528238156) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 124809066823768) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832607373) (lf 138546786959367) (lf 8560172052492199690288) (lf 14832607373)) (node (lf 140200551833775) (lf 1144034160575987756) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332555817037) (lf 139654083887216) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783927) (lf 7674638245168773726220) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 303109) (lf 3244301) (lf 6493974571253223391252) (lf 303109)) (node (lf 12416524453) (lf 1080966174210916410) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 8412643138097551884340) (lf 6107553867) (lf 6107553867)) (node (lf 128108474179749) (lf 124807187431444) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5301985295) (lf 3178821) (lf 999906879482658838) (lf 5301985295)) (node (lf 132503030849705) (lf 1008923973335646294) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609439662223) (lf 9298167919530025418806) (lf 122609439662223) (lf 122609439662223)) (node (lf 1663147) (lf 1022438072832983078) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 3539313) (lf 6789194542823244169252) (lf 1253401)) (node (lf 105015642841239) (lf 1135002771930857516) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 119860592590926) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 1022438075651555408) (lf 958547) (lf 958547))) (node (node (lf 2617548835) (lf 1008901982968873006) (lf 972881985465417784) (lf 2617548835)) (node (lf 14161584323) (lf 8412526041208705155118) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 8412724223781565628506) (lf 123710025195727) (lf 123710025195727)) (node (lf 1908953) (lf 999913475881435148) (lf 1908953) (lf 1908953)))) (node (node (node (lf 335889) (lf 3277079) (lf 936852086518841364) (lf 335889)) (node (lf 12550758563) (lf 1026932871938015239) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 8265123228703135580212) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 124807321665558) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3244369) (lf 999890387479085088) (lf 5435957261)) (node (lf 12148170915) (lf 1026943867054456839) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 9371873833230728282170) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 103366441852984) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393365) (lf 3408255) (lf 6789194543922755797030) (lf 12416393365)) (node (lf 3825639465) (lf 927843783054671916) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 8486529207877977800782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 846754804666581004) (lf 2023635) (lf 2023635))) (node (node (lf 99517145063587) (lf 12080021509) (lf 122059079778374) (lf 99517145063587)) (node (lf 1026932878649892996) (lf 8486430111093989425198) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555735073) (lf 9298194966416557129828) (lf 53332555735073) (lf 53332555735073)) (node (lf 1711436586065756268) (lf 8117288046444081840142) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1384593) (lf 3440941) (lf 999887088273063958) (lf 1384593)) (node (lf 11142328842871013457934) (lf 1135020364721520718) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 130306960662733) (lf 9372080995515052818484) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404901) (lf 138001461280800) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1543675923) (lf 3539291) (lf 104466222415904) (lf 1543675923)) (node (lf 101716973740197) (lf 1080989263955099748) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573265) (lf 8855446063959214129210) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 108864268427334) (lf 16175194319) (lf 16175194319))) (node (node (lf 1810593) (lf 113258757996588) (lf 936852088397889584) (lf 1810593)) (node (lf 12819341499) (lf 1135020364117164076) (lf 12819341499) (lf 12819341499)) (node (lf 1794139) (lf 126458467762266) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 6125039685380314759180) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120682653817520134) (lf 837769595174993974) (lf 122060287754328) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 9298167915131978907694) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101321377) (lf 103363489062924) (lf 15101321377) (lf 15101321377)) (node (lf 17114783935) (lf 999900281875922958) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 8117504219226196017166) (lf 1204359)) (node (lf 7046766631) (lf 927843786880041018) (lf 8560280160873489334360) (lf 7046766631)) (node (lf 15638012103) (lf 8855274923874838855732) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 1022425976594284558) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3391803) (lf 936852086653059094) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 16107044869) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 123157516910646) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941731) (lf 1022438072698765348) (lf 1941731) (lf 1941731))) (node (node (lf 3691175955) (lf 3309929) (lf 7674737335355692335136) (lf 3691175955)) (node (lf 11437512781245968695334) (lf 1144052852273938437) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14430134467) (lf 8486466156383682871372) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 127558584090728) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 19193397262) (lf 810743599498428462) (lf 8117504237917893689392) (lf 19193397262)) (node (lf 139650796044462) (lf 1144037459110920236) (lf 139650796044462) (lf 139650796044462)) (node (lf 1567305453124927564) (lf 8412724221582542372950) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2023657) (lf 7231952416195958210572) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1351813) (lf 3162383) (lf 7674566191972782178324) (lf 1351813)) (node (lf 15637881001) (lf 1135009369739460666) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 117659824472116) (lf 13758980291) (lf 13758980291)) (node (lf 8707908163813707907236) (lf 936830092997951508) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 783705509597364358) (lf 3293509) (lf 999917874599100438) (lf 783705509597364358)) (node (lf 1080961229026295952) (lf 1080981567373705302) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8191291231262545068174) (lf 9372080996614564446262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533805) (lf 124807187660848) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972893719) (lf 3449251) (lf 7674638258362913259556) (lf 5972893719)) (node (lf 135802505322647) (lf 12080021548) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 138552290541646) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 1044959922079203408) (lf 974899) (lf 974899))) (node (node (lf 12013838499) (lf 1026916379263352839) (lf 7674728341350577111096) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 102266258800686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612375) (lf 9371954915616207143002) (lf 140202699612375) (lf 140202699612375)) (node (lf 1108019664322756792) (lf 7674512145478718750734) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 598057) (lf 3490079) (lf 122058542579732) (lf 598057)) (node (lf 11068262641749675245580) (lf 1135019265209892940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132727140365) (lf 9371927873127721943092) (lf 51132727140365) (lf 51132727140365)) (node (lf 8781695141208057757862) (lf 1022435872735952918) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731956877) (lf 3424599) (lf 7231916398394055458848) (lf 9731956877)) (node (lf 12282388627) (lf 1080987063388209159) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 125356808634426) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 1022425979412856888) (lf 7584211047) (lf 7584211047))) (node (node (lf 14564139161) (lf 3539327) (lf 104466222465062) (lf 14564139161)) (node (lf 12416639157) (lf 1080966172666970156) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 9298194954321929224270) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 5903624713299868942348) (lf 2056371) (lf 2056371))) (node (node (lf 1026913085091496068) (lf 981883683873701940) (lf 990910677894529112) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 119858445107246) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401323032608) (lf 9372081021903331885156) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 16980549869) (lf 7674584203072756809742) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1646761) (lf 3408175) (lf 999889287296352278) (lf 1646761)) (node (lf 105015240155303) (lf 14362001413) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 8855274924974350483510) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257833) (lf 1022435873407041568) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161191059) (lf 3318163) (lf 972880884343177248) (lf 14161191059)) (node (lf 99517816152213) (lf 1135032459483644004) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 9298185936127558189114) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911023) (lf 118759873077336) (lf 16040911023) (lf 16040911023))) (node (node (lf 1548429) (lf 119855827861548) (lf 1044938479454978096) (lf 1548429)) (node (lf 12819325107) (lf 15033172012) (lf 12819325107) (lf 12819325107)) (node (lf 12765696388745191374922) (lf 125359358771296) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8523800679) (lf 855771899526119436) (lf 8523800679) (lf 8523800679))) (node (node (lf 100616656707747) (lf 927841587856785462) (lf 7674737355146901635140) (lf 100616656707747)) (node (lf 8486466157489772093574) (lf 9371972905825460846638) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15101305041) (lf 1022425976460066828) (lf 15101305041) (lf 15101305041)) (node (lf 9408965512754617893054) (lf 972880883135217678) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p39975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e569ca882aa72f104c0a485d90ad2139c4729395927a235a9c9cb01160602029c8c0e501014e3e91883a4a71b057c040538b84920dc29c4c6f905394e1e09e814b0a5d4dee1b8937b0b014e1628e83bb07f14e0e1a6834502020544097538181de06d403e8510a6ff05d40c1910ea6fb0b8c1709306a6f7229c45a88f6a6b71e249ad47f18f8a1fc29bcd22326ef03b40da48df927e237a469c90711a54dd60788080a6e722d44534917926a245a9b8c2a504ed4dbe1fb865a92a7254c44e87ed8f861fb439f836ca6db25149b5c95512a61faa9b4d26912894d9e38682a305314b663e392d88aff1f1c91a836f0d3215fa9b2c5170af14d8e3e3857c91db03c4289807f0589209647681ab104a24042ef53619292240a9afc7cf0e06163c35c48cd92aa2332440c61111014d7607180c0a6b7048c191535987be19229abc90525f94d56333870ca6a7048c856535189da13029a7c2a507514d3621e8484a69710940405349a582018244ac93d1129226647f8898a68f145c2975345904a21ca93cc6e124f1249e493869aa643111c99053438f821e043f7481d903a251a9a0c4cd0e1d4cfe27f848aa5d71f1421986c925d54cf612986b8a6774c1c35c52798f8a241493c92fca63f4c7c46f53398f9e094c1ca8703070a1d643ff533791560ea293cc8ed0fd620943999278a66b255447652fd8f8a15f42bd869325f94cce3e187f0a66306ac2ef532f87ee48a2996c6ed0fe14cae3e086cb054a1f6c994c3a9264f251c4a488aca4eb048c85749058f82254c4ab8825103a25144779274904320844825325820204d2160c6e124e50af616080770579156e0fe82a08aab156c3ab8554a6471bbc93953218dee1ae298fc93f12b14c76224844500614c6e96e9316a6330fdc3cc8663098e12f414880e5017d4c5e3e1877f0dce1fb2326c6110c994c5630c86fd07ee1e643315313846608b431e53118c3218741074923904a248c34d530f8d3625144aa892291eb208447a52ed8f9e4bb23eac7c326161f54986c945104a23b44a99258a61710dc37687c30e661cdc3f5850f0af14c264a488eea60f110c21f80308a1f143c477530581360ef40848030a6071b0c4a98825125a4c06157870ca5ff24544ac52fd8e7a1faa97dc61b0c3a00c297cc7810fd5232e49a88caa5ef132426152f58e1a4bce4a38949125d4bc6917892ca5df1b0c96d870d10fa255449652ed87161f9a975c957103a23bc4a98825128a166c3ea87370af14ba637087eaa5cf0abc38752e58dae1ae2971c6170eee1b5431e52e184a60a7296fc0af09814b769678952903f1f0c40f4915927e245296dc245054e09d2492c9250d3522061ef864c903f09143f9895b103e22041528274a5b30b341b652d78d32126a96ac15302591fae3e187eaa5a7093c1548274a5a323b4967c95512894b3649a8880a597220449a895aa593031c062802500ea04ba963c20d0dfe0842962c0f902314b0e0308897258324ac41652bf85be1d9c0828346a57b0ecc1fd4317807e08b40dd81e0861b0c343a88316a57703fc07e8766a5730b541c252b7825a1e7409752b585a60d1a914c79b2451129e20d84a70a194ace3ac87650aa514ee299853b0ecd4ac695890d90456439a958c227045243d2957c1090b1a149a956c03d02ae020294ac655083e4a52955c6190cae1ae2954c1bb03bd4a9e3ba8310a54b44242059112a23b4a9488e840d2255445688a9125080a447288ac40b08224452145c28b0702070412d52a5882a104488b5227a44e4a8c1ff83fd094a0ecc24252a38832106c24252278962489a950c6fd253f10f435c4001801a00041e15295809e4a5294ec229044a431294dc3990e060e7294cc17902fe40ea94bc4410d714a56108802f07f9152e2a585450ecd4a4e20d84a50a214a46028841f01014a3e33c81e0a51b1ff4872528b8c321f2c3c98766a5130da4943c77506294a160b8817506294a0e0c2818b062921964a18864a4ff08b493f528182b606d293fc04f0376084293ec00d0006000403083e1104e230e4a088c2a4f713ec0405279928a1f7293bc7c1113a22944128821128a23d493ac57b0afa1cdc34787dc8aff1d142bf52738f861e0c3f9527188520202926c7cd0b6e4932937c0750ae949b638284c6a4d71e3c2b68552a4d3255444e450f903a255a284c50900f2143a933d1c71f4a11748e552658996177a931c7c30dde093c3f8924906e14906307876f0d8e4902930c351074d497e16a8314a4bb185c31d525b8f3a1d9a92cc7c30dda10dc3f5873d0af1495e15288b392be0ea4411c823116549569178900a4a7048c0ce5251879600c2927c7cd0a3a16f4926c4470b25492e3b686cb0fad49163e1924a913f1f0c9228825128a48fc44f881d12ae492e3f787f10e661a343eb523f86de1ce491f524992ae491e4a4889ea48b1f0c44e895306de1cfc3f7524385960db2920c1cf0c5948fe1b886910fad48f63e188ed11de209440e894512ae1f5434687eaa4771f0c3f78957103a23bc21986cd24761d042bc523b8f861bbc12287ed24731a6c4ab89259292249291bc3b308321dcc1e952358f8a0dc2919c2a50dde0e943f69231915648be4aa8952a45b1b2c3ed522b8f061fba914c6190dfe082c331522787721002912c7970ffd355e36f86e31aad488e03a807b0589) (q (ReplayFast.packedGroup 6 0xf121e1c03907850f1e01c83c6814b00cc05240a180660282051c0330145029e01980a6824b01140924111806a044205cc043017107d602381f483ef011c0fb41f3808e07ca0fdc04703f5044e01a8112879300e41e441f9808e07e2087c035021d0f8e02483e287cb01241f243e180920f821f4c04907d10f9e02483e68fdf1f0c3f7464b8c22192a43ac94910e9242e4a4890a920f255448840139256004a45ec92b1179219e4958866907324ac41c48d99256236240bc93d102d22ee49e891c916b24f445d4855927a2152424c93d109121ee45a887a90c322d4430485f920e217a486c935124d23fe49a8932911324fc44448fd927e2432454c8a911f9230645488c091d722a449048db915223aa464c8a911b522e645488c8910b23fc48f486f91fe2212435c8ff10dd21a647f8868902b250c40a4831928622e2409c941102520be4a0886a8d3724a434d406190620182414c82f00c1209e41480609033209c03040139032004a40dc81b0025205e40b8012902b205400948a7914e22d4a26c95f0fd5512e1b787450f860dc434c873f0d2a1fac477c957129223bc2c0532d8f864cb21b7c7c706dd0dce3e383728fbb1f043ee47db8f821f6a2bec7c50af916063e285808af31f142bc457b8f8a15ea314c60f0c5118ae307862a8c5b183c316543180a250c2a19c051286550be025942ea5ab013496a535d80964d729eac61927a950862769420a80f1b4ca03538580a24e1295bc04d256d4b1e02792c6a627185c98952c5807a4b1295ec05125794c960269324a8931bb497c52b98f9e4ae2954c22d25510a2e04c828aa52b08cc94a420d809e0832107c04f041d08460278210842b013c10a43fd80a20ff2200c05108010fee02883fa87f301441fc43ff80a20ffa3ffc7cb0ffd48963e592248427013c10941df807e077a2c9c7cd0b25071e30e81c6877f186c1df40c38096030a063c04b018d198e30c8662825f01340974131809a04c209ac04d026904ce0268132818b012c06240bf809602fa060c04b018102b601d80ac823300f408c412d809a04b231ec6170c79190630b86408cc31864330465f8c32197a32ec6190cb9196e30c865a83bb00fc0ee41e5807e07920f0c03f03c1078e01f81e287a301041e843cf80820f3a1eac04107a90f4e02083d287af01041eb43858f9e0e12925c7c1249518fe30b863e8c87185c32147e78f921f9aa1ac04b286918ee367863aa623013c9885237808248da409c8130025511e2f88574a88b02fc04a9443812e1ae2086c061021a211c4144c05980a0aa41578b36980b30141528ba8a8830ff430d83bb0ecd50fe358825904ae1d9ca1ec51f0a4200c29e0c14500724f02a1dd15922d60c7484354398332023405654378dce192aa1ac0e5094650baa19c49f28630ee41fd542f812e0302a16c25307220a72a15c04b009e0a6a9fac61904164fd2a14c6c7039e09829b7c78f0dee186433d936ea7474e8ca13c0510aa9509621784cb093536c63bf87811b61506e1b1941aa8470d8c0948348a83b04a4a0e53a38f1e15542ab83bb07f515c62b893a2a8431bdca0fc43d098550762b78554a8370d840405065a19e411417490f2a0c741947e0849520c547ae80691f1092a47aaa0cd1091fa212548855417809a013c1a6541584924b649f2c8a7116a4f92a08c6110dd61e1ca0854138ed6093c9a25361869e0bb24a3d361128d50460f8864aa68b1bbc4a9c7c112a522769a2889ca81f1dac36287d78f821f5aa06c61927e9502e2cd8e9ea8130bb4130888b10f324d443c54078076010427f848ea80b17c40da5403807a00fca00ce371d260ba476c53ff870e4ff601e803f27f71dd492f53f9a4620e9a9fbc24f25b11f663e087d8a487093c92153f58cf61e349ea52cf8a2e15ea4a9c7d7259e254a9f9d3f323a5234649a88d0a7e7188c8e353f183560e9a9f7c95110460e9298dc7c126361f5a9f6c5350ecd243e0e7890ea7c3073c9f053eb85ca1d9a9f4c9ef27b71dd49ed53e785aa0b1c51d836d8f8e093c1b653e592be4c5a9f1c2d5070e0c52487c6c70c1e1dbc16483510c520bb4487893511154f863b7860f0d8e0a94122862904c2243449f8876a7a30a949e853df85920d4418f53dd854a26528d9d2cd1145416e82d82e923654f6e01e803f05a64f6a43ec95510f94f6e1af8312a7b3086475c53b780c24edc05353d780da01c415d53d58de619729e9d26911554f4612282748c77185c31d53cf85b60d1231dc7730d0218ea9e6c935121d4f2e3e587cf050a0e7a324c6e70c9120ae49e882b00c113962729395a72a01829e4c76b0d8a183c18981c90c521f5c9e3c90d127e252a9e2c15101014f0e13f820e90a3250442853a38ae6020249cc15b27451d1e4a489390e8d1f562cc87d4905b20b403053c1a776043c9dfc8e3108f250c42353bd8b3634b29ddc40f0ad14ee603080a1276f20d441453b58b32166c68953b39af636142cb8d1a8a0f141c04053b186422564447c93f111d4ebe3b7893b927e24ec3a348e5927a239241fc941107d4eb61ce82988fe71dfc373855907b21fcc97f8648a757092496c53a98f961f342e453a791aa20d64a18834a74b05749d1c0ed01014e860778080a73f01840e98865105120b6416810f1256212a9cec409273715a4960c0612582239a9ccc06109ce) (ReplayFast.packedGroup 6 0x19263bf931725fe1922ab5c24f04ed5586142956126321224ab4c08b017d4c6620c9318aac308ec028843d2aae0fb404081510aae1d3c3b287612ac125562f485b912a9559e0db81d0aac3152caaed56309851f863f08777171b0f4c242454580a2191427686d3087a555c37b834f1016203c40287b90f5e1cc4151955d171a1514a0d83ed2ac1151621e86d309da1bdc03c80e301d20ae4261848926320ecc2a24b8daaba0d8c27686f70da61cc411d8051087a555c5c683f107da020407180e90572130c24485458a8a0e7caa7861707a555963b68c58971b191427686f70da61cc411d834f2aca0a8c322843d2ac6130c4aa85951719559692e94832631558e14280e30575557627686f70da61cc4151843d069e5574a4183ed25461654ab08b8da7de1f6ca0786cb171955866da8da3262e257c411955f83560eaaaaec3a104f60e7421e87cf0d72186c30b83d3087a556e242955983021222aabc04100761222aaac32b04fe533a258c5850961554e37684cb2aa306ac9999255a4aa177aaa7c7cf05b6496aaa6c14f0265551607080c4896312c46bc55418dfa082433155238dfa1ae2a6ec6ef0fd552c616d83469a07094ca884c01844a4d22258c59529ba16c4a5888f512ba23dc9b994dd0b5e30042ca9541096224d4a928baa896315dc2e585c919ee3414aa28921262e4ccc2588ca31a061bbca91554b9072212aaa4c07505853006a6e85af1801551e1dd852698035504a6e85770b2a17242e585b1180252c62be84331a3130061c587c90b2a23d44ae87e10f1e365c4909333262e1fbc65186dd0dde1cf416d953d2a8e270c4e28c010c320fdc33194b10ece0824982554785b62b745708dd12a7e4ccc1c886ef17e955163f7873d2961550e09187890641550640094dcaa7f50fc1c2553d85b60e44a9a553b8f021fbaa98c6c90fb55476080812ea9bb3654a98859529ba5472a9cc73d0d2615e2a6ed5310b2a5372190c35105920c82a98d5311b2954de12294e0aa6b060ca39553191ea253ca98553386be545aa98c5952a1554be4ae894f2a5b4ccc3f7868d0e661f72a95c1ab24a554a666984cb198d549e16d8766aa4b23dc47a937312ba546aa91d2291781548637e879907ee196aa8fc1cf0ede18a2a8ed3571b2d546e99987ef0d2a1cfc1b955198dde4ccaa8bc2d3254d54563d5865aaa0f0b4c1af830ea9bb541ca6e857aaa271c0c1ca87feaa230e1c95c550f985e132c61c550d8356360aa85c92b1709542616a943f2571127621b86f10939541e2be84371a7954161bd8766aa074c7435c55018fba53fe96e87eea9fb1e643b354af8dfa52baa7dc6d729f31dec92e54f78ee652a2a35c76d28d553d60c18384a9e71e3433154f18dde3002a77c6ed24e551563649454a9db053409654eb83e209d2a74d2ff2821539e48287eea6b31bc49ac54e58cca1972a71c76d0fb1538605b86f104ed537e166935aa9bb170ca6dc5171ad94d1e0918789268d5366166836ea9af49dc1b754d582a604caa69c0e70911534621e85c6a99f08c410954cd8cca18f2a65c6990b01532603a8512a98f0b5418850bfa17e066c81254c5829e04b2a61c6d707a5530638286b8a97f0ddc1ce54bd85aa1d9aa5dc7d92973251c2ee5395a72a138aa5bc8f512ba1fbaa5ac6c50ed61f72a59c5b10fcd52c60d5857b11ee23d499a886112ba24040cf93172666177c0578d8f0dba13241fb84c0a88b1104a2254a98f1a52a2a57c3f7097952b61db83cea6db1b2c3eb523da47a15e4347869326da1f7298fd31f0a5d52ae91785790d261faaa54c6792625527e47a857aa627196c330869d0dfe4c4ca4f820ca94f4b743eb54a5928a48bc99954a38dfe196aa50c1bf03b9527e0dd863ca93b0b2ca4c549b87660fe2a4cc7d7292f4da41b754958df61e4c20e842b0cb5524e119820ca923253c3ee548f82ae0da2a46d3090af1522e3ba8368a9130f0c4608060a90f0e2c1ce5485a5321302a41c6d7079a4972a32c6d528c9520604980bea8ff0404a3ec151025951ee911947984760da2a3bc82910d607caa3ac29d053e0944108547384a60e12a38d4550af951be165836ea8db024c063546b8d961f72a34c029017d519e0928851103151963bb925ca8c7024c9ae546181260302499c597086624caa2fc597289d51762bd927728b74b4491954598b3a515e36487dca86f111ca1b5455a5a21f72a29c0e50189514648193090af5513e2198578a88b168c2c954378b4a164aa11c1ab0bb94f2611a81e4a78708f434553b7886e15e29cbc02d02594e2e080812ca70715542a9852102594dee2da851d0b254d9611a81dca6bf038c0625359848a243225fc6ab097d4c661d983fc823b0474090881310311fce3e187f2a5df1bf498c52db80664eda967c7c127914b26129935ea55f1f1c9bd528f846e4a3a94cc04b2889490ea0b9382a47f0a9c97752338f8248fa916c7c3246548ae06d9396a44f1e149ac481f8dde207a4aac051244d2526308943692871e3ca1149418f8e490a324c6110c9124fe02793c2927308ec49c493d8f864b3a49ac7c7271524ce3e2936492571f0491649298dca4b6a493c04d2591156e128855a92431f0c915491f82e64a6248ec533255d244607482c486e31f1c1b846278c1e189a0e9c03703a5075601b81d483a300dc0e843c58072))) (q (ReplayFast.packedGroup 6 0x1bec3ff42b5905221bc15a4863808e00dc0db939f03ea20bc43188190cda074aaf3c3c3118220f2af2c0f10a25578e0758510abc301fc03d8574abbf0d2c289554980f65522aeec15d0369576e41b80a2a83f1c04a0f55d98d3a1aac24555d7a44606d2aeac07d0369574e460884eaba349a4ae7c8ab074d4e7e01b86690cce4e7aae6c07f00ee1442ae5c07b0369572638382bcab071afcac155c7881620aaae2c07f0585570e93093272b831afcadfc76d0fad56f6169957aab6f1e6c37f820b0cb955761d6870d08f723fc457446b8ef21f9a1a5c46b08f61ae21a1c34b0eb20d0a952c14501ee14ac0924e778a7215d242cc0df2ab90296052910d10b2100c73b9113254a1054208910b220e0ecc1e795b70aea13ac1fc55bb820e1d9aadcc0f7021d56de052910d0a724442adac1bf03c10c2e11c802b25760c2cad9c63503c1213602e805900be0744434884d107656c60888009014156b62a0812eab3f1b5cacec7730c79566e2948574aa970ccc194876686730ce43b34e77814a1edc886464faa96043a052c4130812442c88480a501ca3f44327959f2b39193e209910b014a03ac7bf80e51fa203c486e8077081e441c20491090766105c88984031cea39dc228846908e613bc1fd86450c9e195435c90d52b3656c40db90c92b5318dc1e9559b84ba432431b934b837a077a052d59b20de103c883840922120ecc02884132216105c8898859080639d473b934b046608e411f823d21aa432487590dd036e0c74acc845108ea11a42398f7f04ba02947e884a907f6193cad686b8814b016402f8271010a02940f9559d882e444c2079107081244241d9840307a218dc864861f0826442c02f83fb2b3a191432a80eb01e243547bf90dd036e09c412e81f52b52074aad8c05900be09c404281f5014b029441a886cab37102488484030826442c20791070766566c88855af8cf20f42acdc4a50a9a0fe242cc4032b364434204840f2212441c1d983d32b36443420791070826442c2018075082e444c204910907662164acf83fb0cee1442ad0c847021d56761fd86770a192166acd910d081e441c20491090766104c88584172226017402c805f08060f3c1e9845109d611d430f863707f20fec7bf90c90a52191432a90d5036e567481e814d02ae41bc875831d03ee21b4435883510b2049400480a2ab3b566c88684092212105c8898403081e441c1d983fb0caa43540db8413221611a473b8e7508e6193c35c80750216568417490eb02a241bc07b959d1fa256b604a80c0ab43017402f81d52b4e044aacdc05f0806054c0af815920de43ac81e856f2b3656848858407081a1054884910722264c641f986550c8a435418e83d30c3e18dc86482e9036e0754ad5c1f72b5320bc43155a790d22132ad0d59b0f6e5682ad2c31d036e07daad1c3b3263219e41e955a1a54a567e2529110ab3b40f402e805908a211d47bf8085021e552c051559b8ade100cacd910b2b3a441c2088405222644241ff80750cf61814288559d8ade566c885807508065674302850aab3b5674017815320de056481e80f702be43ac03d805d0796567c41b884902220b9c17481e12191567e2b7959b221611d47bf959d08a200a403a8059014602140608fd0ab3b100c2b7949b254a566c885815320de056481e80f702be43ac02e805900be0f3c22884751efe0f4c30f863721920ba4088884b1072219c051800b03a9566e2018407081a4424a4d9106ab330ecc1e75597810a02e2319c63307a5565641a80a2ab27022c06f80c08fdb48bc93487ecab2322b44559247245e1fb2ac7c7630eaa0d22ac5c7c72b16563648688a312b61fb2ac5c73b0e8656263f59587a4920dcaac2c23503c1560e97a87dcab0308dc0ef557f859255f61a882ecaaf71e441a255798b32539aabbc0ed25014d2e020934a89cb104c2ec80db09c9557604580ac80a71bdc27686d300a65572ab9c0bb073d55866c085991aed555628e8556a7ab149c3b353cba78e189a029c6f709da10f49ea84c30da6014c9e553d580a61b4c27686f70f721cc49e584ed0dee1b4c3dc87310ffa014c21e95570982014440787af0f464f54aaa87cf2ae60e7c1f682b928360e72aaac051047610f435c827b2aaa0e84192854b28814f5611d940d27aa09fc106839b03821f3c35c53d5865e0cac9ea555580f20aea9cac0cf019a43824aac0db01a23f322a2c21b03f1014e3dc854509da1b4c37b87070e62185c30d843d2aee014cabc48bb88263cfa029c491087a1864aaa95772ac2130c4aa957d0476185c30e845101d2077cabd80472502014c7148e891e7e3a840688149082600dc9ca4053808e105c10f86731176221446b80531cfa3a747118149006e0334414405389c60154029957eaaf73a2c7598eb91c260894209957aa72b08649ca557fa72a034406d8e0eaafb114479a8eb51e92087c20a8e252af7034427188d7117619caabcc48908320f4aab0c7550eb6186421e84b701c65582abbc23b087a558c260454589da1b4c21e86f70a8a13043dc87310476558aabacf2f1d6a191c7a4555d8f721cc29e5c0e3050a4f2c94c454589da1b4c37b8545101e20143dc955d0e6155ce3e693cb0b92130aaaec43d0c8a14a498c84852aba16a42e45571865a04caab7c829110a19d2aaec23b087a5572ab6d43d0aad) (q (ReplayFast.packedGroup 6 0x41401595ff060e56cabc3cfeb2f0b066cbc1c101210d5e061e79172aeff00b41d7812f0a520f82bbec3b308320f3abbdc4230ae95de60b98f90aeef035c22e80a2aeeb17dc0da57738f2a170cb975771880e0f82bb7c23f01015db60ae976b81c206d2bb4c3312ecf08c41b45765abfe04babb1c337067e1d9abb0c41d07f15d7e07c812e865f0cbc1928766aebb08e49484daf906a20c4bae465f9b5e350c37e865eaebb118c1e1800d01455d6e10e821922d60c1489c55c78092571abacc77505aa14eababc017003e0202baac1bf05c95d4e00a801d01010c1e18382f70ecd5d4623180a2ab37011409c881910a2566c092574f884e03bc285574d884e129429c83f8ae971e3c3c683fcae9301241d89488ae8f0bdc0f042f982320be41848766ae8b0ecc98c83f92e871bf432e4091811e024435c57418a7a5cdab9fc42702a614f42ba55a9884a56a2b9ec22d2ced20b601a882cae7700d40a2841310595ce623b87232e615cde0a9951cae6b00ec0738080ae67128c25786b8ae63109c3028512ae5f1c043ff572d8b86544ab95c2490fd95ca63c18351271e1faab93c3b707a94eceb9393b31ae616746885727a76a4eca259c4b309721ae2144c27d05121ae2134c02f07e6083a12fc25f0d2209a218bc635062d5c96023840b0c8e20a4b91c86b03ed5c862a38105025d5c7e08092d4ae3b12dc1fc526f80f249bab8dc20f004e02fab8cc4b728c15c5e288850b0da61232b8ac419096e526a938c0f124e15c4e01c840f26915c463118d7eae1f3afc1d18ed8ae1b024c97d570b86be5b42b84c04d009e563ab83c0e305860a14140957aae0b033471157038e1239f2b79ce2b028a39fab77d6ef1e56103479f53d9ade64f6475057018292050472156ff86620842b7ec84b021d5bee06f9568ab0b185c30e9584adf303740678e22adef0c7460756f59dfa176478056f3844a087c74556f1807200dc74b56ef882a104479156ed88ba4b6ab74d6e9104d5bae06980db1c0156c64158827106e211cad856e9908e044ab73c47f07a95b9601a80391c755b8e18296d0adc33cfc2ec8f48adbf011c0218e12adbb5b7476a821b1d715b76114821f1d455b6e0238ad91d715ae620e96b8adb33a1479d85d91e895b5e79b87091da15b560659348ada7101c41356d18c2e1874b4e56cfa4d2221ab66c4a907f55b2e3118e78917b22f442b56c98092011472d56c78eaa1d8430c861b0ab2155c25283faad635b1474096b11cfd5b16b6285d90bae3d02b62cf370baa3cd2b61c6170c3a08e40f056c1895a564ab5fc5170af55af630b861b07a55adeb5b8e6aad77221441456b98c32186c29c83fcad6f191c73d56b5869e0e92b59c47108420f42b58c5d31cf95abe7508e4705d23baab56c06111820f22b55c42101d611d428956a98c2e18646c68d970cce364ab53c957248e0dbab52c6170c3201ac034868aad473bac1d18ed4ad433a3c3118edc95bf3a0477383a31da12b6630b861915ae2b643338adead3f083c1a4569d846e0782b4dc76f0c460bb2b4cce6f1cd20ba471556979e623d142958e62ad2b185c30c969380fa01ec345569181e21442b47c7770fcd5a360b4816500615a2e9d593d307515a2604d810702dd5a1e9608560ad0b1a74352829cad07070c172568187660f4ab3fc8bd11cd59f622384c2acf757fc09645518a9215443b356798462084219cd2b7067204b2962c14d258959de0dd81dc976f1db43b58bb6aceb0b8412b8384ace7198ca49865aace3190c11c925c978b135c2688bc4acdf1b5c1e58642aa2b1e34a8a87669f4f3e9c8a6825d22f959b607480f1091159ae3d187af0ecd534e07794d2acd31b4c281966781ce122ab32c0e12901598e28b8580acc30e4c912565f8882164ab2ec23703c9596e3c88346acaf1e0428b9656acb3529c3f556578b3248f2913c611244d59560a7812eaca74db4979930090c7089443156518b7e1ffab27c12320ed59360a88132ac9714742a9564987ee1e642a95647903a1f5aa93c7912a4d4a8630c92a0ac8b0f0431355278f9e549ab21d22f262d590633386df260158fe091909cac7b16d4a22563b855e0982b1cc7990cb558de16d8384a6031b0c980445988b20992b1ad4ad079e0ecc2a9563384720792b18c42507ad58be370958aac5b19e43df562b87be51244ad88d1092d58a647a894f0fb5589e9e983a4ac4b1f2c3cb962385a61d9ab10c2af0749587e1248372ac3b06ec106561b87821232485c90b125d58660ae961781de06d2b0ac87b126d584e16c8115062158463338626ac1f1d5c3df560d82360d1ab05c79106be4ad2b04d2f10fd5581e1638372aa131f3ca84560596fe2df42cc8b86ac07142428980e5098d1ec608181050f4b1ec43d28766aadb00ac01281272ad9580609895ff820a040c3b355fd84a2081c37f8298abf700ac01380e1029e02fc102812cab5b054cad6448f81ee0442241c48f0d46121a237c48308de1ae2afcc2d705ba0da2ae9c4050762043cae983c2abef036c46b84e10922564aafac0d300660504089884b10724d24af9c003014557c645c8870a53f0f4c1e786d7253d57be01980d7103157b6328853f07f957ae35286b709151c5e38f87170d7157a61828118839b07341e3485b8ef6190a262c8b910b512fe25f84c4a73f012402290b890df) (ReplayFast.packedGroup 6 0x6dc0f954478c8e45fa947c039081a4d220fcc0fb03f122f620e80808c67100c20a840722fe45d475f8ec1081a104c8b991790c6657b43b347b38f521ed495d41f9820207e22b1c5f503690c5e20d84a907f107e618b917f03f245e420b85632092073407a802d210e011441687a70a5214ac8be9175067b0cf420d917701ae03447c88feb096e564a3d3c41706111e9645c80608683108423a83ce867b0fe4252971d22ee03447f541f9867a436c0fc9175083a0d02262c0e5098907e619e90db03f245dc329c0252f0a45f47f58635895a039406041f98ac60c5c8bf9049006a073419e90db01b6102c0248819105e5e148be8feb22e2058c3fe839d073e0c64135829122b2191c0fc45658f5a1e84aff433d8ac60c5c8bf9049039a007c00b815d0aca45dc20a8101210e011431a917522fa17c419e973501023e4406480e12bde3fac41f84952b2e09ac8b880c902ba00d407a81632b360c641cc433d81ea108c8b9865301ae3e4419e95d28ca710540e680f5105918d68be841d02ba14e4a234563a09204e40a28143210e45e42b1916a8acb109c32945639d7e3b043d4978a867b116c45e4317a092007c19e83170282051486d863522f10c5e18b80f52092043c42788db067a00b43d99173084a15942b485630812104c294917522ee5bfc23a95ae8acb1ecc8b98425067a1e9c82481cd01ea00b42e885652e7645dc23a96ab0d020f422b2d04901ea043c42788db0f560cf406480590f4a15923d9d04901ea043c42788db0f56212c19e87a7039a103cb8993bb0aca03243d2c7a522f606bc0c690da8f4b174475f8ec10ba645f48bb879f0e5257fc94990870a5645d219ec7ab0679194628183d0867b41243d98f91209203d400f8017021e0cf4064805901a6035c06590db22ee3fac2148653010245e40a787a50ca245d23d2d087109e236c29585648ca30094262c4a901810cf67c880f520921e9c0e6802d105a100c19e8451098a103cbc044c5a0923e4419e84510f4e03d40e6882d080600b48bc978108061014206917522ee194c26290da867b1e9c07a810f109620e475f8ec1014600340428feb0202042408390870ece0cf43d29178867b03d40e6882d0806043c01a802d2e760cf48bb9175095219441fd47a7808a1e9c8434635885618d219ec409067922f60c6917a8f6705140a191790f7a45aa3d3c02b005a012402387a722ea4564095841f0caa0ff23d3c049008e45d4bc991588ca705740779756898b107c1a0c02d22fa14e4b8e9786867b14ac02281cd004a211442588c326920f84064849101625e3218bc7b722f10c2e09284c507c9078624880c0839b07348b5822b22fe088c89c821d22b2085c0158ebf1d820784185865304220cf48b841e1839a45ac115917f044644e410e9159042e00ac0168ebf1d824124ad4917306820784ad9861f0f4e084416f831702121e9218bc217039a45ac10e91590056084416f8319045645fc18b908700be009400f8017005a3afc76091790f6645d4b7f943d0f3a152c2ab47b387624a9445e83c68f4f07348b58223227208ac8bf802b042e0d0433c81e08c6b0574b9a4341839a0b6495343098aca568447141cd862e421c1a09175039a0b9c3d3830920921ecc3de917886131e9c0e682d90c6a085c0158ebf1d8203fc184975b0ece456432982108f6714ac02f805b091e213c46d85648f4f45fc015863506824a3c10b821f22b21e3410841cd868218d410b802b0f6607348bf8225043e44e48ac81e1295208420e6c7b3068245d431a8317210e017c10b802b005a3afc76087bd22f214ac0e6861f2e8e08448ac8219227256a48b983b10f4e41241e388b7118621441f281ed25491e9e3d392baacff59fc2b057478c6a52a20e6c317210e085c015802d1d7e3b040f091390432456410886450ca64aec824978f0762017c29583e5118a211c41881cc8f670d0431a802b0e921ecc947c21722fe087c8ac8211258e196a1a0c21700560d048bf82252272077410b863500560d048bf821f22b208443c6822522723afc7608109060d0d0631a8317210e017c02d8217002e00ac75f8ec10f4e107c3d987bd2f264aec8bc91592092086489c97950cf24a3cba382e7091e213c46d83410ac95e56012801f002e00ac0168ebf1d820ff4a1e95baaf2719541084341805a3afc76085292dfe19441a05289890a4eca31ac6352272086494441cd80be016c0e6848eaf1f45ccbc4c42507a518d63c88634adff107c1fe46358c6a45fc10f9289a2b20cac8b8463586be3afc76082df042e00ac0f08635068304243b34317842e3afc7608317068245ac198833322b2087c10c917f2f1244e21a0c3172dfe3afc760821d044608ac8ac913922fe0d04bc74317842e0c5c8b5815125120da2bc8c8c307ca14a40994317844644e4115917f1d7e3b0410b802b043a456410886532bfe1dd418b578f862e57fabc5c7b52bfd5bfe07c928902064a9a944d78f22fe5bfc10b8ebf1d824a24198879b22b25e2410c9138a5135bfc0828ebf1d824a248ac82192f1644e2944c1512f1e45fcb7f80f90206085c75f8ec10ca65e24944578fadfe041475f8ec1044a08ac89c916b2f171e3418356ff842e00acbc5917f043e08ac8ac96ff22d55e2e75f8ec12f161dd4aff578d81823faabc5c0f902061d243d38310af13)))) (q (q (ReplayFast.packedGroup 6 0x1382c2ec7730cf253dcc22c63d0c8210641d986d7079d301e60398451755616e20a81f8b0b3056408c5857855e56cac2ac231041d614e11a9832b0a31af433396411216547a483c9071259613e14c82970e0a5182a42c6ad0d621adca42584d82a604bac25c23d0589301e15782a5180d6056c0a8592a72f01f49cb584981e20b12c23c3bd0a4d61161548b38b0870a649ae82a0b0834acc96a855cb07f081414b583dace201fc212983b83ba18f2b1bd6370d5a4892c1cc6c304c960de241848b00824c1ac1ac0290a4d60ce07182c4a4a3076492856718c8659c40ee548da5f2145ca468956b0634c04c17c923125960b60a8812eb0571994386582984a64ae296cc783245e49a43f5869525b1609e1288205038d6096a07894524d248bc3b586c529320dc439f86950fd5608e362876b0c5160862d2981eaf031b94bc0581fb0325a32c0ec44d0061606e10481c6b033148c2258592b02f00bc1dd97e0b02b1d8435c527b8a0249eac09d24706e5604635e9809113a5fcac07c6e1055e5ca2c06c2a5048a50a2c05c24f281e4da496c5809839e601e124963aa6cf1bfcadb820b0cca4d9ac02c7d7128a49a43c192d90d2a5962becc9450d2a5f62c01d3330fde1a54349873d255d600691495b7083e0fe29aac2a926a95ffe3eb92dda5ba2482bfed24b25ba5462b1ec51d2c795fee37782a92ff322cc99954718866166ca3857f7848a0a9c92594290a0f21ec4a845058a0a141abfad5bf26d22502bf9c2cb2c3d0476022811cabbf03acaef553f8f9e54fa3f9c6110fe54bbe30c92eea4731f0c91c57df8d665f7aa53c6bf294d59fe207967e9d8310647604309828a0c22ba4c4052e915c9610f972485f3055c17c55158c3254523f0c6d90fc113960a484e4a87f1f3ca1f544180a25102453c783114d5e0e35f9782af031afcbc057598f9e5d626d7c0d31b5d55b6037956cac571bb4b15523f8dca48fabf0c6fb2fc15f2e3ca97caaf67050cbd953a1809a4e82ba2c4192e895fc60a0810eafdf04fc24755a3884a568abf6c0e92f915f1e0a997c6afd712b4a295795871a5e52badc3892eb55fa60a6975eae7f17b4b9f579384665e4aba7c6072e9d5cb63ca972caacf0864ab355e982ae57a2adec35f2b79489e3749226aa831e6caa055978196565abf3c23503bd4e56068939492ab03744aa557182a255c24a4c77f129124fe117893e923b0edc48e57e584762442b0ec22d2c395a0620c9680afc7108cb5e486f8f2621baa4dc419293550ce20d9432a57b106495e52a9807e4aa2453c8a725b15f863c99672a473184491c9316afbf0cf404d816e9fef066c7fb57dd85524fbcae057a585b25e92a53d4a724e55f56bea8d830d862dfabedd37312a21f62becd26906e55f5ebbe865aafab2dfc36597d390163612be8c68d0d225622be7c79b0cc55f360b8817901e55f2e37d886f0a9a198a9c6c23b27195f2611a82c4af8f150c09857998ba65e62947c3cf251e0f4abe2c70529015f0e3cc8660a9f30774a7c81deaf831bdc161429384aa0a4ca2157bf809e00c4104812caf7b03942569460af771bdc39886a309855ee62b5855487871c142604007807222d4415800707855ede0719480af6b1ab435b84c6af670ba408957b18e0e1432bd7c28f0d715eb63c7855caf57039406143e781d60f9a938c23d24e15ea604d80990d715e9e0778512af4b0b5c01857a381d60662bd0c02f03bd5e7e072850aaf3b1bdc21e979b8da61ae29d0c14f27415e66206845b2cff59fc1e154bd8f9e52f2bcbc2d705b24c72bcac5b108d55e3e0b3816325f55e36369843d28425e2e144978781c64a62bc2c42f08c95e0e157936d25e74bcc387578185521c3214fc41b07f50a5e14f86ad052d5de63728276aee319e4adb568f8daa5a3abadd2b90ef21a943f3574792be4ccab9dc957248e5362b8ed25310c2257c93954c3a986122a243c48709161b5cb40571385b651cab08c6bd2c215aae0709460abdb053ca8e55bb8a3a16fc2c955b99242494c905c85f12b940968129213092a482aad9c1cf227156be09c95b8ab434adcb908766a88f1534097543b82a20cb40965159879e5df41da84bc9d83526c1d9929e839b0734bc143e788ea02b20e6cebf1d82073409c813d027e41248b587b322f107e6b5d8670839b0f9c29481f900fe01ec0e6917922fa17bc2ba463387f25d0c1fe433d821256ea0e6c3e70a5201140fc807f039a00b4295917522fa0fe419e971d094a3fac8bb841301f6412401a882b106e5e1431990da8f4f117c329c085288d0f9e3d3916b0ca60f9c86d81f900ee182c94047a7a2b256848bc813f01ea043c4228851069e56848bc813f023607e407a8125287608cc3d3917eab430f9c86d86530c0e07e4acdc07b00ee06d2a23c0cb0145194e8bb8653027204f409f904922d645e47608ebf0f654a3e36b863c8ca7194c8acc0fb2091215e1d897708ca700d402281f9039a00b4329886710ae4a3c9a49173082a45fc1198239047e456489c916b036e0ba40ea861f2f11215e1f390db01ae5de2329c0f52df918ce0bb917b02e63e4422f808501450f9e022811b03f201dc0e680f5004a00b409d8109020e03ec82480350ca645dc06d86332692206442b88c3024a5e148be91711fd6520414880c12e324564a1d849122ea08fca2383e6a953) (q (ReplayFast.packedGroup 6 0x1e663cc99cab3c30ecc1e859df8dee13023a0c74128bd6776268870eb3b7135c360870eb3b31b8438559378de664daa81c6f72a050c8e02380450645342e26884d71a15600e26b8c22a897512c9249802b3af4dcc4af88a511ea145c3f599d58d261602ce9c6f9053567462668d3eb39f1adc14d59cd8dda2dd2ce5c3f70ab967263768c38b38f037441359c58dde6712ca7c2cd329d67163768bdab3870c140cc59c181f66162cdfc11702c154de1539536b37b02a4221848ab3731b5c98399b9006166ee3cc8556b3730f2c242449d816e1272c32c6cf0ef71decc3259b7afa25962131c245054e098aa7ec61929f958e637f9638b367007ccd959b58d560a6aa53c6e1294d5c5e3698041007664bcb8b59b380ce0462a59c6d9296566c636082a7311e098acd7c3f1077d66b637086ed1aa14c4e92e977d262553f628e94fc914f092445359ababfe04d2cd4d5932f7a122ac40c42f3101669e3cc83f72c926696b8f855c927b24f4cd1c50f25f11de63bc83892a11668637092f8b33f4aa41a458fb8f3663eaccec2cb05e1666eb408484b2a71b64ca956cf859609240e783732d9e0bc2ac4c6ef049e5622cccc51d2a9d11ae1c6846ab32f1adc14e5995a4d22422cc9d6510d5656eacc8d2472fe5663e378842f124566360bb924eb31716a4b2f59898d9e4972cc3c205068966161e583beb03b6064c0e8592b3070814c2159818dda1faa326c6e70c994d1612486cb268965fe2458d08b2b31deccac8312b2fb1104add597b8d7a2432cbcc0e10181318e6318c28b2ef16fc91242df85ba0b7acbac4bd32e70394a404c6398c6133461a59718f2a1d9acb7d72b10e565963669964b0cb6234c32596d85f61d9acb5d2470d2e2492cb4c1830b2553ae12282a529d565561579954a35745e41d191aab2cf00fc01e8314b2cb1bb4217958ab2c71c0cb2859618b825cbab28c7952ca159ce1fb87990dfa59cacafc6e7247161e6c3c90dcb2bb0a94a9b57d78de65f5acadc6772a4165660ed81d9041d5f5e33b97d724b9655ec958b9b32ab0a945fa59538b4e1f9aca8c6f709da1cc2ca7d7d130094b9e36192e6b29b52dc49e594b870e5c4abedd7db128165260c1994782fe122aca2c6f92679650e3659658b2831094b5e593f8e9e1572c9ec22f057564ee3e58703267964e622085a92b75571603c95c4b26f19dc398571780e6010401d806d2e2e555ac9ac6d309da6222c99c2d5070e648ac98d00b215a066c887592f89da64b621e8488a55f10dc957592b855e0aa4599592983560ea2b0dc09d2c35649e19e97a902dd64961c59712b2470e54a3959218b2a508a1aec2d3022e0d74188591f8df6196ac03c6c3300d6476154986cb237108c1eb5919925e491cc61591785521b94387588d808200fc3215865b0ca6232c8ac0650061644e220848ab223055c08c58a78d964db41528245314e2532c87d2692fe5643630886e9086e2432c85c94b26d9642637c83a0b20f1d743b0979c9093212446b590584d60e82c81d36d32034da4bf944fb891613ec24658ff882e5a1ac7ec4eb0c1963ee37e865aaebf5e943b347438eea0b4c1af960b0626045cbaf46978d2e1d0c1b958f98cca63c241dc35b1076028ac7bc70923f963d62b598f38f1e5552c77c41531dd63c63c8877506be1efac77c0d7274e028ac76c7730f7d583e3a7960eb1d7105441558e98e0a130ac73c2452c7520ee44c883ab1cb0d44b1058e38f1a196ac70c047008609e2c6fc7510eb21efac6ed36926d94b0e1ad84152585636e0e48260992b1b8c64a58d98cca56dac6bc04f00a2198a5f8c07f041d2e4e5c982a517e163563bd94bca74f4e9c27058d383760d22c68c1bb041d58869b693272c41633e1d1910eb19b1b5c92e463f8dae18fab1bc3932c6d241e91389070e1948fe0f3923eb1971b8c38658c9849248d2c13c2dd304d4fae016802f27d5631e4519234aa0f1dd4a8358c58f460be2c61c24f06e163061e0809d090562fe1ae811702520582c5ec39f22e162ee28e8766b17316d4b2558b7a66a49a42bf58b5805e0f2cb3842df85be00c2c59c705088e16dcc0f8251302962c63cd8660b15f1c1422386b8b15b0f4c24157958db25e52c55c3a3220962a638284bc9f3f3e8422d8f9eb14f21e41325627ac4e5fcaa72c6e5259a23fc49494e52601629696688ff04ea1c34a72c1e729c9628e37d87930cb9628607d8118b13f108c1e7589d8b765cba928c43d24a1626e15783a8b1335744a6c589784a2081c0e35895890610642435835b06a05ba912c703072e4892c49c0ab015202fac48c4c3085a2432c47c4550e1d623642d988d0c7913ee27d83d2b11b10941e74d318d821af4698588b89d6622621e848aab2b56544135887805a05ba7d1d1c308ba3e8ac42c6a30e614a5e3699296b10701ec03a82bab1031b34486587f84760aeac3ec1012875400e852819b20053fde8798ff7213161ee03a9480a6831b8c9a058799fda42260cd9088a4a313ac26144818ef64942236c46d09021ae2c3bc78f0aad61d6a1d812d022e0c42c39c90b260161c634e86ab090961be21183d2b0db1b94386586b8cf261a63c6865cb0cf06640749438a0034004880819b2145494636b925d24a218f2c32c1d90061618e0ec81c6ae270e44b895861ace260f41e743b5876a0f3ac2fc0611192) (ReplayFast.packedGroup 6 0x559a6aec6190c2e5abc11e93c31aaf01e416249078ec2185c30c85950bd249ac6b28dd91bbe35746ab8dad0d7e241a6b2cd651bc635843b595829acb1af436f870d126224bc48a881d296a35949138db4b5830abc5c456ed83563732b57c7550e9a1efcd5f880d2d526b047758ea1359a5abc744815d26ee3b546038e291daa033c02182230d4e1ac414e829b067606d4733807901de039c09e96bd1e7e382479596ef04ba5bb2b57ceeb35823a8411183190eaa1d8c30c861d028e5a8c15e8f1f04d624fc1a48eb9036e07cc417889106b60b9c96296aeb59b6b34bb69acfad463a22d66dac705796b2e1c58ce0b583185c30e9ac103c56b263df856b10216b0630b861d2fce6b02d63c7550ec60a141408344b5831d8c3a69ac1062205c4d62d70f1ce56b0e30b861d2fcd6b061c69abeadaf5b5c7a757039d125c0c7365abf8eaa1d343df88110bde5aa47a859e984920b2c1d199e928516af630b861d34e96aee74f86231e4d6ae635786170d3e186c2109ab789160f52c87c0092fe1221ec878886ae1b0404b865ab58a8212f2761cedb1d860e8c73a5ab38dfa0fdcbe75ab1884e1442a84c77532ce54229c8c6f928594bfe21393908c9b4c5c97f864cb55f24ac5c45aad9896364c5c48d9730a23632d55c2a5055e270a92dc2df24b56aa634386890101483e90b9027092a483ab2fc51d2cbd5eb6028804d0a3a5eb2d53c7950a3a6a72d46c44735196a96380843d098d515e984881d28be1cdca2b535180d6019c2ba47938dee0144025843d26a11bee37d879331ad6a8e0cd9121092a449ad50c41d084e12f2d4fc2a934ce645ad26c67b31c55d763659a4c9f4300fcbae4f8f9f1e3eac7d0832b046208329b8c24526e14f7e3c193deb53b0134028855c94e729d45398030b0831d64c205a9b8f3a0b743b354fd80a214743e6876729fa186c97d807307f5129e1449298887310e42c0449f8836129c286849f0d716a6618e81f6a9db03e4a7648bd80a222f2d4bc43d08ea0ecc26059a78a3a669ad4ac1512a396646cc88956b527250444e980c84f306ac930427384f21a5413953f78dd64fdad48c73b12196a3e12489538dde254acebc78133ad48e637382490d9a48e2a2bc59b28ad6a3638084c6b517106c1fe46e98f0a1ba2bafc7750f9a1abc226975eb513062418a5a87afd2667ad42c2092f9d69a629185250d4669a2cbdc60f32f56a0e07182c2b50302a4246530f8c1e1b14987940eb3f32504cfc991cb4ff25349e6951eb00b1dacc025a7d8492254e4a99a7d0e72561ad3ec7eb0e66254ad3dc6bf0fad69e639c8372a7ef4fdc0f891b304e969de3ba961d041a08c41875a758472077a9b5c6ef269e698c455873326d569ce21f9a34b4e33fec87b819b21394bf699a922f25f9675691793350a2e675497c488184ba37b2374c6e9110153363f194cd0e1966de0468030a96f52dc2be58bb8f9a62eabecc7450e7a1cdcbe8d7d1336e5f643eb5a6fa452082c25b8296b4db00bc03f83d2b4d71dd401f803d0625497e3ba9613022a560492f5a69889a11043bd5a6788f60ea2cf8c43d33e14c9e99393f0a6d324d49b4940eb4cb4eac9e993f0b4c74db4993934ea6b3183c9ac5a61837a096ad2fda5f0909168e22085a30909697e0cb8488b4bb4dcc1b95a5b8d6e1212d2cc5a526f564f607182813279695e06e80d704c952ae99a94aab3a3674468d53598d8e4d62d2ac3f10979694e3709302b4a31b843778be497db2fb4adb8caab49f48bca8d5a4d848a2492d25d31719c155063cc83f7295e5504095931cb49315ec3a294d6b48f01e4aea589389da10f437b9421097a624cb40992eb027604c42e5a4592b654629f9d3f3229156363e186ed085e5632433c867112d690e1229a41854e5de2d1fc821266168f62689916b47706ac995594f8f06653ad1cc6f9252d52ee0d594bab46f0124023864cb46b1b4cc9b54378b6e50dad19d88326ed5836b06819cb463253447f9780b45f1afcc8c991cad775aec3395a2d8b52493ad15c701097968a625e9a27883a0ff2932c1ab24c9689622385c10b25688e3c787bea8b32074a2c5a2192062404984922f28be1cf43f757f981da0b12a48c2af2ff14d5e48293572af24ccc47a87330d1a5242d0fc101343b024c0b75a1b8ed64db2bb7c4292edd4d061579340b4331994a8f5a178b3252d2d0ac251315d684e15483a8b42307041a45a0f8dc24ccad06c3ed097d682e1a897dcb413172425e5a0788ba097ad02c78b0ffd5f060239348af0f038cbc397c10189680e099812d0f1e57fad00c53f097d67fe014802730c167f621e84ed0909560e3719582a983094ca6053b78a2e4edacfdd823278e52d2cfcc8ff114567de07b882cb1bb63749d559f588662432ca2d2e32e7a1972c9bc7cf328962d636b98b4b15f1f34c5752978f9a4a5aab6c0672ad95c5e3679936a80f501cb8b58d58c2e6352326c77f0c9963d62da98f4b25f1b4cc974d318d7e34c2c0dc2dd3035547e363951eb3e70504416591f8f26647acf8c4ed097967be264848ab3cb01f4cf259edab76493ca1859eb8daa6232cf4c89d06e5679e03a850ab3cb01d4286567b8dc6134438548d38dbe1c2a441c8d311054ace3e587950ece157495981532cf5678e1e0866528c963f62dc98fcb397491c1b653418d824d02a4bd4970fb1))) (q (ReplayFast.packedGroup 6 0x1324398823b35821764d68815b031e6a241b45ad19cd6191c7445ac18c4a185c30d9ac1359b11441ea5ac18b5234b2ccac6252d7a10847968d8700f217649408e7ab22b036c9cd587f80fa5af2b68c61d0c2e077aaabc3a11d55502e18096d0a80f104420b8f24a64f186430e967894370fec79049cd8c2e1874ac046258c4a0d3c30b89cd101e36346c38d99264e503a4e6c80b0c49220650d8b1503e22732312c61d0c2e5604b5488811b2e1ee4a0396a90c2e18647508f2b1b1a364c6cc86250dbe594c5c454078c2e18641c69aaca77b08ecc24533fad323a2276fc1512eae50ea483d51f332a5fca0c8c1911016241a752c5b1091936d612e8ec51d7e118c6da4ad39bfa117c79146518d4e1a7c3988ed50c2e187403b80eb03be4ef20d6cdf91dea117477e4191835a0644328835f15a535762ca810b03312b4e1c788818f723c3a328c65100da0194bc746518ca222040c8987f035a241c30b970b06be0d8c56989cb139a2ffc5dd9aa91ab92b4e0c881ad054a1ee476a46518eaa1d8c1c894170ca21d543b18391282e064448386af0d62185ca9e951102d65e3ca0396d113ea2c845808ad314c6073ca054bf99bda39b412e8e68972f187430d806d322922064ce865193365e3a0c8c6510ec61d3448381ad2e123a9476f819106266b141c783771d850646d6286af0d3e00f40ca81911dca2b7c4408bad2aae2e5c2cd933f16dd220656f86af0d3e2fe44408ed51be61ca42458ecb08be3472440c3a3110239a2be0c233041d3b7e0d689071dbe19443b1874d2f820e3c0bd8312af835c24557978ead6f1d8c3a6838f030e0c4a76fc72b1e1d3a960ba86512e123a9275dd3b31e093a963a68763061e185c0b89401169231b44fa8c7726d25e3c6104bf99d763a3c12e8df496273a5476d82e91c71194632889070d4e1a7cd5e9ac30e61194648386730ca229ee30396188ce71d543a687290f7d194648381ad0ca21ca439796a28ca31ca474441ad920e1d5430c874d0cca366432887bf0abe203cd608a7b09922fe40d686731b9e503c4a788210bc119ce483874d0cca1d543df880f035a109c3aa87630c2e18740ef92a900ee01ec1a49785036a5ada0d6c1c90eaa19943a687bf084e241c397876b0d8a203ca07894d279a18b401c8411120e1c1c3aa87630c2e186430e81df2552085c1a497851d4a2c4c3398dcf11d606bc0d680609d4b3a941d18ec70c8e3a8a752cea50c8e3b7a5fcc9070eaa1d34332865114f6203c3df961917f15c3e1008240aaaf2e7c5cb859915bd2fe648387550e9a19943288a7b0e5e6b043df97e32d425a641d18e8d0c463b1253ddac1120e1d543a686650ca2203c3df86a70d3e1cc4b57815317f25e14d6197e30d4e1a7c33289070e625c2438386af0ec6186430e970f045e083c15c9ac701020f0cd3589f52aae2ba44cd8a7b039e298c2658e9cae1f5a8433296ef06324ddcb8757858c32186c2a083fc97f31d5433286510e9a1efc353869f120e1cc4b5781533582203c38383190c32187403c807f0806108c20e8bf9127e06d4d6196a12e1f08acb789699028e3a2c023970f1d3a3a6406d86472d755c3e31181b71e463c8406d97249d173a2c3118eac97f3185c30e81df17f14e462ce8d1c97f33a543118f10974b1d54332874d0f7e185c4078dcd2dda132430b855f0bc2240c40e936d17491946332869f120e1a9cb878d9935821cc41a7940f272219445578bf88ca301043284bf9b59a199434f89070d4e5c3c4078731069e36649c8941b0a06348c5fc53918d4e1ac4a1597c1139a0a944ce4bf9929a21e4d6686650d3e241c353970f101e0d7cb859ac10e6213241a78d99283613e407780e52d325e149c881ab17f2319cc068b9eaf0b06acbc24d239dca348ad66c9070d4e1a7c332970f0e62108403c880f2e166b0494096990356361abc2c94b1112253446586c518ce33ec6aa8d2d05965a6cbc25ac18c2e3632328c6170c361084328941ab5031084b5e57c18c2e4fbc581570f86be241c6cc880f05460d3cb8793efa7de503ab87c61718da2e943b6936d12a2208cb7683acad974db4283980cad5f1d543b186190c3a0d1c49f958ead335b2c7345695adea39ca9decea104ba38226dfcddf039e2eb2691cd230b324ef2691cdbf0b3a348a935c6af0d3e6a02772c61d0c365a326b0c6df0dc63582176c2cb05d9241e483835f0c2e1864d564db58fca3b426aec1cf1d4125960c68484920f5abcac18d5d0c32185cb4a8d970f6e36d493585d10bfe180c4b28ecf1d7639b4765814b01b6104c2b488e7120e1a2c10b823904663a3475180372f81241e2f485ff101a199435386af083e12f448349658c0617fc2e883190c2e1874772969901b20ac41d19a7512c95a662e88e7d1cde39fc209822702960d6c44d88db0ad13b9630185ff0ba20b9cb6182b3056225941d19699032a39ca4b2ce8f1dca39bc77180370292104c2b488e72692012402389651dbe3a941199290a4d720446da87e51aba5c3cb5795832d2a06d47394db5ad5e1edc6ae96951b2e1a7c3a68db5101a1f9cd669ac124d56b3630b8619173e37346e79851071a319aac1c6170c32559e03c80770d1549ae7678ed10baa174c73696171d95489e26b8b9e9b6b5abc6cc86190c2e19946cb8b891b1a364c3b58d658dbe594a433c35b10ce) (q (ReplayFast.packedGroup 6 0x31c403c80c918ee51044138e1d1e4209c41ed854498e331c46f18ec39c3a066c73c4e8f827203dc09285290eaa1d8c3ad86190e9a01f40af94411e4a4a947904c778eaa1d8c3ad86190e9a01e406480e5288231dc4134c719bc639e406c88272f7a3c8cb8c8c709bc706d42f885f51e4a3c8c20999c69bbf08ec6ef95631c39377e0cd8e791e52056c07697749b7f011c10f8826975b011c0228ead06623962592cbad1b7e0d3c3aa874d164a1efa6dfc34f0eaa1d34691c15d0f7d2eb60768b0304d608f439582c296072c0c09b8147029639e47928b258c124dda581cb25175a2c0c10e9ac3008e3a5cb7881b728ed2eb65d68319063a53b472c4b038c2e18642018b031e565bbca03840b01e21cbc3028f2125263ca263bcf2318e3101c7904bad869e6b0c5d6831d1cb238ec74b81b70e9a050cb72821d008e1d545928c5f103220bc0fa85e31e56191c7908c71083a1efa638c6190c360ff42a68f2898bf185c30c840318122c0c7954c098806501c2058bc3af0a3c825d6ce3b0286087474b81b705d207cc417889106b5043607b810c964b2c947628bc31c3a03447918bad1cf20324305872f2bad2f0e5d68e791e220a14d19880f05792eb606680db1e22387479182850e5e0af25d2c2852ad12c9606c80d51cf22c466fe818b1de92596357869f12ca2162581c23d0e561a2a573d4411e41290e15086270539220645993168ca3033406c8e148c4b012c02782a08bc71cac75c41918322329c2f18de30c4a203c32846278c32187411782108c4b2b9c31388810c4a0d446ef46259102185c5738de30bc6189cd6182a30c4a0e9474788ad1bbe5bb440e940f1b7d220657385e30c4e185c6f187550c4a1d34408872b0f7e0e1c15183a9115a207444083511cde26760ae9376910331dca078c6c8c4f178c6f186270ca33ae43284627901e2b9c2f18de30c4a1d543b186170e9a2044397872b0f7e0e3cbf1888134d6189a440cb03164a290c4ce876b31b9189ed6186250ec61d3418986af0c2e1a7c0ca9a5f1dca4ecc7a79abb2dda5adc74045e3832222042f18c090c4e0e72328c625357d189e57385e316222e9430b86190c4e0e1c5a48c7118da1dac6b2880f18e9189e5738b111102178c5d286b10d4e50ac3b186251776377c0c886af0c2e1a7c30c861d070e2d246388c6d03c61b2c3b5940f129a25449e688ff1046608c3139641075209741e08c750ca23aa414d87b70ce6697c42c8d2317f2063c70246518eaa1d3474487bf0ca257722f1c62516222e943538de315ce1d5430b869f0e9a19945d687bf0abe2f0c408873109923b0c1c38c6d18ce503c4a788210bc616640b58c5e9d872f0c5d68b1115ce377e1c381ab18cd2eb65738de3175a22025ddda6b13e92eb60bd838f0c4a06443b1874d06261ac4353861917592e966f18b1118ee1ac4353888115ce064430c8387174a2eb693f93ac974b2b9c6f18b1118ee0e1c31281912d6e0e747614b119bc6189430b861d05ce2e946ef81e316222eb25d2cbbb174a5aa25ddcbbb0c4a0d447754ba58eaa2eec312874d0f7e1a9c34f87310eda0b241a88ba5281e252c444969b2fc63b725d2c62517492eee44081910cca30245dd837715cd500ed3f940ea73300f430e861b012603ec0184c098d4e1ac414c8ea91e3d2ffe2cc94d69787203cb544bbb86a218940c8839d1db522064408ae717860e1c59c861717fe189430e81e316222eea5e1c8811bc6302430b8bff0ed62f0cc6e8b389bc72b9c1c686251bc63b6c5738191290d3ae6ac1984a9bc72b9c30c8de306a231c26f1c61706a20e2c6f14ea98c32187472dc23304212b9e5738eee9bc730845a48c6d2756202c4518c7511fe5902573c6251db2378c72d8ae728065e3a573c1910c4a2b9c76c8de313ea5e3a573c7631db218643a68ae69cb706441ce4de3809a013c7544dd99c9a399c3238e5a95cf0c3c188927f29da3aa2440c19104d622041cd8eef0c3218740c8826b042a22041cd8eab03e2189476d835118e22b9c1c68de295cf18640c8861d04d60854440839b1d56185c0f88dd930162b9a588c351039e3a3a440c6190c3a064413582152aae09ac0c88619110207c4588978e9d53395418e8ea895cf33840f88bc28c4b2b9c0c893270f7227349ec86252fc65af42018421101e5aa475c8ea11e923cfc02380371ea217442fb8e8902926452591c07d00fe0da2573cae70c4a0644cca807d00fe0da430b861b2f2a0f52573c6250c2e186c1ea87b903224c9c30c93991bc61894cca842108326b0440897e32aea100c03c8707164627349ec845115ce4a04d445ac1b5a63cb2d44dad11cf56656b5e8624a7331894bf186250c2e5a049cc48bb9176105c20a8f34917722ec7a4539990224e64cca82a3069e186430b93ef1bb1665631287b90d4e1a7cd408730a73320443128191264e1ee4aba999535124e64d409ad2a7331024024870703224c9c3dc89cd27b2189435386af0ec6185c34f861b0e9a1324398823b2d7a01f41b483d508a2122c573928335a12b9e0a485d901b62b9c9cc5a899022064499387b90c4a5accd699ac10b661a9c34f87b910221894b59873104760644993870735a65af403e8369139a1d8c3a6845124566b440c79a88ad67185c30d96b2b5a73cfc3238eb2b58327340c893270f721a9c3b1869f0e9a) (ReplayFast.packedGroup 6 0x691cb5e4dbf831a062c7824b258992101c0028595164a05cc638c6af0c2e1a7c30d9ab6964b2b4c5924c5f8e0e1a2a592c59501a2132435786170d3e186c2458ded07a2021422f80a3084620f473f88c90ba61382581c7550ec21ff42e585cf0bde1562569c17f1ce5286e30b861b07a925963fe85ca90a31b143b5931a9083185cb4044e59e761254798414d809a04045734005908200140a685f31e51001679289651cf2317c793814d0ba2001471d86190c363c8c306841301b6057c0bc8e1d1bfa2b4c329883d11921384248849509ca3c846f18e58829b001471d814d032a3bd20a6c0051c76214407c814d160621045e1803d1e4e3b945924851960621045e187550d5e1d8434f874d1cb215644288a1b1e4e31c43f393b3090a4a8cb634c71800a05ec71d4bc38eaa1d8402680510ab121065818f290a7a39644b28840964b00f434f92fb023249ac23593b2962355846c84b03800a38ecbf48e5902e22102428c00510a238ea50dc0051c7600f47724851831221062728e788a8b1cbcaf244e5800a38ec0cd815f1c390c4620d96cc82bf012c9cc41118c32186cd454005800a057c76e822704461512002c4e502be3b740a180051cb203dc428811110820c42428c15f1dba185c30e82e716050c4607b80451e46057c76e8143006a186430d8845109621449a484032dde101c79083fd0a52049418c831d1d523ab2002c4e51e46057c76e8143006a01345e18c7110962c940028e1d0086209c41a83111d2e0ba408880f515ce37f43298ad314363bd2573c61d0c3600eccdb431189ca3c8c59280351786057c76e8143000a38740218827106a31c4425804d02161d8c30e861b0e9a00fc58882e70622044407a8031011a37f45738652800b01340028e97007e5c32002cc71109636fc76284e51e462c945e1804d02be3b740a1803505d20444002800f2e1a209c01d88651bfa09740e84dbf809a057c76e814335863a5c174811101ea5c3403797b7358e04b2592c15f1dba032406e80d101ae036c7628e1d1bfa39e4592808b1d5a0a0405f4c7189ca21046384c77845e0a049884c7189ca3c8c5e1815f1dba050c01a87550e9a4d240248f2118e2107420f87be98e300d42728f231786057c76e81432692010c70e80491e42186430d83fb096e3ca25e1c4030826101c5e18f2498130a1415e4b118c2e18740f14b0385d2078c74b44e59dea2c440af8edd0c3218741d18f111d8a1cbc49f8ead16060f6e13582bc82bf0f6c76289651cf203640a084e5006a1ee4795822902be3964604934911ce1eec7928c5f1e4e17542b44c5f83063bd20afc15f175b211cad74b1182ea39e2429c28529010f6e94183da89cb011c5d693271d590f6e62f8ec507b63ab401a80471082086c5888e7902823c8c42982711c3a09aca43946d092213949d648539e46521c42982b518e23bd40bf8dfc9623317c762815f108220d4588809d18e2029c56981771e4d31c630b861d04ba3a3a62fcf111bbe61f472c41978d5e1a7c0cb848510b12b9e5698a1b83063c9a4b2c1751de9210679180d101ae036c70e8dfd12ca39e20afc15f07b74c9c1958f1082bf057c6fe8ead07b6396409c8c77006a011c42088271e22377c76280d902e639e2420c6190c36100c42988410f7a3cac2058f2107f61294794484188061d543b1875b0c321d345738f2482bf3ab41ed8e59027231dc02380350eaa1d8c3ad86190e9a286c420807d02be056c7928e7901a6209c4298ae788125b1c5734a1b8192209c42980e501de3b0a429d4d71e45210675683db1cb204e463b8047006a21047628c711e5121061ed8e591bbe3c421edc3db108205447888c5f10a63b1450d8dbf1bfa3b7c70e8285017e00940964dbf90823c4462f88531d8a36fc2018073143608ec0a883db06d20134756804710da00d430b861d2fce3a5c0db82192fca07d4d548f2b0c8e3c8420e841b1e4a3c8c0a28eeb104d3b7e4208f1118be214c7628dbf080605441ed8ead008e00d406581330ada3c940a292a49b7f286c11d8ede9437186430d807901c603c40748e1d1e4637f4acb8491092a286a429c15107b63ab402380350d4e1ac430c861b0546086c6df829b026604b4012942b10a601e405d80e101ca0fec73c8f231e420504b69485387b6054435886a7054636fc14d8133025a0094a158ead0436011c01a93831cf205044298826a70705441ed86b10d4e0a8c6df829b025a0094060813328563ab410d8047006a1d540da85b92aae3c949c181450952209c2098f22aaaf16e435386af0c0e6ad2a15c7550192037406c80c11e4639e425684a9036a181c9c14dbf9b7e032406a80cf1bfa55a470e48539812214a6dfcead006a1ee47958c09285636fa62fc15107b63ab4023803504d6317c762821b04e238740968025017e032407080e51cf23c8c0a0882729af104cb7787bd1e49317e1358f1107b6641411d8ead006a20143dc8c5f0f760b0c7958f25019205146df54878e12214aa3bc60b036950ae0a293ad8f763c92952cc77104d4a0e39793bc9dd71d8c30b861d0e9a036c06b8e791bfa5f9c94143db87b60cb47884e8fab023a5a6f1c54d080131de10f88538f723caa2a2ce9735863b121edc3191d5a011c4368853006a1d543b1875b0c321d3472c834d027203dc09285291bbe3b1410d8f291d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc7008839b21e028a273c83303c2176400283152d662b620f0c0050c2e186cd668005062a5acc41986170c362e8418a80052d6622ec71d81e110822ea45d1883302920d3c6a88b831072018446484e702fa38f2273d6b302fa124472084e7092a1c2470594631c612e0e5c180049aa30c5400296b3117638ec0f08841175212445d188330292185c30d8035104e018441a88c918e25b9c00296b31c0237fc27384950e0e1c246f38df318e7038c11d82c498e30c5400280a30ca6020cb5e80790182060c70d4ba9974620cc0a4834f000a5acc02086170c365af41ea806b08fe5bac41c882700c220d446484e11e5a3804051865324fa388c295970d1cb920e601a8037006620e46f44ba389f620f4b644ba1adce5baa0f0c0050c2e5a044198005062a5acc79f80db2dc2052445d86170c363ccc0248ba11c1200cc4138061106a2324b5e83d500f21144051865309c2020c0f08e289743001418a8b838c2e186cb734aeb8e0e0b1256cc17d1c81210642080049437185c30c86730d1520e66f796e31be90c5600286170c365e240029a810629202606c80d31be50c5641980052d8a22ec73496d1062a24fc56c88091c4a38447168149006e089403088c91c4639a430b861b2d7a01e420c83d508a2139c2708707058a2e82404c833000a010430b869f0c3a186c40481492e0204ec72f80f9009a00c4cde83d490132b6441981a5143618340028e692da20c5449f8e3b117601043aa86a70d5e1d8441c93d9044a08a402793271d1a3b94b5e833100f2106416284c10ab2202241cc0051cd25b4441c80431066209c41a819b15d60534c3e8dfb1e2a1e9c78c4aeb9cba39843d38deb02fe395241cc83902f2377a56cc833062a38ec714819b1cce61f478f4a1b90660c5449f8e3b000a39a4b6888bb2d8a2bac50d8e291e923a8476a8043029200dc110934911ce159c78f819b0a5255c47334a1b8d4e1a7c5758731000a39a4b688315106622ecb6286af15b25af420c84c11706286c49f861917423cb479a8e9d1d96052401b82252d0e0abc1ef8b9897431c2470a84951d8d2e0e30b86191a9a353c3338d5095d72bac00296bd02fe6ae2575c0051cd20c5441996c500821a9c3578aeb0c320134027805115b62f0caba8dd9156e14ac77c4aeb9dca5af403c8419058a130440285cb1e1113ee02480471d5d0c5600280411082012c77296bd00f20c5427d8aea9613512c6b94aefa89636f2575c04b0eaa1a9c35787612e1a51842ac9a0889f70c5400296bd00f239a440284fb058a286c0bf8ebf1dfa1c247874a1b90665b146c144fb9cb2001218ac833000a06943aa86af0c2e1a7c30d860d062a064473a9ab6862b001473496bd1066210440696c50c320c5427d880f1bc2355c63886170c32375c58488bb174e216415784511daa3b3c7658ec70cde052406d95c72bed13ee41980052d7a0c5440780791cd25b4445d96c50c2e186416284fb15d62bbc5d08dd5055e3b547678e8d1d9605242b4822501b64b0227dce3b062a203c1a7876b0c322e0cb108d8e862b4c5c4ad895710f2207418a940f000a012c40780410d5e185c34f861b07aa13ec04e978f0c2e2e0466f8d8904920abcc1c43159c76001498b895b11fe4f34734804b101a0104b6888bb0d5e1d8c34f861d0c361d345d18a1b091666f40188ba9022a05fc18a4ba9901e2ea46399641168d2ea63b792412c222ea250dca1b00092e8e419931712b6245cd1b88ff0dce001473496bd101a01e442096c5101e185c6ed8af917460b1498082af0cd63b3c7658ec70292036c32396871d4614ac99383311c9d39d63fe989d2b2539a603f96bc9c5b01244208e1e9bbf00dc0198dee927f036cb824839806a00dc71648099012173a419c005127e20cc41c8dde9cb36a046384ddf81c21a9c357861730fe5af4b4084213572564cbba84bc9b7f08541204839927e180c0028839106724fc41980051b7e180c6ef4dbf9b7e17dc7134dbfb0fe06d430b861b00f236fa49fc833000a185c30d8e0f2f126a040af893e939b20141ce493f927e038c4298e74927f39f449f8ded01ae38ac7448415139a39a4112804b00821a9c34f97030e622fe44c7970d1c9204e430b861b359a4b6a49fce2b127e051472c493f9cfa24fc06e8e6d2df60a1473a493f8c36185c1ea8e89139a39a411280371cfa105449f934911ce11fcbf18e81082a39fc2e98568927f185c024893e9cb35f8c73f49cd939a39626f1c23f255936fe1e886af0d3e03bcb33483981c25754b5e4833800a18644198491257a20e4b5e842109ca17dc6ef80049a771b1ca0948398c32124495e8e7b092a36fa419c0050c2e20cc41c893fad0239ea41cc00535020014420883903163be241ccde31435028641c80a0906700144198dbf350224fc0c2818918e124feca09a811e7e102c1ec8f151c821abc35380af0982186430e8e79127e6b0430c8d3a9cf33cfc02180af1d965be41148e592fc63cd40a28e1d105a397407a943a9cb35f8c71dc7550e9a1efa70ec13933ed37f60a781b4964b185c30c8b249b7f6a0473e4b258e5a4f0a41ec331264d20ce0028407164a36fc74099410992034430b861b2d7a0f54228847f1bda02140518833107a20fc46480b909c609ac38395c52e0536fe59280050992185c30d8dbf07aa378e63885ad1bbf) (q (ReplayFast.packedGroup 6 0x5fca185c77505a6659a146c04f00961adc35582a080b3194c24a93a680af011c021939f210a3f2c14684b90be23dcc02b86d30dae4aa432b907f21860164848825d131e261c1858623217a11cc85b4057851a4e7c02b86cf0bd617b485e8047210a0a3402b86cf255241fc2f88f7308ba25cc52b825d0c46424439090c28bdb011c842828d00ae1b3c954907f0be23dcc9cf841b0e4e1c7ccf09091218642dc12e8623130d015e0218fcb273e17b485e80e500ad17b62f88f73273e18bc861830b14ba17b441c462f906617c47b984b9051a010c7e58047210a08cc3178631216e41fc22e897304ba6a0c84848398be23dcc9cf8a5d08ba566485b48338be23dcc0239085273e4aa432b907f21860c2c57a8a5d0c4617b4cf090b68caf08cc20f86550d1517c60218fcb09725bea2f6c41b083242f422e90b68bd742dc2b0c41933c112e60239085008612e47e5428d80863f2c0239085051a12e614890ae851b010c7e5828d01ca42f406f8f7301c6424403b8047210a4e7c25c82132c3a195c32a907f21861cc412e830b131d12e60218fcb051a038483b80e32122011c84290af06560e8c84c428d80863f2c0239085273e3994731828d0ac212e494c430b86161c248484561818600a40138095012e4aac5f883fa851b010c7e58047210a4e7c7328e63051a0a4c25980c086171c1c023908500863f2c04fc28100b308bcd414057883612a428640558066010cb6a400f801e19440b98ad2801f194402a80050be203542f6883310a604440078ec71cda393c767852b00ae062471880f72ba6027c5bd4057800a0f04357869f091a2bc4768400f906617b442981110ac2194406480050782185c30c8839127e003c18c86272502392473f8e89351239ec29585ea801f24fc2b085f101961944064800f18ee4a04707400f927e20cc41c85ed10a604442b0865100aa016402b80c9000a2b649408e7f1cd66a2473d83b10a560f9418588c7001e5c8a56cc93f0ac2194406492811c9124fe41988390bda38ea429c7550ec22b642ac48338ac217c406a80cb01ae194406487630e9a39f472e8e231d9631dc75992811dc65abc18e81b502aa3904d6183131d3a0ba460745ed8bda17c406b86511cfa05742b0893e8bdb03242b095dd0bd9180600283c10c463a2cb50831d1c9517b621385610be2035406586510192383c73685ed095a1cbc28845ed8ca23a122f5cda735865a622b0c5f10ca215842f586070bda3a122f5c0d70ca2182473e45618be2035c32887550ec215842ac85570b72214c2fb8e7c8ac317c406a80cb0ca2001441985eb17062e842b08e490bea1804b4b8af11cc12e8600286191cfe389476785f50c0220e463b96971e8255d42318d1e970700141e086af0d3e17fc24645618ba20354065865100aa0164002860b1c1e39b473d883918ee0ec42959a8907ca230c47085608bd720cc2f880d70ca200141e086af0d3e122473e8e5d1e5a3cd42958b830bd63cea5c1c0051e6e2bc62318d0e906717c406580d70c32186c08884011c4612dc79d45f18be237fc4198e070ca237b406485f51c020344b8c8de695b3106cb6348338be237fc30c861b1c0e20cc0888ad9080120ce2f888331bfd2b6625b8e0101a2379a419c6511bda00141e087550d5e1d8c34f874d02ee05d42468e050fce4ecc0b28169249e53f22f8c833000a0ec46f586511bda01547038ad91bce2bc470080dd1be631dc6f88ba1170617442f585f11c0a380c22d852b2cfd2e866f48deb0ec61d340ad9ac31bea5abc6f7831305d25bda5c1c651127e37b2578ce070ca237b456c8de71066015402c8af108a237ac6f480f72ba60012578c4ad1bd637a407b974f1c0614ac1844ad99c0e19446f680c901a2033c7008df30bea06d441c87550e9a056c69148339bd619446f688330a56381c70185f10ca237b40aa893f819206d2419c005076220cc7008e070ca237b40aa8055019200140c48e052f32501470148338ca237b406481550ac6381a328c83301a619440668de72dd637ec14297eb1c0d20ce06d88330ca224fc0648ba51e2920ce4198651117720e49418e3a9067033441988bb1c3e001432888391c52187430b97e71c22188c01d80c90c32109c5c18e0d15b2384c3238af1271a5abc70b831d19752e0e06688332e7e389a592c05900ae22143384ad9809e189c9c696ae917703344198853094a389a419c08b0ca220cc9ae48538c32186c14f4833811612b44194841850a02fa419c651019220ca41cc429164920ce05f82851e3520261d883e08ca30364328880901b63b2cb608ed289cf085c1148225108111fe41a8847107106be3948510800b0014bf18005328206ba0f0c6170c3a5b74bf393d8835f06bc0f0821f1c7620cc23f81af03c208942738e3a9083185c30e81df1d19139e993832b2e163a5223fc47f2dba39340cd8e13062a3aaa23fc83d2dba20f4d6193d883c306bc10b8e3b0c2e18740ef81e0862b038c42941e1a7b24c9c1958f1e835f0c540be81af10823cbc0f08833000a0c54b598f3501b63d2445d86170c365c0472180352b8e20dc46b83d508a211fc2708e03092231c20f0c005062a5acc41981832de906be41981e1035e20cc0f08e3b000a0c54b5988bb10822e8c0a486170c36139c01a8827106a211c1ea8005062a5acc41985d908a2) (ReplayFast.packedGroup 6 0xcac1748ee0906720cc4b5c2750e4e2c741858b2107f2272c4ec95c1129a23fcbc08665007e01044b58b010ee619024b5c27507f2272c1858b212b82253443c980d133520ce39388330cae20cc39383f935562632419c833100e0c2c1fc806d0e4e01c4161806f15c606d40d5928d21b920ce38089d907f20064038878b100e25bc35f95c1129a254447f8823074a0ea41a78351035626dc50397f52f0228a4332883312d6647c107496f900e27643b6872715ba25bc3938add07f201b403882c313b201bc01e803f036a06ac81b82e9218925be1d293ef115a51646ed472784ea1c9c40289f492d701bc00b83932cc20b6ca23834690671e5c1c993ce8e4f0c2c13a8727100a2c82393c0410c7609d41fc806f00da01c4039880513964e4c4cd876d2d95195e1fc9aab0552259a2f5c24f27ed0c2e4008275101a2ba42f58b0107f2272c036807313364f5c15287270cae073c4fa97950616202c9fe8a630a260e6c58e84d723091c9e13a899b0bd62c041fc89cb071a0e2c4fa9a931481195e13a83f91396266c15293d7007e44e222bc6c70cad09d64d8845713d609d49ed872712d625043f6d37312be683a393c9b108ae093c1b589eb055227bc2f586ef0d865cacb178873125a10b4c1c991708aa132439387ed14a91c9e01d80410db2122213ac45706d626c44f582a907f201b40388275058627bc2f586ef12f61fa401f8041073644ec8c08833125a25bc4c288a70e4d25be35e8623323920ce22b89b10dde48bcb95896e88af26c44f582a907f201b40388275058627bc377897b0fd200fc020845712e64f6c4198971073627dc89d91812646188c981445788ae26c44f582a907f201b40388275058627bc377897b1b4e25ac4b8880d13020e2c35e803d007e010489c904922e60ba431181ab2ab9115e4f586c31362091415483f900da01c413a82c313de1bbc3e1803b007e01044e891391f2245cc75e89e5039e188cc18842d08ae274c36c8ea493cb27bc1fc806d00e209d416189b113d60aa44e8803d209200fc89c85eb0dde27941748cba93a327bc4bd89d1154e0e2c41949d193a227ba553c9eb1362603469d887293d70fe4036807104ea0b0c4f785eb13621bbc3e1803b007e01045798aa7146625cc4f5898d048a1b1c0e79aab1f1644f489c86570fca1f8c22b842d091a296a553c9ef0bd609d457989b1154e27acd49898c954f09d44d886ef27b635444c64a498d7a1bbc9aa92f1262d288e01f8041311a190435d982a9407117c8c849ef92f62a9a3f6c9b1048a1bbc4e98a1d28521fb4439427592f626c45118a03048a1bbc1528a490fde256c96682751016079c4f7940d27b62c2c0f88a129493288c4bd878310164fa45094a23940626c4377897b14461dfc405870716162fc4a06980d03ce21cc43e93d0944726c4501870712f61fbc4ad8879301a202c5f84a0392f6303a31fc03f008218fa4d8c3f9136125be1fc8967264625ba4bdca23149237a46f382d534d60d3c5018d1f12f537a69ed8de79492379c4ab881d2b8227626f3da0f149134ee9179a0e94470fe44d88a490d7e254c5114a499542010431d83f9136225ec69d8de7152a09143778a490f86503c987894d279a629c22b924113b134ee524845100c64ffc1fc89b112f62a5469d8a2280c7018c00b8015003661926f3c76d13b137863799a4c949329244bd4953849e254a524cde10eea29243218a950ed60fe44d882a5268a4fbc511834f05aa69aa6f0c3f913625ff44ec4ddfa45e5462576c0410c7650345764ddb95e618bc52d4dd9a4d2693a6eac95b11fe67626d3c9950bd626126abc34f27dd35464538a0e9a474eac9b9895f1241347e157938f0581190e01f80410dae190a65dd38f266531c6370870c981f202c4ca4ba5aa4a517a54dc6e126010fe66078ba527b60fe44ec8aa712f6492c4a68945279a48bc98b8a9b2ee256dcd0c8a94981f25ec6078ba527b627641fc8c7115364fd4adb8aa10cca1b84c39951e98e32e949ed89d907f24c5ccc899251445303e2f58a9497e3010457d863b16312eee0228e1c974b2e941fc803f0082280c54a863b0ee62a84320866512f62ea6370930125e20b025d2ca031776280c5d4895912ae2224923897b174a686c5534ba5a7562e940e782c90ede55f25ddc92107f12ea64a2922f07f224845014ba593b2288c5d293fc93a30e2c4e84ba593b20e245114ba184fe0d225c1c29d258e0a5a57ac2db265e082c3cd924295b31cf49744987930e1232569c60f275d2abe35d86c50d7e62345794a8d8d7e1f6a543c6c928e12a0622e86528e3f0e3c0cc43f9955e0fe4543806f00da20144038801154206d45468aa70d7e06ac2cc871f14462976b149a488e3f64cc1ca89d9221e570ca9e8a0287f320045538805154201bc0368807151a06ac0da8017007e01041fc9225140604b4ae189d90eea593c540851d1072662c3db97311492190426b8a95219644ac311911687f301b400d80730e3e16fc2e087fd07f229942889418931f06aca0c4987887a14424b9c38927f924fe0a39050924727d41698bba90731e54aaa4833945a17ac51d4727941617ac50947218d8a1b2c4c2471f80da00542e080c08caf183c4918873285118be36b8773311917c63ce877505a662ea2f6d26906dd17ae3bb99ea86170e3418544b9a7ca))) (q (ReplayFast.packedGroup 6 0x25c4a0c85cd0be20e724bbc9772d1e2aaa4bbca9112ee268401080691022077401f49a1952225ac033806500a201341c58a271bb22684480880b036a27b40d584d112e217842e6855f0a3a26524d0c2cb2d4e4cb24bbca79101629d40d59a0f12be208c1d482af12ed266e36a846a932b1e3c2ac498d9eda117c85949858f6e51924c0c52b204925ae2e5896b152125ee85c8495217925d60338065036925ae0338065036a25aa4b9c1ab12e125ae533804b009a25ac4b885d72042066c85e497180a2012c8948fd9092a448a4b7c5d3225125ae028804b241d259e1249a790fad248e144978690eb0cdc3b34863897612d435c43138eea0c4a42dc53d29a920ce07092808a9f0544b90954b025a04cc2a795fe8f6b005495f933a8f6750d406280c10a22142c04a86f92f351ea600a976e856b086c022813f082e218c15a4071881601c2396c03301ae20a2393c40d0072036c0a388268e4300cc06588188caf056421185750f6a1ea43de87b305f257a428f928e87c300cc4158819106e230c32983e108a20ebc1e746438f221efa31fc01524e21cb4911462f83564954d0745eb8f461ebc19e4545884e151224cc03500663d7a24bda05052249b222cd77129ed0fe621786e3092d0c2e138916484df1b0cc73426d9b1a241c6c681cf0d8e19941369a9317d209bc4458879301209d64058d9684df36343b782e72afe329cadb880b355909b66c686c71b326404adf420f802a1d7c9be933c80e70544a459a0280e300dc600406f89ae1334667406d86ee04041a6406384a60a62020c6ff2ee261acb9e985c807f1b3c340959c8077005402693c4803700b41fe4019a3de3eb422e91e6802f00e422e840d2911005610780150eea0fe401f80410032269400d89a1002e26f442d86410d9e00ec4b389c3275619e445189c111fe1b7c5114017841e0fe400c89a50036268400b876b31ba259a00cc26f003200ec00b824f002a1dd45578073281e1f5c39c836d114623fc5508a950dca288a00cc019041e25c200cc06d07f20a9400b8063041e005400c807100de28b43b593ef069e69ac169820d04de28cc37296530cca628c136426f900a018a037c06d048a0a9400b801507f20064038806f00e6503c57993db041a282c2f58aec80e700544a2895124d2208c1b983a5058e0d3cd35406f848a005c365801500de58843eb834f128a69ac934960680df01b400b876b152901b6036803f008200543ba86410cca216c3678643048a0a9400b86cb041e1f045198a1d0dca288cb29892f0e6a207443a975d08b21f6a036c03f0082005442d86cf054a005c365806d00de63743eb8a0f12a20b4c41196b534d501be01f8041002a1dd4320866510b61b3c39c836d11464f6c33c8917141e5044582406d807e010400a87750c821994152806f002d018e1078017002a1dd413a83f9007e01044e58a4100da11444cd82a504de2c040318641163a1994037c6e51446594c4978739339501b613a83f9139600543ba806f00da01c40398a630c864e4c13782a5133509be13a8017002a0b9c1378d57124509be00b820f04ea29041fc89cb30162862107d3ff002900f64a687da80770fe4d5586571319005e00a8775007a00fc9f1803b061628ec00d8a1300e20fe400c820d138e09d459085eb1616628c33c940d002e2c6201dc30b07f24f744e3401ba7b6005200bc30b07f2271c154870707f201b403882c3061600549ed8afb0d7a005c332830b07f2271c13a8b21100e2b8cc8e892f126e491c411801b069e557a00dc30b07f2271c00a93e734d5005e1858a1300e20fe400c820d138e09d459098a31616199c0f8915a802b0c2c1fc806d002a00fc038872713b220cc061820f058609bc3328017138e2c6453b8a5f0c7e0aa457d84991329005e1078017106629143938a5b07f226a435f89d92b82253447f991709a22944403896a802f09bc33283f90e4e25ac41989d90c7e1c8400b898d12ce25d4ae0894d100e23fcd1e8980802f27643b683f90e4e25ac4198017138626ac371978309a2201c4db401784de199431f89d9002e1b943b6883300760104bc197f7099229bc24184d10b5a2b5200bc26f0cca18fc1fc806d00e21c9c16180151066030c4ec80170032006c01f8a7315e66aac24cc1cf016e3f6a137c727041e27641378499131a4f846ed449984de083c4ec830b05d6297c4ca93e10c5e2bea175da312b8109be1fc87271066276418589c7138626ac3b686e32ca6259a136ca2f0cce28b2107c83314ca083c1fc872713861b8c4ec830b138e1db4266978312cd083e107896b0e4e09b426684cb100e2b72136c06d0e4e0fe403882bf00e620cc228850d002a030c4ec803b05d609b412e826f1eb50bae366824500da1c9c1fc8071057e1bc421780731066114428689d9061600f401f8ecd209a44fc76482eb124a6204497894d0e1e1f5c58c420f8e4e0c2c4c6820f132909be1fc803d0076006401f8f651f1a3e5c17482711f1d09b6393806d00e620cc228850d002a0fe4061803f016e3f7a107c6c113b21f043b687d7099a1b04378842f00da01cc393883308a214344b5801507f2030c4ec801900e225344a288d111fe1c3c385866504de126471083d9331e647c136820f1fcd09be26686c107f200f400c803f00e209bc138998f1d623c4c71f8e9b041a) (q (ReplayFast.packedGroup 6 0x131c21480e5283a0202095d521356608cc10483f70f361bf4c6b8e030aa61e64095815315ea005426342ed8ede073ccf4888705d9262e35f87db12f3251493498c292c74c64260490b8d9e1a04398462d854e61b223ac7c533e902a623a80a91be918ae21f83be88cf1e8470e42f38dae1f3c35c8259316a00c2131c6c304c50bc6485898b05e2203c54f42f195321afc36f8467006e00d4315876d2b8218b44a6894b128a2a4c48b88ff111248bc3b982f305e2385cabf834f058e1cfc5108a0112c61994c8e864b135e079c1c8957a92c7190c2b5880714fe4be4556462b948e258c35f86df006600dc4eb89790c560abc549825f0dae21cc43c887b129a24dc3ed93010e1e165433284c9337a120458b816314412c5e9348966950b67943064993846e0da24c5c90b150a2a640b58a2113261dfc373931712ae491c4c5873906e609244bc498bb2862a84407898a9327201c55644678d92166c01e84669217203458b899312162a6258fc2af006600dc12f490b855e00cc01b8b1f12b621e412f462b8c56242cb20462b8d7a18aa58fc807262e2c7a58bc80f162d388e091931f24e53886ce783c29c3b4aecc2c4e1b8f1e62e2233c033007210cc2cd84669c2f00dc01a999c8c5700dc01c86670c5518b6362940f278e18b201ec8cb007918b601b80390ed618b2131c033006e098a70ac7b928c9005600a92fe9c270054b864e11802a3b92706c0153551382e00a975e917b005445e4e07802a496a701c0152a8137fe00a95029beb0054cdc42df802a0b7a6f5c01530391de600a87789bd30054c104481802a12026f3c01530cd376e00a927a9b4f0054c594d57802a607a282c0150a09354600a93a0999f0054bcb4c0f802a5efa600c0152f492fc600a938c975b0054b464b8d802a49c2590c0152a7d2c7600a943c96330054a1f4b0b802a50e2582c01526092c0600a941a8ae300542b84afb802a4e9249cc01512712bd600a931c95e700549834aed802a4a42018c0150061020600a808095bb05c456e4a0395da280c8cf845d2325280e2318a0295db3e647cb845b1f292ba622e8f7095bb05d457480ed01de0384a998add100a0e841ce838127f60a6c954971724fd2ba640281752a660e74516880f25012b8e8bb9175092a3faa56ec6f532112b563e59970955f0e1c1874aa78ec21d5c3ae874f33552a86a529a7a952b0054213937492cf1b2c4b3447f81a611fa53bc2d52a1129be3e0930e94cb1d94c204a638056497a505c6b5141501c602480708caf5f8c32b43f9899a0fe252fc7cf2981286e2148a1a94b71b14c024a558c3a6a6a528c5bd334d29163ba9284891f04e42474809880a2022420c0e3108129061c88af490730864a5445198b7e20e221cc519087128ee30d9a729467147ccd74a2f8b826a321aec77506b928b63ba94c694531dd4a5e4a238eea584a50ec7752c490c3e3ba830e80af011402b4a198b7e6a9a509c6993361283e3ba987494171a94a424a078dee5e324fbd6bd253d27d63ba92ce93df1dbcb6749eb8eda5f6a4f2c6cf2fad2766361963a93a71f34c0a49d1b19e46224e5c6af2fbd271e01c9748802f0054215823d2749000e22e8007106e028c001800d002d270e1db978893830cc4a3e49bd903a491c16595bf0d220dca4d9c7812fa126c61a68345020a60b24d0c0152f1d215e1c497128fc31b6495041b9809601440dc84bf0fc2172422384c10dee2a8c54881b900a2012c25f87e10b92111c0fd89b3090a2acc4d089b1262e255c40e9a7b004601ac1e98aab0eee215a4d9c04b00a206e455984bf0fc2172422384c10dba26844d8931712b6255c40e9a7b11fe008c03583cf149a135c360870b0cca199c5559465152d26c60dc87e100a2012c25f85c9088e130437e8a9c9343014402581b9097e2acc3f085c9088e0f0c39c8733134256244d948578372014402584bf0fc2172422381fb091605fcca947e183721f849278a888fc32a443f088570b2e293242bc1b90fc22a440338065149a06d442b49a98ee24bb242bc02300d60f3c4d8852900a2124402689a90356449c890907502f2215c8218bad118926a64d881ab224e11747c3496baa4a4d8a3f0c7e103720144025843d09821bf436e83c30f262acc551896b12b64cca4b5c96b153925de1c5968e92e306acbfd496b936623fc966806500a201a415f897d0d860a9c49491990c8e1c323f0ca910372493c3f088cf9512166455547e1809601440dc81fb004601ac21e87e10fce493c559838b1512512c51344618ee21f9a0fdc69d0d4613020dccab303f606e452641fb92e225ac0b589a915562a5c4be9369144d06e65488a670dda25c43e18051009e008c025806b08a2132c21783d112ee26f4a129021202e3f9c7109011119e23442e6846107621014492895b0a5206e4a779519262e0f94af881fa937b132c02689bd12ea06ac83849bd899625dc228806700ca066c4e089bd08c606d488b49c180ca007405649bd80ce01940da8f82936f1d243a7855892ef012c02689769363012c02691192026066c85a49ab9f0e449c22e9118935325ac011806b08821b645c649a5913e26860b58a2692ef42ec80f806700ca01440da9aa292e325dc4b8889f144d25c64b5816b12e125de0b5896a92e32a444bb899b0c2e25ac53c806700ca014402581b50356) (ReplayFast.packedGroup 6 0x3de27a9cf5b2522035c0688f52a5233e0c0658fd29eb7034c06d80cd1eb545d687090e720d210545dd503583363fc27e0d045206a3f02816c147027640b25ebc64717ad25569ca89551fdd3ef68ba8fbc80e3044c038884a9eab034c0668f548e27114432941b1836206cc04047118e261a343885289855e0aa45985285855e2e0293ec599128d261e4c38512a4f71a84359848aa4e3503c3b593caa4d72f34818c2a916513efe81f903103363efa92fc6ff31ad46060a0918097eb0954a21829a978b1c1c5e28bf51795496e0678fd2a41b101c906521f8bb23cfa90cd2190bae176490f5219a432175490a5191809e464292ac25d014d489e12e8b809f93010c7e451e784ba3b928ccc0cf01aa3d4a092c0f70249464e0cd90c2a323300401881bb250d40d60cd90349ee7066c7b95181828a04e48395033827605248195175833640ba858c19b2161457615782a912d1456e30e869f0ec653e418951578aca04ba89fc0e5017d44f60758512a243026414d51198a9a04d27a6d047177641e27a3c6d333f93cf671888369e173d1c79e85d71e9a060c7854f479e8e3a1a862c70710213d1e8628f3d0ba244648838f470ba63d340c78f0aa23344643e686b30d421f249448f4ca2331f3435986a10f9216cc0c68488a20f0574bbd50c5a20e17449bb87c90ba21f2c40890c5220e1d743a99a9d0d661aa435091170e62154c33d8e0d257a534c3e687c90ba24ecc2d98f4ca22f1f2c35486a10f9220443db8730a18b4314883c75d0ea6053c0ae8556a18b1acc35484c30ba25daa859c69f0d5e122243ac8750259429e962877510e90bfe3ba82ff0ecd422e84590a70452086c8ae50a7a116455c10f916ea1170874115822722b51c9e0218f6b214e42c4854808504565ddc41a87269eeb0d2c0564aa78a8e2a9a7afc153117938c611598ea9c471e0471148758a6e21d2433cf771ebe3d9c7bd8f7502720c7410e82e910cd00467e28495211500269e08009002238c2416c143105941d62318af10246321a830c3bf1801000e2068002a0b71c042e19a54913b09249d5889d13b141662108512a0a34cd493494cb246941361578b2c91971b0447f88cb08ca678c38547a982b603bc3d4420f8ec6083a80bc77532d9404e3659a8e91ab53a499147418f8a135c219870f125e4c243a08924802b012c00a400188b6103406b84e111ae235445a883500025d42808c1bd03b93fae0a28149029640e27f3c6af0d4e13027efc09301320a727edc0352b6106be21481ae9f5b57fcb2a4fab8a560c2607b83089c7f05742ba406dae260b6c12983970f2e1c0c1a2834d05320a84036815101c638fca3049b385961db44d94f99a70e0e9c09d81490a5d3e5696695369f1f2cfc1538bb09f1b492497c4f8b8e0a68227c3c1c304213dc688b84631f053db62658b749ecb453c7d5825d230932a63c1877f0f0232a25b9c4d716e53cfe20985689e63038c0404f2d9e5a3d9406d8f5e9e5b035c069903e9e5718dcb194f298dc26722793c43d0dfa1302792c7e90922172c8f54f23809a013c1a14f218cce349a78fc6fd1dc13c4e027823301013c4629b83489df306fc0f14ef589ee13c40404eeb8d461a740258051098d2fd65fa84cd17a92dce2668b729dcb188c5c04ee3998254a467b4cc180de33142688cc084db312c5c4826d19cd1896352869d0c493b863c6867932893b7e8898623220d3b76016802f05c93b56768862320b53b4683082e923793b3e31184112add3b3614794350d711f4e34787370fa615e2765c6f72cf93b2636c85b113513b1e45888f528bd3b163b6994e9d8723d44584eb185ae077a757c4d70c5d3ab628e8ad49d535744a374aaf85aa2aba752c2d30f220d7ca839a872a653a8e16583729d43112c7054e9b92a2208cc9449478bbe251c3ed4e979a762402446d73b05811d1e03a836886430b243e2851702461d1c44683209d2b0b4c1af83129d1f199ca8f4e8b83920d3c1874e79a0b20ba48a64b6f9756489c5b74e758dc20924157972b1526562c496988e9cd316dc6f44a418dfe094c1c8820b1482610c04982a09ccf01f4a64423f847208fc18948d38d82135c4694e658d9258a44994e638cee662272ec7eb249251ba72cc6e70dc253c2727c79d0f364c62725c3b707a5390636088ff311e2432528d3f9124104ae28e85bd0256294271fd773025d38c6bbb845d2bcd2f3615782a5179938b602781bb1aad38a630b87730ecd3896a4f88b09c2f22c43f7933311ea54e2701c2d3061d334e0ac977a98ff06049274a9f846a0c3a458c95d0fde257499987810f061cfc4ae9a0f18fe22c498b8d8f114a1a5437786ed19a634f46518a4106e62a7a669cc7f1162694263fc95d129e1664a964b17883612a4bcf48b19162202c4ae8b16916331fc669880b12ba4c5c4588c0319c21fbc99989210e7a1df43498cbd07220b6c0d58581074e23dc1a788612c192c5e99687ef266624843c08b1699a72574452951a98ff2574a8c4bed983e2d7ca8f8cfc97831d141b7452d8abe14b258bc6ef0cf62fb49b799c527ea325a54fcbc119a631fc9978cea9527092437082af32de60e2537c73934f51bc63788a6e94ff08b4c684a01822e0c4a4ebc091015926be1d493d31281221e21485128f331e6c37e98d735660fdca908209046604ac58e8449295e)))) (q (q (ReplayFast.packedGroup 6 0x1eb43d087b726a21264a3090df0f9606641bb91c3071e5d84c4f915b0cb60cf45409225278e22d414d825117592a061cc8a811d2a0b4c0ec9398a06f5cdc81b50e7811a02b281bc49924de44dca30903721bf060c868d003220540de9378499340a1edc3dd869d226e51843839ab12bc20b143d087cb206e188c86f93aea06f108cc8d989f295a567471491c331aa52827bdc39904b60b74d084a81870e0e6474a82d3333d20ae7b18f5b205a40dc7bd92b121ea20ac9d0883705ce0ba454081e521a141a6bf193ac8c47188c7a6491d890600a422194c289331c1c2f7926f356243b424c8cd302fa05e42414499a1da17bc83487fd0bde439c3db87bb21da49bcaee87072bc20b14d5893510152126484d40a9861a288c953939f29f60b5c05444998bde49bc38395e1058a5774a3087fd2e82439cb0582e70fea1fe43db87bb0f5a2004876902d35624d443e5817f090657ac1e097e30846526c48e829d067a647c3b3901704260b5c947908b09322bccb37848b0d763f143839270a1cf17bc40087fd0f6e1eec9e9926f2bba518438395e1058a6ac484d838f2e821ff487387091f8a439c38490dca1db17bc93795dd0e0e578416288010f5a1eec3db9ab126a21fd43fe87cb231a056466980fb117a616487690619c22163c830518d8bde49bcaee87072bc20b143dd9ab10ffa426c2f7926f2bba1c1cd5895e1058a1ff43fa87f90f6e1eec40093d7161605fc7ad974127a60e3cb059461274a647cbbe8f4d231a1c247e253a585ce40b49e3947521162f149d28498a7af16142d953d382d6171a9e7c767279700bc29350698b52171a24ccf5b093241a29e3d27f1f0e0c4a9e2d19322254ebe7e290e4a75b1a7c3578484a74f1a7c357848c861b0c349535039a0724412758c89706b50c36758830c94871ac4521519d8e12485a873d1cb231a467487353a585523f12185c30b2311431ea4084c2a0d3431c83453a1a23a41a681b9069008a0432161c27f058541860b4858d20c21d9a9cfd5dd03313f260228fc8a7334894b4f539585ae0c4a9c6d8972719471684590831055470ec0c9322a2df170487651419f8a1c9c1d18ff293a327448dc50eda76616cc87691c497f719b43348bfaa26f49bcaee4fcda2823f3489b822522dd43b64e890ed238547168e29126a7274e4c353837734094e4e3e59504a71b606c1cc4f9b87463e6a9c1c7012c0668aa185c30b20154df6b5c8fe6a32f465c87e52ed8cce27d26a6c22f1f0d342e6858d4d1a16133469251b1a5da46c281cd0db0e1243f2816d02d20714dd68c583a322214d8e11e9832a6ab06f40f14d618dc23582942d7572ea605ba938c709180a49c4942528b8e060a6a8b5caf5098144e689c916b05d24122613cc31184e16646145153872652c2437d91f251614e44374ed19da2454a9a2d3032eaa38a28ffd92b251249f460251bd85522f128d4c2a9135d452e208840b23fd43b68769188a137442c84d9184a1db1c248de509b874646d281dd09b2075415e8d4905705d2452a865c1ab325540fe81f90ed05d2432a7f2c049008e010c7f25327ab0a08d4a508766a61f009c9874f63806a00e40198f62a5ff0774ada92fea06b3fdc1d190349eb73d6c99352a38336401a7e4c0491f91495606492551ea940e6951902b027a40e299fc70718c61344c01518da31a46f61d191bca67b5734c245193a32640a299dc3fd345545067e69140800f118c003507dab5e5ecc83e532f867a68727adc0d91eb54c9e7ad80dd01aa3e0a7b0c035006e00cc7b053238052621a945d8a325160cd60e1833505c94366213898697f34cfc5fc8b809ef33de486c531fa2261c24885531da06a43928aac43d09814496892822304564552988c25b261f00ac0b75307961601dc0f252fb8d4a696a92dc61b27d549562568510923f05fc48f5069a0d21c2483c51c5a1c61c248994f4d9e9a40da8cec709315643d28cbd2fb235145160e180309e9b44749588f4d2289451e25f844507f9420e0229082a06f40dc81f495585120af2311c62312a9247e84d891ea1bf0e8c7fb502d828240b281ad0352121188e06e925a8793104431183c924a9001e003919700193f361148221044e45d48a3400d807220ac41b84632ea20034a444f799ef2437c83490e721c63dec7e68033027a10448e25197906e57ca8c7d18f232e10148ce518f8822102c8c75141a2ea4502982d7a900614c0e77c81e325ff18743b35175842e59dc8455141844608ac8a05037a06e1c248234f4d89923d343849174a1eb436438490f4a5f70e8c8bb52edb15645fa868c70921a14b3e01b862308225ab241fc727200d1c86390883f2b2d47164158085106e5d428a2d11d177641c2841c049008e420a790cf211a4944968a2822523893f0e43281d49ef701147e14f77809e08bc0404f679ece3dec9488f76a18f132488e8415080e5d14892509ba1d20ba48634ff9a136066c7fc508981c237f21e4c3c9106d3f168448fc5206a1ff47f651218bb2468a45ac399224205ba1e4c8b507913f0e0218fc2a5831c04c9352a5806a5ba249fcfeb127d2a067bc90df15023f32951c143028204e4835472783361c9c849529f881a0f1a798c04b1e614a6e94d97af07314a4618e835a9f2f1dd41b287be9eb73d6c06980db1f2d3d6e7bc80d721c13d567aa8fcd0196) (q (ReplayFast.packedGroup 6 0x4dd48dd446d9e763b4c3848f50851f0f040028295051e11b28b0d2e925e231c284cc61b0c321abc3539a289f6f051c09d90989ee347c4c7b918a93573dc44d54f9f9f3e117c23191be9f6345847d8845b1f6d458622f846324013e0634e86a505313dc67c08f70965f0aa41578b2ea04340847f887092051033606d80cd2041456e8be91e50e1247728a2c16b0b913c9e1bf839c92c73c9c4b150538282414a5b5c7071dc6342c99f866730222dcc5b54c2d998a2da46928907185130ae615866718593ea622d845f1f514506028974307e64512654c6e1195244d6b04870ea23b1af43618b80a22b0c340f24963887a57644b18482a20f464c89a4f558d7e4bccd3d45bb8b763d5287ad1b32ad543b6213848297332e043338b989f03117c22d8f809ffb3ff40cd909ea0fb56bc83e90948c73404431c86b8a1b30a44a3650cb8b3a165c5f9503b97ee2fbc2cd8bcaa06f1634c1a4f6783363fba71fc07706d12a061db8526923f4d1494748f98882534231ec43d0785188e92a85bb81b2466225ac21d22c1129e25a84a689531dc41c68e1c89331c1cc9592890b2e49aa17dc0e913ad0ace25b82810cc50a2e17d94a0815302a40ac903701525fa40ac84990e0e03ec0bd81190566201c0ac87010aea6a84223828a85671dd487687010b8216ec3fe87f50aea4d44af087bb292a107416282b3343a272c26042b38eea1c0495c862314150a2e0ac87010f96201c3d087ad0aea4d44d5086af088a112495d8e1d18024f52054c4990e021f2c38380a90c7a109c302828b21da15d471f87bb0a265ce491187a10f5a68141598183358a16a4c9342b3887a1c043e5951306fe0e04a4092a12882131a145c63d0c0a109c05484990e021f2c38390ed0aea38fc3dd9223340a0a2ca40828f05660664d6295de85671c1c31e8605084e126448f90ed0a2620043db87ad0152470c3e58701340a0a2ca40828f13ee63342ba92230f7610f425484972116024cc8f84510f4204dc71f93512e6e05fc1c793a71ec60b9c600833d343a15dc47c82b3055e06ac5c08b9d25da2e62159d083222a0acc157882925b622647b348f99ec6463c87281a9035646948e288f90b3d0a2e24c8701015218f4302891f340a1c1c21390ed0a2610f43d08575244620043dd87b71c7e4d448e197370f96131c0889a270c660a2c95595df0dae4aa45408207175a3e3e98e8e659fee0abc1d1960522612a061cc8e950e3d247e31e8605084e02a424c87010f961c1c8768e3f0a261e84d02843d2a260ddc1c09481098e0444aef81988c7b02a424c87010e0e2004876863d0bf62a04aee87b70f76488c0c1919723621c248be463da1da02a424c87010f6e201c3d087ad340a577431e91c31056520414898a3344e12f422389ca905759f44e584c28c7b544c1bb9481283e2c2a2edc6550691121e2cc8e648153126438087cb0abe1c1c2e085bb0ffa1fd4b9b90ed26a257843db87bb2bba0b143d684870992128425284ad084e144c0548595030611c423b98cd061a07942ed9ac52581176e0b3816325c259d401883bf0a2a18f47e2992b251251442ed463da0763e3a054c499090e12b42dd87ad21da1c1caf082c510025cdc3fa87fd0b821c043e580a90c7a0a74b4286b1258118f638382c52bba1eec31e869f2fc643640bf9ac48c7b13243e5863d258102a638384990b761edc243842721da144c25695e1058a57743dd93512e6e1ff438092e1105602a49cf967503ba432c48f8f8f9f1e4372415c7fd0932121c25690ed0e0e16ecaf082c50e024b84400973726a2268425084c92bba17043e5837d0d7218f635d90cb220d121e24c85bb0f5a43b438395e1058a20043dd87b726a25cdc3fa87fd0b821c043e5848727ae060431e84b701265204c8f862302de0cf4bf190b28c7b12642dd8801090e4f5c21e818303021eb487687072bc20b14aee87bb0f6e4d44b9b87f50ffa170438087cb26fa130431e92c108fa450487a463d8f960cf4516967505e65a048a090fd223a20aa243c4990b761eb487687072bc20b143dd87b726a25cdc3fa87fd0b821c043e5915b090e12dc0499481323e188c0b790690679188e3e589a102c6454c129829904223e1c9e74487887a1c1c16285bb2bba1eec3db87f50ffa170438087cb26fa130419e841d090e02340bf816f01524b8431e96810c46432e8658fc4a2b712642dd90ed0e0e578416295dd10021eec3db87fd22dd441e38391ff21b943d698f90dca1db201c9375037884e40d63028574950317ec2ba9aa1116b111c21e85b28cb7117c7b44499900e126231ec6d70c7a6334808846c8933196cbf495e124de196c3dd87b70e0e6ac4162849902e205eca3090368cb7126493787072bc20b143dd95dd2e6e196cac9817f206a440a32dc4992bc249bc38382c535621edc3d087bb10021eb432d88b52bba51843e59351150240de81a90389503060c1bb838f0906470cbf1842307a60cf448e8480916b196c3d0870724de6ac4af0935109321ffc34e86ab116a054c04084232ab522d6383926f3562196c3d084990ffe22d43db95e1058a518481b817f150140de93784990f421ffc3839ab10cb622d4a3095e10d561a743db82c50916060c540d1cb278a1c249d748b58d561a740b991070911196eb9b926f0e0e578416287bb100240dc87395dd0ff6) (ReplayFast.packedGroup 6 0x3de689890c10336409a7a6c707014e109caf29691087a14f42a08f4d0f921b6415e895524d93d3638380a7084e5a447a68f67aee620427a6c5410a7a1c1c05384272bca5a4421e82bd050a49b2791d0ad03364dfa76ada5f0b653a5e26b82409d1b52e43ed44898d421acc2444e7595ea62a2732c39d0be20e3a053c183014d38f600283c12bc64e9c2844e1b8dae6222709c17f264662b243ac1532bfe21d2705ce112765000e06b800295431b8455049b18eca26c202cc40700b111b62d2846c858708bc161493f828224fa6f9c7c5321936fe0a4921e9b6b16649ab462d8d8618b26d3c6c11ce9358635f967a84330864ad24a63870e298a6aad37d22e9290e3538a429a5b10548a54ccf8f2e454a5ccc44520b529960a09032946710fccc24a138dee67c248fc56b1c351516302854490df012c7094867888a28ca1f0c0cb07c11ed679187b490ab1b94c5248098eee533215ac03705691c9e3498a1280b3035c02c446d8f9a369a120cd55099a34b20e1c51d0f9a164c6ab98190d5629540e191c514c903ce670866719fd029e3dd817b02fe1e3c120851d014e03cc2c997ad3032382c158c16b071d026e28e878f30325eb42c98e0b01361abc3e6856d0f6e1eb4408833d2366381c43799ed256503ce05382410e0e16fc40840a78ee20904927851d0f9a029c3c7856d0f6e20040dc80f30b26606435586af0136382c7038767067a46cc53282e5237e50c2079c56f0f6e029c0ba880103721dc4120924f0a3a1f34158878f0ada14a429c853d0b1e0e340b48e110ece03cca30807729424b8cc8d83bf1c0e3c9c84d933f1a163eec76a40f38ee21f347088767058e05ac0b28f5b0e0e03cc040872707ae11b49718cc103920dbc451937310f2257cd07980716dd1c9e3b887cd1c221d9c4c283bf26064a845d6446d842e3f24816891f06323efc01a846d225641c488f80f724e111b623683a31ece4232236cff503364252120c707048211b4393881106ee5dca393c38b08db090405391170e0e1eb43db82b10f1e11b49d98811071e5b5c2e18701265e12fc8dd84c300a2333a236c7b70482029c88b87ad05621e3c39381751012024c0b7846d067920263c7882b097e1c142a092ab26391c9e1c688010482124405391170f5a1edc158878f0ada14a429c853d02ea272c9918f5b205a0f3c7b18fcd1e9a1c9cd0e80f5067a0014b7796c91032230c40499f31c791c9e1e1839f0e4e3fb424c900a8483029c3db82b104820e2c9d99221014e0ac412087b707164eccb6b87ad0f1e0ce629991b28483029c88b87070f5a15bc3db82b10f1e15b412093b310220e3cb6b92ed02ea4c3c19e816f003a024c04c80f301020ce498e919d220d0ce629985390ff21ff480b8a1d323e0a746df4241814e445c3d6856f0f6e0ac43c7856d10021f8c0dc85cb071a05d4987932330c2078c42a8537020205bc04980f3010211b419c824090ab4c3c0f19323079e3d6c2e581b91e9a2154049816f163a0cf42ae861907f52156079808110aa1c9c8104855873e5c3c1ce42b1814e1c1c158991332fa188e36c88108563029c93d856d123a5764834870705620cd63c787ad10220cf40b7837706f614ecd0242b1814e1e3c3b886d909160e2c4e541ff8102300411f40a782fe029a092c1ff0691029e2b796170e0e029cbf193a70a12493c09293b315bd0496053856f2c2e1c1c2b6869f2fc6261c9d380e500ee1a9c35786170c3a1edc1c681dd17f20ac4b01854102490ac62b796172fc61edc30b8bf90a7a049630b86192d463fe40d58df31d1a3c846da8b98814f15bcb0b87070f5a1e3c2b680a710220494289850901ca493cbb985c306ee272c9c1854127663fdc98e83a32261049638380a710221f2c2b796170f5a1e3ccbe812506f60ddc8d9853b2ee614dc8ff8e65275d04962b796170e0e1eb43c780a710221f2c19e997d02de024c1c792ed1f1e1c1c3d68811071e4bb43c787cb067a05bc04c809326461edc2b685330ffa1fe480b829d251e04942dd8fc51ef1049615492c113a1029e2b796170e0e1eb43db878f0f921f8c1c6838b1002029c284924f22de649a053c56f2c2e1e3c3e4833d099215b4383855f0a521144978851d249e496cc5d844123fe573429c853d0c461234a50902d1f92247c97180a7024a58e4c3c8707180e64ac0d58e96824b61e415882af1ff2430a053d11d06323f24163839f066a48a48458d61014e1c3c497892d126e491c917882306de683c1d481ab19f5029e81682af17023fe443380a725b620dc3368855208e049483c4ff9855e0e8c0d58b991ff14bc63c7856f2c2e15b438389cb261e4c8cc93848d251e0774ae6916f8e0a12ac1cf916ea5db1f2c2b79a030a6e28723f6c7ed06dd4b065f08be70b322f7a92dd24f2cbe142280cc0490086406248fd25b123d1aa635486b3098d4aae24c92209d2f3a5c2f052a183860902938c40b28cd233e4678a90a4d752b4bbe855ca443485c8d28709244149562119158a4031d24c9f4f79a5623de28ffc0e53561471632e83faa37f070c32e51bb897e4fb48bac6af0d4e130a7e6d1751f9946ce3e79504a33305fc4c350c39efe029496d50b9a172430c3239084a3270e34408518f8d6e071c57a518d8e0a665c1e14fbb8e123b4499f4ed59daa44ea7d8cfb1242e3eec22e9202a2df))) (q (ReplayFast.packedGroup 6 0x544c3d68338857306ac44b409b8572201415c880105721e3c41f85bf1432026a41fc0030abe20fa15cce65101601c415c899d05460e3c76f85f1073a06ac1d49111115a22ac2de881d245e491475b4edf8546157c76f891d19b62d642cc8f2528453b7e6bd944b19c90ae67328f510abe36646738f231af90ade15b82b90101399603882a30006365c671891d8356376499b409b8a3a2472038c071100a026c709c0031b05026e04d838b00e2201404d80710006157c7098d951af216647324eb9831e47e2732d42312064c2440e87d29c271e3c28e85bf0f5a4e4a04dc071100201c4001855f0136201441fcd9519c63c8c6bc409b80e216fc40281830135156e1cb960a80e320fc4058e1302d6384c03882fd9b0e33746c282fd032e34e217ed7d50dda69f45bf4071907e384c7a881ab0ab6399441f8e1302ea14743e6878f21ba44443d687b70f7614f429c98bb21d641bc884813d22260e3c173901705fa00fc864903d32363b7c03882ad1701156e0d586d30ab63ae429c922f1bb23784d254f519ea2065c6a04f51835636646738f4d1a3a1b4c75c9269126a2e227a6c6c90b3a132c4a34eb98882157c48085dd0bc2165426499469d6f48bc6ec932d19a9384e41f8eb91d6e0e2c3ecc55f0fb235cc0d58e1312424c5ca8c8ed1993a35dc5208bde9c2735cc6bd895712ba20744108ed10bb91f663ec8d851e7634e49b78d3b1b02384c6894f3b9b0a290c9968957070e2074b02924b18851f662b7856d0abe06ac4588821284617842ca88cf276616643ec84c91a5a1b4c9968b870e62256c37c92cd32ba2f9a75bc55f1b0e35f475b859928462e24792c903103a24aa75cc83f1e76202c72bce571612337272bc56f0ada157c72b8cdb151206ac6ec89010bba17842ca93b3099234ec7928d369caf512c6728eb91cad3c9624886d31a5a66f439886f30df261c41cf80c7257a3c9279dc83f0abe339c6c38d7d1e46202c6cc4f238b322ffc39c94ba8fb34ecc2cc8d3b1a7d1f4e3ed87d30fb13b6e3b68c429da30e1cb02924b18813ae62cc8a429d6f0e2c6cc4eab8dee621425e4e5799b6332c9b78d3b19c2330c709d2eb262d34ee3db8c8a9a5b1b4c3408e0d0a0602ac1414d0babb21cc2645c6d332a130261b2808096d70fc45094a43a6164c343ec4985a45e496244bc35114a121d66039878907f1edc40891930716000c254cd9719c62e1462397f326e6257c98b932d1b1e548469e44778b7e156a1bac6c51701070e37686cd04925fccac693730e7651320cbc183249d029e2cc8d788007065c40081c3014e1c1c0cb82bd1d720e2c357869f06ea00141e09a5f35861eec3f284771aaa493c42c828502f6267478a8c7727b200141e096ef0072687c007902d000612a429c84fb2692225c76d8eab16264a4472b44a989523d42001c005000637b2254c0050c2e18647a585d708b63c8223bc1c3032e1eec0538707057a3ae41c6838b06ea11dc29e94632d5e0e7452144778d5e1a7c00283c134be185c30c8f5116d63cea0cbc0a703866b0c1ba86af0d3e00141e09a5f218a185c30c87070ada4f0c3dd81832b764ecc7738f4f1e6e6aec6858d550b8668ac63b81970a823adc70296af1cc2117418e8c8a86eb029c078842703861c1c00283c10d3e060c8cc43359a7624b20e1c3350fca070c92780a70e0e0af438287e30f921e3c3b8838b324d070e38380a7066a1f8c3e482bd03860a26071942f0511070e38380a724464ddc0e142839f76122a0e1c707014e0cd440087bb0f6e1f8c3f287c90f1e1dc415e838d071611dc0e185330a7a14ec2e59327058e4b8c0bf858f322609ecc8d82831a1a1fb46604283907e442a0e1c3350fca11dc38380a7100206e43dd87b70fc61f243c784a90ee215b415e838d07160dd4816817f23860cf47a9887524d626147b193c90386649c37f8283220e3fdc1fd8fe51a5a08ac7e0934910962dac83e41c3838662ea43ac55b1e9a649a1bac3350fca11dc38380a7100206e43dd87b70f921e3c25487710ada0af41c6838b0a6e15042b28875264e1d9cb1c92e30386384c8f8933f16d63b4219ac33506ea5dcc8624375866a1c1c1ba85c310210dd6053870718121c1c23b833510221e543e587fb0f5a59f426191bb06ea5a2274bc43d34bd21d62a18874866b1c1c19a851d0f5a20443ca85bf14324e4c48ecf8f1d420e3a19ac335014e16cc9d9891d0a7a172c3fe94631e46402a48ec335276616cc053899d218a1f2c3d6856f1d2e1c0c9129a0534060a147bc43358e0e060c19a997d10210cd60c187071d2e204438187070ada20443e5847702fe247419a4c958dbe32526a6c703199e094c6a682a09d2f57240534d0d9d2e09042688d0c9f7710fcc564f8f8a3a65a27a6c6ab0d3a65224aac6bf25ea2a323fbc6bf24f1156e28e844132d111de38380a7084e5a4407895e5087a11dc9118f771e9a1b643fb87710f920e2c1c682bd277a61244aa878f0e0a0a841a180690ab6095458e87671ecf041c17247f78f920af413dc27b050e1ae223bc707014e109cb488f670e0e029c21396912bca68b407882c3262a3d3421e84c905465f243d688110f6e1fdc3e587fb0b860af413d9513050a49b4b0c86b90a6a611435d847715aa0b1c8838f791622581436f86670e1e24bc49b92471046587c1d481ab19e9) (q (ReplayFast.packedGroup 6 0x1f7c0128d870482202c23086d916fe1aec351869d2d1e20acbad91451d4a0e8432f9a0f0dc20abc4ad895711fe4c2454d870f099235cc43a85810a2e35a243ac665086610dc7908d090f1a197414884c290572dfcb4791450cbe1b84157882b10ea367c62781cf22fa4f248a648758a2e675497c887312ae4c242c0869908663494a148c2890570abc3708db718ae366c5628ac70f02458465d910323c219b4337835903524e6a32fcda11b7634a43c08517086623bc3f742419016361c5bf8cdd126a4dcc4af9a0f1b42675c6dd410b8dc2668c2c0402582d600941f0968f0fbe202c23086d90d4a1a8c34e87710f9205940b48ea5073a4c9408581991bce2c2c42c8bc92d0a01e403b83d7061a0d3c3d187b910ea197cc0c85932cfa46449c286610481197e0b48165206e1734830824122821d9a120cb7f1cb2655465d410ba64a05940bc810b30320f547d791e923f241d4857410ba64a40dc2e698c50922042c674963f18f9042e6c38b7f126a427487b8fa5239e469c9b990750746066c4af91c722e23fec3f79317341e1584b18809f0f02197a012c3e12d1e1f7c40584610db21a94351869d0ee21f2408598190b26355c1ea87570a4a27bc0cc8de7260e009442c882b04822d0c5c542419ba22e7c12082af234127be3b28179023201ec733922302ae0794b0791970cca5a4c616938d1f520062085c4610db2202cb4787c902ca40dc0858de7260e2e2c5a18dd11b9a319cc2b8b9e8217042c08c98c500f6399c911919703ca2e2c5a18dcd18ce27bc5b74b8b99ee33d460d985716b92d0e5a1893526e6257c3f79a0f0f0236825a1cb9b17162d0c37087811cb91f7e3ef8fc892df25bc7694f3b8ee2549a012cbc9227a00947e647df82d61f7a49ec6e112793ba67748f3a9f931724773cee723c5221e88891f70baa47e23efc3e11f92118436c86a50d3a5a3c0d591031fea43dc88085cd073e3ba425684a52452221c3ef864306564ef414d4887aace221a7fac39d1fdb06ac87b4fe585a60d7ca838791333d3f3603c807d02322c2a7e4c80b07c13f1633296529f7f1afc3709a7c8ceb34346e843e1902219d40b583e09f771b2cd3e4f6384a268e21f0c3e11ec633727bad247103a259a7b1c3e11b0a3d4644f8d8687c319d40b583e098130d9c6044f25b1be0c3a1f0c3e123c60f847928f3ba3be44042ec91da9e4b0f84880872f22f617341d184f309f2473c8d68b0107393b4e769913087c30f847734dd38a0613f40404af180fa679a4ebc7191ba50f8633a87cd0b9a124437b8ee90e4613b427984f9094a12b44eb8ee90e5e1ca43e68b0b2fd203ec2c68fc9318a3c9487f906d220a43ec7e78f7d256204fc20b852b07c22bc487c4f258baa46aa774cee90baa175c8ec4edfa142066c7ff4ecf844a3b3a769d2170bb2487275bd54b0c8525be75b896f22593ade2ea85d7242519d633a8eb69ba71c8c4ebc0eb13ad354e98596568ceb20449d98d531e4a361c6b484510b921c1c88191e1029248ac8ee872f0e5245f48f28229082e4d0c2b4895711d22074442940f0ce9354e9d98f251da6374c6de8da30a2e2e7476f8d53086e23bca244edf8da6368c3c086f7087a13b47a38a5f1dbe2fda799c43711de6602792c5c91dcd3b7e3f786ef103e256c0f392cd281a4dc498c92de9d873b0c4994ed39d6e3b4c76f8ce49e4723d42c04edf9da63b7c6b74ee9a1fe174c87e4ee7a20617548f04edf9b321e043f78957248e24d4b024ed39dbe3adc2cc8cdb0b3235f42cc8ed31acd3b7e75b809b9dbe026c67c4edf9b0e3b7c66e4d2d8d0e34b276fcd691da74d0c4ab9247103a259cb024eb78b92478a709c7191c253a666ca859d1a31271e00292cf138e3a626b1cd350996358a72bc2e904ba2cf271eda0123753806002846308b638023d9c0e50f65384e39186b8979303ac7ba4aefa61e4c8c080930495af432c5e48599179d20fe37b84c683fb07f414d47d9884643b2254c005082210147994379937a22b4930409b95de374a038c07100060e2c1c6880b0f6e20042544071907e2a4441f809b0ada01c4b5e8003030638443db87bb100a064456b87d906f12b5e00280390d5e185c34f9ac3133a1cbcd2f96ef27663d3c77391251d026aec0a3865115ae55ba41fc09b0ada01c4357883f100a3e3c2de96bd030638440bf806503724e9c285483f813601c42b696bd0d5e1a7c41f88051c261cbc76a81b91341384e03881910fb2026a41fc09b00e220140c88edf06f301c40c88e570137026c03880031546268217eced307463ba204dc0031b0601c4357809b0ada000c2af82fd0b7e3e3a17ec1910c32363c3578f8f0b7a4c5c4ae8821324238f40dc8e108137000c41f8d8280e301c4405809a80e30de404d880502d601c417e837986f20e2c1bc80710136384c732c8051b0d384e6c297d51ae61e3c79d8d3926de360498d93170ed24bac7328d1286f3026c402807106f137fe9b9974686f335cc6c3944b19b90ce60258051097d082610480308137384c038c09b02d60ce4402807101360ce43e787ad0e5e1c6c3928183037237fc1bc878f1cca0e1c3e7856d22b218ec9e4837d06f6058c35c91bb327a463a6ffc99d0b9614ee1bb81ab22210de629d82e105c60de46ff4e658f9e5e743c9837916310ce604d838b013601c43c78811057a) (ReplayFast.packedGroup 6 0x1ac43b1816b13420e140288fe716052e5e5cb8eb49dab0e7478d4eb58ba20644004c839000a3c0477e8df9001238da759c23729f12e5e00283c1032217440c093ad172d3a769e08e449cab00149dd8f489c73003c7878e371d2639541128bba972f02348738b9701ea001478093c11c6d06460bd81909c3f2354b2c4191901e20343b181911c765a94d5e831313420e3a6f7c0490086387a41cc005081a103c79a41919c5e00141e08807032220342e886190c3a0d3c3dc96ef02fe37bc74e96791c7209ac75982a3358620e49c789209d671a9c35894bf053138e6002907f1c710da61c389a100d2019c1b44e9d86be37c41c74e399e2e38e478a80091bf537c63aa876313420ddca0b4839800a0f04b7793d9107237c2717d7012de537be00286511e5a39fc73e80091bd920e602380050072209c414883510d607cc41c800b1d3a5ddc6f74df1800a37c475a8eb3001238ba702c0051e823cdc72280091c09389e3f28ed49847001401c96c9081e003c9a488e727752c4e5898c2289cb13947134e4d808e01147264e218e0a38827aec06b00ca144a737cf5d1ef939467288e6f027a3922728c13b028e39422a3c79d1792151c95a51c584a20aea8b6d3a922d9460636792a8a2eb69849ca825aa2db172499085cca19f433c1a351138f9e42cc39286b8a1df03bc94950d591f21302858d0eb063a4352807d00f2162444a797c405081e3cba0eed2e328ca077401783ce9b771b4cc894da1882a104c90649ef9b7636844f790eea2a30ff4505514d8c321f3422395228007000c05446f58dea1bdc2e551438f3a0d2289dd01125ca0792805c30b231245948a891fb215a402c8fa80cf0569412e825916d05d244ea25ac22b096943c611582252285414e32a97c0a087410c0a39052a08743c40a19042a1030854d3682129dcb47948a691d51f4e3b92835d15f22e209c47fd4cb5a2ea4782532ca651969176e2ed8642a0570aa4d334feb8e921d3c2ab450d8e8e143229fc53f27d932d68c0906b027e40aa49fc93f1fd632d2820c045210136ee0a48dba996b43bc0a1814720810b0ebf682c3038d32c66598cb5149232c28dfc56f0ada02027e3c04500863f1a8ddc783276249ca415c231258d19d64158674a36f104c2b34c63a35a318a8d9d1e10a5642928d6c5d1267e543a3a3c0770e8d46aea3d9684a24f449c3f290fc84cf073c3638266a33b4d3c91894dc930b13442ef890312024c244c2519386a262628bad1dd0bb2440a8b9cdff06d945be0e588128d071dcc3419482907f012c028883e8217145c0855159979a2db28a9c2a5171d0fce01783fc84131e6cc7d974307e608228a5c2a5048a09828a3c92b2a622d9a287c5810a1e4cb28a2c0d730bd450636182a7048a099289ec249049e2cd2899cda716e144beb17870f013a10b4cf7512b849e562a32fc2510cbd19f6169831287df1bf41f7867d31c5041608298468cff1e046554203840619fcc34426984d20ff288fc1512c01445e1a78642a22b5f64a2e510dacb244263b58cdea20b10b426150f98992027424550ed8dfa61a2867d8550699432ea0787d70d962e02862c4c90e212bb6ab3868b15da10a425f50c38f1a1dccb1650b384a60aea850c0d130bd425e2ca8a8ca12b5a9c999507f86ee0e6a73cce79235d41c68389102a0fb4b641a895ce8e43010c390507985b6596a7ffcfff22e141d622e9172a0e73e149c45071a35e0e8c8be506b94ca4604820505b8eea2f24cd55047800a0f0485950379cce585a084c109206d40ce88a830703c938fe5918e671c7e144a817c23703b940b603e80750a21409e3979058813302649885023b0924ef411e87be814f029c6ca502199861674672501f9916284cad1992e9fff4fcc8a492271f493fe621094ac9fef10841da4e1b87a6386ca564dd59fee3754bdd4ff78dee130cbdd867b228d3fd607792809f733ee45554ba1acb61e445d04fe3897a5f1425f4fd785ba596a685c6d31a1504963ab876502493f363c88bc89f9310947894fb98b3a29327d7c13f028a40ba7d4d1b7221a0e8c8c3427b84f60e7a18bc4c500520c5a7cdc72f2a913e26230881088df11e4785846e9f0b1a9435687309f07040c19b81349ee71e8c3d781512ec93d767cd8f9081fb631407e966a9e871cbc4084f3996ce135c5c24ed38baa3d12741cf891ee63d7272cd00d215e066c8884dd5883e12fa5b9cb6916e62e6a6e8d20b033936ee09f814b20d536860a3813b212d358e6b190229b3f3a0c79c85d91e851d4e3a9875f068d366e27984f92559358e80f85d91fad34a67f1907f0336433a2b0c5612e2e4c623a5c74b0ea61efa686c6d9322532a62e985d51f05319e3d5879f0ecd313e6ea9a0e905734346b1434384160d0a120c82b0482174c2ea910a985b102c90240878112021c4864bc98eea588a5c5cfb51f0a175c7dc4b6fa43244ac89985d3225d2d4688e8ca896870b741a44ac7a7223662562c0eb21cd27be09e907291ab1dac3b68c4490eb108420d83be83af075c18743758d960dd2048c6b901226982415c24123da175c88647df8d962d9a32fc20705350f8659b8b5111aa2e9a120d1f523de176488741fd84a207f204dc6a50535009601289a107c20904012874d0d3e1f9c04d8f048483090401243e19c220092120cf011e0a1754739402587c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26078842717e1001600480050c12003a002c005001225d40028bc300a2013400485f70019003e002897500110036b4b8a82800b00340048a7b00090036004800501de00340078e3b2b96286a007c00d00123fd4002400d800a182c0044005800a003c006869f08c238440af400580121824002400f801a0024002815d0bfa4ddc004818d03121d8c30b861d0f764a9c0f18110800b00340078e11000a0f049d6869f08c2032c75d400f801e38ec2f1800d0ec6003c0048189254e063471d96c302231d8c9539047000a0f0475f8e371d2637e40d68e571db1003e006800902b6003c708811126ee00340078e11022208ec004880f2ff104463dc800507824eb434f84610d4e1cc40658f8927663c643fe8f4a819700242fb8f08801f00240ad860326ee00240c6800d0f720784254400d82ea00263b180cb0222003408c80cb0222003400487b7001e66ccb84804f009a1d8c30b9ac3062650044e789e90c023c3a007c69f029a00240078191022200141e0823f084e03c43978179130d08fe065814d0d3e1184708819102bf00141e093ad1d7505360be800f80121edc0068111019600141e09ac302be1514228823f274e05340078e512d5e189c9ec8e4d000a3a4c9678f0e847f003408880090f6e032c0af854508f239cc2289ac32802001471b8f0f21e237e420895f482bf044406580050782057c11f800507821abc34f9558847f00340889ac3019650043b183130322002411f880b057a3bbc1428d5518c63bf211fc1911c2216ca0c8c009001a044406585fb0c0a0644d618763061e67020c8c0050782057e9d68de682336b0c18741118012032c3dd9ac4819705ec0888183001201c400283c10d5e1a7c06590692cda1cbc30295e10589032e0c186190c3600240389a270222032cd61800500721eec3db811924de57849a8815f1c224ecc7408e9f20863d3c3288ecf0e0e000c408415f90160b1208cc111001215143dd818300e26b0c40385ef02fe3d2c7008a4d21321d8c18986190c36689c4d0973728c65abc272839d1625044608c80090322060c03893510222202c0af8e0a8223002403881910222060c937973102bf00141e0817f274d04660c180090f762b7a088c17b022200243dd9acf03062b7c34f815f000a0f049d681910c32186c0389a270c2e1874af0817f1c02139ca7c8bf90232292c4e34191801217bc74280090f7617bc17e40718ad601c208cc141028e38ca088c7b7001100363dd8009800a0f0434f861d0c3604640048e3b001a044411f8a1b032211849d696b115222eb475d423f8ec601ec11c830f314106460be800c822305ec006c009001a04440048e3b023200141e0869f03060644b584111801238ec08c876302224a9cb619401188504460048119030638ec00283c10d3e04440c8ca1b0ce610a403b9198822300141e08839275a08fa065cdef18ee13ea006dac50012178c71d400982320024b71817b001a1ee400286171ce63c047828e931e1e1754b88400d82fa00260028e2f00120f243dc81911cfe38ac7408e89081e04440a6883d10de37b47358e0f2dbe087c065800c8223001473f840f10a639240888fab1cf506461e480091c5e04641b481990f72078408c8009079238bc1b4814d10a604440c887b91c710da632887b9000a00e41e086af0d3e05fc2468369101620049de8f5d1c2211fc38f940709ce1d34429987d107a21bcb6f88271e3236bc6fd474d8b923b4c7a5447fa77a0014328803908fe139c3a6987d107a6a5478b96db0a5263fa3a6c853022217246118f4488ff001472a8f4f1c12391c471846308fd0da60bf940b0ca20da400283c10d5e1a7c24687b9071e001401c86190c3a0b9c1b3835f2cf24e2c9ec88531c9a04440c88827108e1d343aa8fb91c151d567a08e452fde39823a6ca911c22308c9d98f408e3f3d3c2ea8f4887930f2445d800887931ee41e48181000a0f0430b81e117f10f2600481810f720f243f2880b03c24ef4254cebf000a185c6fc8e9323ce3c3a1e4c0090eaa1d3425481190012060c3dc81e103023afc328871f07921abc30e861b0b664f5c5d6883f00d60194285471f83023afc328871f079311441e4471f8c3a186c2d98f5d17590f260028df91d260f2478744a98e5e408a004c119000a0f0441c8009275a5ac411fc23f1c0a3804689423f800a2a44708869f02fe2b9c23080f527663a747a0400982320024b6c85852d2a00141e086af0d3e389a004c183030200220f0c00507821a7c30e8eb282bf194473e80dd1cd904663b1811902be38ec50d807b04720784c50817b061d07860af8e3b0232286c03485ff101a1d8c11f89a103c2053438f41e182be38ec08c8a1b00d2201c2f989a10466563c76a415f82321d543a6815f101e408a0afc11903c2055cc50835f2716057cb71817b000a0f0430b81790be61ee48018bf883c32c0c08c85f3100e20340f0819906d20e3c1af8ed483c31ee408c85f31c5e174400280390eaa1d843ad86170c3218743a6814d001e214c0888ba309525a5c5cb823725fe5c2c173967903c2209cb4388471c86123c72f4b97829a04644298111095205fc71c43699be20da2581c5ff02311ac607580ac83233cbc0024119823238ec0c885e3358904660c88b9702ae03ec0af817d0c1a0464403835f29da1ac41ce8eee8d63) (q (ReplayFast.packedGroup 6 0x537c6c0852f0a6207b49ce482d849263749d5882d26e635cc4a89097249d25de380878b0ffe1c1c3e5836b2faa2f841cc97f532320aa4bc0991718861994264877505a663c405480711c7a541cc29917c927749a45e09050905b5f543b58d7f105a34e4c63887911fe48d49b989510fb616549da86d7087a2dfc15789d904ca072404e959d09161994862482d8e6e4aba404d2291ad20fdc69c45af8ed669ea26fc6c3055e21e447f880889bb5a3c5c0449986be00121ddc2af16cd04864068120841363ec028820882430eec0908e890e0e331c1c587e9191205acc928bcb0b920aa473643bb8242343c7448cc709320eec28b8e8a893325dc2ca85af0b5624f469043bb8632048468787811d124ba44ac895b11fe331c24c84dd14c6137c54d866505aa0e2c406816b1e421e3441e8527005e0eeca519a770cc1137e4068b6889330b2424c44dd901a30a224cc7c315a6603c5c041219d26343c744878125d23a742e887e9198e05ac2e486bb12be208c4ae885f12b623fc37087070356494c0cf819d008604846439925057a1264872870f22c20eac0b884dd09be08ac416904e8c43188449d4e939a1e3a2449e8e929d3b3a4c6638d0f1d1226a42ca893c9d27331c745c16b1a21331e6638e888c5318a40e495069d13202c68c4cc7998e343c3c08e85a5d23a064ab8e7fa48e39f649a8b66998f343c3c0880d198a06ac3f7895f1046202c5aa989b198d39ee3998aa085df1e0c3b682c906a239ec96e936d281e1f5c34687eb237625644af811f1112223c411957f05de4f7c9308221036e074cad397f09cf70d443b69729074a1a34b2388ac9ceb25ac3064e3b826a040c71d4e739bb226f44a28957248939b615e917c9cd71b8415786c304925cacac8892d3136175c3874e61a4d2397e4558bd89caf683c9188bd894df491c40e8a6f06d92f660d5989a96eb2544411894d10f2098474583a4899746f4cab915909962dd41528bd89cab3e747c983a31efd1e6e3cd9742901327640e4880888e74db4157932888d311cc23486a69ca31bdc2614e4dacfa12fc37e9a269c9352048684d2f8d921b146974e47ab7a29fca8343458ea20d12722c7910eea3434b054e43a95a38a271dd4ed2c9a4a9a11fc60f0ede08fa57acaf534aa00c2272c521040e139271bc80f12d538cec41947892d7201c4b54e2f830658da713c387145925ae2d285af12d635ec4b585a51af2389c4b585a50b2a683c4ab881d12562df2713c96b0b4a35f24b5c5af0b5a16547138e2f12d638dc190911519c538be71385ad0b5e16547178d951a3610ccd078957261215f2717ce270b5a165471983211c5e4baca9e951917c938e637e94af2c920fdcd42852115e9389e2d78d990b5a389c68e496b9a3610cc4b54e378fee34624b5c96b19c938ce3138d189c5f0c849758921194538ae3c78b1d1079389e21985950afa23d44a79aae97274a245c94bcd979a40c48ac4e1d85524132709d1b323ad37265f982a91b91384612186a6852b514c14a8bf08a8f0394a304005800a151a38bc0050e2d383e002913a9c1700148b64e09800a444a29fc0050a7d381e002911e85f7001417d446f800a11ba702c00520653806002976284f7001413d4dfb800a3dca17fc00505fd37e60028fcc9be3001482d4def800a68526f6c0051ec5379e0029a3898cf00146334daf800a384a5e4c00517913556002966a81fb001407e4091800a02426a9c0051e75275e00289d695df00145774d0d800a5d92253c005094d18e6002863898ef00148534c23800a405a607c00522ad2fe6002929a97eb00145fa4bf1800a3b325e1c0051f592e8e0028eac972f001470e4467800a119a179c00505e501ce00280728a9f00142a745eb800a17aa491c0051245218e002886294bf001452f47b5800a1ed2589c00534691ece00287b296070014aa54ad5800a2b522f8c0050be12b9e002978a893f001424f4adf800a381a56bc005317528a60029a02943b0014bc34a1b800a649a503c0052565273e0029936938f0014ccc49b1800a5ea24d0c005327522ee00298ae90df001494b4293800a0a4a429c0052f39211e0028a06907b00145144839800a5d623d8c0052e650cf6002833c8f13001476044b3800a12ca2b2c0050ac90c1e0028306865f001419742f9800a0be23b3c0052b41154600285508ec70014aff4761800a28723adc0052a4d1d5600287b08e9b0014aa7434b800a0d2a3a0c00525311c7e00292c88d73001495d46af800a4afa2a5c0050a951a9e00286b88d3f00143b346738cca0d3cd1143b187620f9232fd8b719cd19762098569277e56ba328c31902464c9483b46278dc2529454641e983d2617a144d35f000a0a2230ed0bf2259186eadb8ce08c331aac2268c0f0cb9185e22398e88c0b07848a44603800a3ada300c00505aa59ac51645fda7163faa2fdc41f2709178e377912a89f71bbc8b944e78b32354a272c3391ce912a60789026823304f408c44978dca4b4a23fc757136111e637f865e8793169c68642038dfe080a1b4c4691fed0c862cd92eb25d21ccc219873d28aa15e217ec7cd20c10ace3cb9398850b1b043a0423f8f120c820f0c0371d9d06b6380849683232b5c81d415f8dfa0aca0a6c1a52361046610e9290822310247d540cb829e585a007cd1510a2345a006c5ab0b95) (ReplayFast.packedGroup 6 0x12c028804d12f614a447784d10152260490348ef900a2a8a273ced31dde3c0455588ef141a2acc2738856941b2acc5418f011da63bbc5558051009e01345478f090b2a4c2c3db878f0f765f0cd4e85150eca48f41a487830efe2832784c04b00a23b4c7778f0111de15dc467920e91df014402688ef2f722a0a477cf011dde23bc5594f059bc22c3a477c4372892145c4774f019da62aac78097ad15113c067778ab315122a0ca248957248e20744be816b12ce289a77ec051009a5ee2777c04b00a212fc5334edb809e012c3238fe9092a45a276cc05100964844814849524353b563c6925e9da7012c02884bf14ce202c4be806500d20b1476982af15453b4e028804b1d5b3ab48cd4ecf8b964c542e44ecd8e560af2760c44702ee164a75fc6e333b93aee28e87cd0f1e38a275bc8471a753ad6ce081989d671edca904e39aa424c541198a8f02523bd471c4ead9fe212548d04beba2a62faa74fc5d323493a76293869e9d2719945bf469785521afc3e386e5049e1a5c3eb87350e7222841b680af114623fc4869917085a4bda34bc24f0dca1f1c4a68945259a23fc9349779322e1a5c05784c931213a2e0578e8a98031dd4600869e83af009c6008c0903ad0ce6025805106726a947ae4e8b8992507a73bc78b2a4202a43df426584ca0c3a5ccc6ef25f12b665cc83f132e628ba404c6ed016e2022479c78118a915e6479895b15b215e22bfc5990afd399621b8e648aff49dca2d857e9cdb1b8436182af04925cac549892d225d399649d8945246669ec45287371e4531de88d9015033642da19fc33f18ee5fa272dd10b254642a26c3c22704561c326c2d2472c3d360e07381b49b03091426f4a91a98a55343ca87628a872a442a194d49aff1dd441c9a229ae716fc0544d69a49224d269cc703072a681244ec87911393486219810a9a2755fc444990a99bb0404a6249c3883a179473b47a78c6e270c17f40f981f204c4be387a6998f1c1cbfc4c9f80ca01ac28981b89887104c0a5882890930564bf494ed01f24b1495b8537179119560a8976887e7107c829865507e51e9e29b82f8885310a4789410f88be1384424810e8c9f193c3d34c29894a526a4bdc97b1f95215612282a710a92f861bb90008cbf197c6be4a87950e35f25e5cc4105de32725e0d93107024a125bfc07134452da672d96790f7d196e84f865b21452c265e482d31e212b4e0cd90d695231d8c96a45079c6e1832130c6cb26da141c1304a8f809a509a301d8df0c0651f2545c7630269228687a836c83db215c6c38801000b2dfc6c288a11b0607b415e8be1054a215c6c3800519ba2a3c5458393193e682c621838722f92a3e6c288a11b0607b415e8a91151707b45f086e5054a215c6c3800519ba2a2c5479171070e000c6218edb230e0bacbee978308e6105c0a4835732292a4642b87fd1b0d2286732885790ae36145bf81ed17c20a9412286ef000a3374bea95192ffa32ec4ad8c43069e21e416a8387113b636c187485796fe22744ad8879000a33740b58d7303da2f8437797d5048a215c6bf860f08ea60346899795188522764059a0f1b05215e0f68be1048a001466e816b1ae60e2c37787c32faa1ddcb4794b30b2a344c999843324766a444ad480989362344d2241ed83da310c0028cdd10ae3614c928c9f1012361c5bf980f1016360a42bc8091b0e07b40028cdd2faa3b6c42b8c9f14824c6c6c048579012361c0f682ef1885202645081ed18863b6c42b8c9f06a25f543eb895110460e9440288091b05215e0028cdd03da310c5488a4100da64946c0816b02ce058c1028d8516fe35cc0188edb150e344c51d8af31b062684c2886d71afd07b60028cdd03da200442b880b1b0e327c6c182c112ae4c240b597951ae6344c2198581021614546b4852f8f1e20f20f6cb7f000a3374bea8a911b0a07b46c3838702d65c4c6b9816702c6327c3c197ff1242539c3b5895b276635fc47f84810cca1a0454d8d8283db0014c998cdc800b001464f81ed1b0e14bc6c182c112ae491c9d58b7e83db001464f82cd06de20046c2889d03da34e244ec52f1b06228c47f86e3113a19949808b7e913b001464f852f1b06228c9b988ff12a2503c6bf8b7f113a4d040e4959f1a2500160028d870a5e360cd078957248e24d45bf4809855e2dfa002c80918861d8456987cb06d60d7c3fe8005021114ce29980a895a748945f0852f1b060aa4372880918861d8416997d532321c34332835f31e202a400185350a6e541c8a18a63b23e29fa297ce650a5e5f4a4bbc1db007d14bebea895317c214bc5844809afaa20246c295bf128a0b2c9348a62901320044bb82cb1b0e20244ab924714c7587c5bf49779ae65f54a25946f1b0e4dcc4a895bf114320046c2482d8f1e2b5a404d317265a360469c812b2a7635a2297d7d5101225143ed85950a5e4dcc4af932d268634e49278d68901348bc96c9317265a4d0c64f88091b0107b60f68f508a5f259c5bf41ed83da20146c14265832a0c4a0f6c1ed0fa25f542e085c31ae635a449d8a5d0a2e21cc49689450b2a4ecca079233087a35fc45286d711ea2dfc2c08249055e099434990f90e1d07b6bea8977244a327c16681ed1afe1daca4c41ed993e2a2c5478b7f31ba4eac157889d2d1620b439b8733114207240d381a91ad2223c46f985d0246))) (q (ReplayFast.packedGroup 6 0x5afc2be84331a1d008e268894680431b8489a401d8db239b2008c1ab26d5003600e8023004200442ca800d00ca01ac4d4880b0db2144a011c011004200740b588ce803b289c026801d004200442ca800d00ca0144027806b0096008c9b9895f00ce1b640348511262e06545838e6d131101a6405804a80cf012c010828d0019013601080110b2a0034025979508d61c8c7ae404b803a0044010889f00a22b944cc89351cd64dcc58d895f262e3c12010c80d03f6008477e8a828043004400e800d004205ac02584f509d601345688b1b1a422982026c1b91511012e010816b14ce0074a24895b11fe012c00e86ed001a13243478437085e293c27f8acd0e1e0abc4bf404b803a51244ab9309001a1324b31962b10122b2c76a89b4804300743c0804d0042012c51f8a793302255c92389351331012e4d2801c804307ec0268529003a1fa4028804f00963bacbda9437117645343b28757073e490c02791670166227c010404d80ce0194034806b2509008ea37893512d90046011800d00ce01942b18023003a1fa4028804b009a07ac2c2816b32620e741cf922903e20afc00e800d099255440d586ed0dce177c53889010b7a48bc00842bf803a28ac56d931712ae491c49a898283e307ec01141eb8046019c032806900d64a140f581f103f717cc00641f180d201940268067009601ac5e087cf003a1fa400685cb095612843538daf0c46327a0f5c01d0fd2003402785e71d9e07ac5648adb0efe539ca5b8ae5086616c452941eb803a1fa400685e70b96013c76784c90c5e55440d584b10dce177c3c98acb34422962011c04b009a07ac7bc8183004601340258f79003a0034264805103f615540f88781003e1fbc2ff895d347e2b220fdc04d00963de400685f9003a1fa40fd85b1051b202c7ae41fb8bf23d0c3dd907083e301340258f79003a00342648ab525fa24040f89331156d07c62ff800c83d70034033806528ed008e006806500d616942d4858b0a1620fc7ae401f8f02653200ecab30046201c402800d00ca014400f801d009601ac2888a2f02dd008e403880500d2008c032800d00d6144415f83390ffa01440258a2f00ce01340da880130f2019c03281b532ae30148ae81eb1725008e1ca80228373166c52640b381662722088cf9512b502ce58781f1142d008e14686251341008667089f903e2269a008d3170fde1e0455e400d8166004400687d1004220440dc8111004606e62c281b880471e4c2e54021802202cc0328051009601a437d87fd03f628bc2df8805004202a40118a6d156e2b6c1ef82c513060abc8c1402380ce01940da804b009a1614c988595048100860338065036a014400f801d0042008c0258ae1131e29ca0fdc0b30ff21ff40068011100a07ea0f5c59903d507ee0fd806700ca06d43e8804b009a233cc9893d707ba170c53343dd80a2012c86a85c683f7019c03281b50fa2233c0f581fb09a207b20f5c04b009a12c4c9841118b6606e2006c11103d6003455141ef859613ea006c01103da20040088ab303de00340328051009e012c03486e1058a38848ae8a4d066a676a006c011001a02ca0f7c5b1037107ae088801101662c6c57281eb0ffa1fe40f781fb80ce0194025804d036a396a0f7c0510096134426b8a7922aa29820f5c011102104464058aaa801b00340dc4011816604440f585f70bde20344078aa315564c5c4ad88ff00222a6c4be4011a62e255c40e95c10fd2014402586650cce004453381fb03de63c454b8775009601440fd806500460134034806b24ba0f3c162863d07424574c3c41ef804201a44f48773307500463338665262e255c40e95c100a201340088a83136e16d4d11834f07ba07bc19089de87bb63c45028d1f12f900463338665262e255c40e95c112b623441ef83f903de63c498b895b122e1ba40088a0512fa0c7468f41ef804201a44f489d50ee61b5cc1d41eb900e2aca088c80f0222201c40681eb153a01440278ed50f1a198c33086fd0cca29d453c89ad066a5e020f5c051009e29f458a81958dfa53ca088ca9d016617bc088411dae5624b454d41118df60144027880d101e3b543c686630cc21b7433286790f722acc088811d032a27144d18ba912d10656996895b11fe5e045088af70f061dacca18990823b2c6c57f8a1713921af43c182a922c10446028804f009a0d243b282d305b64cb42ac895b12ae23fc923881d022228fc4e4894113e504460888abf146e26cc4f64111af0257044cf401180ca0144025804d00d225f416282af00224232059c4e7100e139c37d8ed30096014425f804f009a044453c8a7114da25d40598a1f02d629ac2cc8f791c5e060c4ff9339135a07c47f48ad3210902ce026804b00a212fc53686fb14e2013c00f801d06d605bc50c8a69016627fc0918651217242f42ec87b70c3902ce0258051097e1bec5388961009e013491289ad035644a483b90d722463f640f781eb080e0f7406880b3023904462738111032a019c03281b512e5065637d8051009601345648adb14322adc1ef897b2036048c05b8a09244a26e2088c4e70df63b4c028804b000a044481288ef09a2481c3db8a9d1db63b62088ced309ce26040028051009a157c2aa8111100a2afa088c05100963b4c026855f0aaa2b0c2cc920f12f61344903811120c606548ee4981800a) (q (ReplayFast.packedGroup 6 0x7c40793b2863f330c44e831f1a39125e68c8497101e202c4a982a7276634644058d1b0faa178c68b8905262d254e4058d1b0eea20144168d1d05aa093c6614497892e232e68e889d900a346224bcc251a32227464382ef092d22762f18d171a321be440781ed03564c5c4ab895d248e217c44e8cc30596587c5b3489d9102067c15180af2859178e68c85e30fab201468e45e396ce202c68d880f03da178c9fa8bc71bc25df431d8d150d8a50340f3887f1a1e4dbc68397fd0faa30942f882a690ff1e0440f4777903e2d9a2f1c80b1a363784643977d0c7634543b58b670f0653fc9b6424f849e255c98b8d1712ce346444e85e31a29093e923881d0eed003e0078b67023b1b8408e400f849e345c3bf800f1d0a3462007c24f113a003c24bc80b1a35093e24b8d15049e34644058d1b0bc7296c36289531196321a127c4971a2a19b435e866f0cca093c5e395b7190e3a04160424f8552093c3708a4714962d9c549959107520e942f180d30112051caca44978f1a199444e87731a3225cc68d86d528ca4c4cbbe95b731622f1c0f384971cfe21fa4b9c89d1a32259e7df8b6691974fd45e3489d913a255c98b8d170f1a1dcc4f2489da48e20744058d1b0eef259c5b346778cee1bfe0b582a68cef1b543bb86e10cee06ac99988b1130a256c4af88f51042341c47f882328461bfc2af868f085a297c5e382a9323a0eac33291168dff15f433bc5952d1e0e2ca258cc28b63165c21984d711950c7ea2582a683b71a140ed959c854f2df42d88d7b063e16c46bd82a7000a336c33b8d791b4e007468846778b62202c6bd45b18b62203c6bc85b1000a336c5be8fbf100e35f22d8c6771af2001466d87d1100a16c233bc00519b61bfc4569247103a25d22d8c97b1af911a635f898b055229bc456892f0752175cc8b42a79c6e11a41538d7d000a336c405897a88d30a9c6be8595102216c46bc81ed1d5e3442153c595100e07b44008d7b100a35e45468951104611a2002c00510160014153831f900235f2153c31f17be35e415486e5000a19dc406877103da52cc68899db0023377c496400596fa00144078d7b100a0c7c5ef81ed002235f2002cd7b000a35e418f8bdf16fa0a9c33b82bd10221e268b886ef8ffa45f2002c31f17be2df46bc82a70d96091433b88071afa001462082d516ea69ec399889d0fdd0016c0780048cef0c7c5ef86771afa1bbc1c583871af631045be82a52e5200160028c9c8cef201c0f6831f17be1e2464e8393100a35e400182a9100235ec33b8b7d057a68ec2e991868cef35ec18f8bdf05521b947aa876d0ced1e2618f8bdf100a35e44008d7b341619de1c38c40863f1e246be86772e2632744b981ed101a35ec18f8d750d8a1dacbff49738356248444b895d14a2310442f834f05aa28b4187816702e256e40ce8d67063a24040dd90d28f1319dcb898c9d072a64cc6208351234e1d1c40392811fda07b233bcb7d071635ec1c38c410eda19dc3658a411aee4c6c6be936d12a2208c40288071af21bfe23481ec8cef0e2c6bd838718821db45be8c9d06a22f2c6be9621100a35e2234cbd916f911663b686c92cb100163b68b7d0d964c6c6bb8b7d08b235d43b987910fa25dc433c8bdf0dde404c152936b19b606ac3e782db000a11a46b387812ffa207c65d8c4103ce0d3cc7883491092389a234c56b101e190cc788d79069e5f7462044598fa2503c4a2922f12f90f7e1fb85b91d6638e42aa431f8fa20c7c4bd8cda863f2f2c3ba8c9d0f061f443e7825316fa19dc939994312b2255c4af87370e72223c46f881d10460c7c4958d7708b2359c091935b0a62191c1ef8ba91a6e35e4429880f12e511663e88459069e1bfc1d482a3055e35e437c86cf101e1a0431d93b308d21cc237fc78f0fa206ac002880f0ad635e43df86651751116668f93f11af2203c002431f8dfe61ac22c878d03ce20f418f935b069e359c29a90c28cef1b7437086e70dda35e46bb8d371cc6656c33b878931c525f64bd95191242336c98b8ed092e725cc6bd497b9af637644a2924512ae491c4bac96716f925ce9d995311a2122a6454806092db104c20b920892d31ab435280e50e8118f60a9863c92c3054c607489da45a256c1a7889c92831ae4c88400d801a30020ebc00d03ad24e60068af4920300347154009801a00223d4c00d0f5123be006916a919f00348df483f801a366a404c00d1811009600680248f2700346e9477b801a2bba15bc00d056d1de60068d2c83ff00340ff470f801a60da37dc00d231d0bf600682fc836300340d84663801a3bd231fc00d1cd10bce00682f2841f0034107463d801a2a5200bc00d002d18be006863e8c4b00346f14623801a38322ffc00d1d4117e60069a688bcf003456f45df801a37d22b8c00d30c90b7e00682de8ac700343bd4513801a37aa288c00d0ef114160068de88903003424044ff801a376a236c00d08d9139e0068d568963003428244ab801a5cd2250c00d175911be0068b8c87bb003453b434b801a2c8219cc00d16390afe0068b18851b003458241fb801a2c020f8c00d0ae107ae0068afa8373003449c4195801a2bca059c00d25dd00c6006803081030034040406b8baa174c7e9406999522e2a033c00d070e29da032c46f069625ba028d0b120dd013e89091a0809b47dc2ec91f08097) (ReplayFast.packedGroup 6 0xa145438d9883e707cc435872c8af316e475996488a5f0a1413642c9b04e08149e4829a80d701ac80e85d71fa90a1640582c9050a0a9c4008d97101a07b445888f50712517c3e243898a2a14bca6d42c9850a20044058d97188e0a9c3b8880d03da543445888f5071652cc025893328be225c6b685150e9a328a142c80107120b24153857917023634622980f194264943708b81055e1dc45f18245101a07b414285b08af31dc41538601101a07b42bc85b190ae012a2bcc5d10dc210cc32685b10af1180636a87710e0e2e24157880d03da0e2c4d494b30b2a05dc68e81ab21b6135c476912687131af41c4968f0daa1f24bca816302ce05f42b18a2d0c020edc70a46bd854e0b246c6880d0d791f16bca804a8d7b07b435e8595127a35ac3c7883d0a2a389235ec1ed0712118436c804b1162193447a849c85930b2422bc80d03d90b2640082a70fee1c1c5c482af05920af45f486e5048a210c68e97951712091437282af0c3e1c1c3e287c9355a312cc06845710ee21ec21b88fd126e350492092e70fc20f04264935525f61f94ad942c9b24a094c3fb8b89055e1af430f87070f92329c4129aad18961dbc0e78351059255fca04888b0d2a23fc75f99db1a821f8468e4825854e1744bca804b0c9a135c412849c90871af430787c5086660bcced47f7854e1fdc4218ec90095215e1c594b2908717443268eae900710f452f47f7901a215a3efcdff2fe51f562238f8f331a440a33bc677100233923bbc4d72662515c48146ad8a3a05a400646778bc6167433b892b16b119de4028ce3129e20842f1859d09ae4cc2326c59703d9168e2cc87d2879b16b427f85a332260f3405580808afb134464245698656380a24ec57d0866012a1a1d5b70f720d0a24bcaf12c2d0cce16987752fd2343419992a684ef08141cf42738f3a2f22127c1211a6907a635687fb2571012e00f800f178e0aa40258d1d16ce1b0c1278cc30166346c370880d03da07a44ad92cd11fe4f4454d8ebf03ce199468390ed1a2e2924a758d150cee321a0f4c04b1a3a683c00f400f803e003c0f486c316cd003e0598d1b003e012c68e86e1125a003c9178cc324e6125a0f4c0b31a36007c0258d1d0dc209cc4ab895d12be4c2442f882303d2321c13b8b6707762a6c973980f0cca1324612812102d60a9c406878f03da20f475f81ab2abe1454683819f069e160438280af1afe441213bc27312ae491c73e8cc284e7007c0258d1d0dc249cc64381e9849e07a4661424f803e012c0078d1c83d302ccc928d1a8167007c0258d1d0dc21afc1278cc301663094ae0876d129a251447f922f24e6321c0f48bc704a60e449b3931b1a2d07a600f80b3184a57044a2922f0096546468e40b98ad639d2059c04b1a3a093c661816b003e012c68e824f198602cc64383872e262f1c15486bf0fa21b843838a47054e4ccc4ad895912be4b3446888ff11be208cc8b97810172343c3c08517034609340f485d110210936a70849d016e134c126972504e507a600f804b1a3a093c66180b3190e0e1cb898bc705520a9c370933312b2237c4af88230172343c3c085170346256c47f97810d7e645c20a8a47149607a40d4985f043e1dda0f4c01f009634741278cc30166321c1c39713178e1b84999895f10464d3c5b341a3834e4e1c1d540b9809634741278cc30166321c1c39713178e007c37082a72666256c47f97810cca1afcc8b84c912ae4c2496682a905aa1dd43e787d10e9a14543fb858127661a6421b82771a0e02bc2dc8e3d31e102ce0258d1d049e330c00f81e90166343c091826b0582257442f895911be1e0c370816b054e5c74abc810b0346145c9a381a7035210dc21d80b90a62210c20488e50ad102ce0258d1d049e330c0f48253003e0b044ab930906320b543e8816b1a060e1c153816302ce1fdc50793b30096347416a801f0f1e24042b5883d0a2a160421684371a0e16e405985551a2e0f64326864903ce199c0e381d91a2907a600f804b1a3a0b044ad88ff0d7e2f1cc8b9781082a4b343e886e10e0e291c5258b6710224dac9e8995d0ba2069c0d481e88097012c4008d1a8097178c00f804b19862d9c375c1ab17b211cc45687391b09012e0b5804a863f1634a89404b863e174400f86bf0fa20a9c9d987db128a4cd4025431f863e178e40381ec863f200418f4497b24a321a18fc4971a0e007c26881ab1a361afc18f927d054d0c7e24b8d07003e13442e887070a120c7c5e3870303561e54b28851d0b7e65dc1ca8c8719860de461291dd0bfe3e3a24bc31f178e06acb9685c31986489464382cd1002346c1bc8bff184a0a9c3ba851d105a281c16b83f109410c7e400831f016e341cbb9801f035617443ca8496863f007c154826b035617443ca831f1a0e5dcc40084979a3611a46618393190e682c612883d0a3a4ecc9958b66863f1744383849109a2142418f90e12a8a3fba18fd54926ee4d7c7e9401f9a3220142f1801f178e3474744831f101e346218fcd170dd61dfc68d87eb12ae20741278cc316ce24ac0b593b2803f125c00f8d1b0faa007c68d88031a31007e00f8c250eda178c68b84971a1e1e1444e8d1d0dce1f7cb2c401f803e330c18f8d1b049e232a18fc497063e34623eac1211a390c7e09088031a39007e0b5831f003e64cc68e401f892e343c1538d190242)))) (q (q (ReplayFast.packedGroup 6 0x4de0bb8f02821f035c20985d3021d04c601a8033108638d201dc0371ce23bec01d8e1902ee3c0c02d81711c6a193c07ac1731bed00ee01d8f06806f3bec20985d9006e38d478380171ca600d407c819b1c3200ec02d88db0acd00de77d80171ca6066c70c8f0702f237dc01b803b80123bcc00b8e530a5214acb8a8ef6806f1764209805b006603e446d91b68013002477f860f0c2600ec43d40098076184c30783c7006e3bec21381311ce205740778081042e002471a8411080a03d47868ef710da1ea47d088651dae224c7484131806e049c77d405d9e1a00e6115985a806f184c307803b253d002601d80390c26183c02e8f0d08220f1401b8e7102623b5c0e980171ca6011402d86110c1e002475e822901b207e2098c0371ce2184c307803b00ba3c3420883c508a20e8c75e81370a8a3bea01bc60f0c2600ec02e8f0d08220f140c28df708c600da02ec1590076184c307842b02620f1422881eb1df611bc75e87bd1dae0e8c02e8e7083d7183c309803b026204dc1e241d39df604de22e845b1bee064c781413182b21854307805f081a101477d8ef708de3af40938e7101ea03bc4368fa110ca3a440e9825d1085049e00b8e5303363864bde8f06807700e400b8e53117e22dc435803b1ce2049c201805f081e103420884051dfe3bec7868ef7026e38d409880e50313066c70c4137802e394c02286150c2603dc409819b0106131470c4131802e394c30a861102b218947898ed735323a9a093c03b1ce2230401c80f9802e394c022805b0336386477683151d7a03640308227043608a41108ed71d4e3c3474881bb06560a44a4940f5802e394c308840f081a10442028eff1df63c3477b815d01de10a43d48fa11d4e3b5c10c8e908077230442780171ca605c4ad78e34806f06247814017843a3374738821d29da38d400b8ef30c221e9477f840f10ae3c1c45b88c11186213cbf880f5264a446429483b11ded005e00b8ebd006e39c401d815107463b5a01dc21d271500de10e8cdc802f087400b842100763b5c01b8e71029e35442378217046a3c3474880f91dfe21dc48d8865112653b471a40f9829e08746f280f90aca04c201bc21d006e049ca6a8efe824f005c09381ed0be63c1a01bc01700763b5c07c8eff006e049e2e885d51e0611c425440f982a618f42378217046a3c3407c8e90807708ec01d4037802e14a401b8145082e3c342378127026d051602d8566826f08742048144806f005c474888510ee18bc7864017802e00dc09b8529020239c477d8eff0bb2104c77f821d00b6184c308856711c2230c1f281459dee44647834137843a4c9201bc0171ce20cb476b8efb043a37940a98423006e3c3429e8755026100de0a980db043a016c30a86130456105401b8e91046a020479880e91c3237dc02180332bde021409b881301ea04c201bc22b043a00dc09b94d4802f0cb476b821d03ea3bfc211801703d6051478684b5046a3a44a6a80f9806e184430780f9026e2c9446341f581da053c1968ed71df6016c30a8611082610647bb80811d4e085c11e8235008e3c347488877006e2464475888500c220bc39680d103ea37dc70c826b2ad11066209814f043a184c308842508323c3477b88772f222462196c21d1bca08ec039421d843a0cb4776403b884203c401d421d8a823a9c3d28eff063218543088ed7043a07dc43688310f4e222c77947a79dae1504753821d0632185430881f710da21943d38e3511263a44a8b87a51dfe21c447588771e563c32449c6150c1e0ba40ea47a78f4a3bfc76b83190c2a18442a08ea7043a07dc43888eb10ee3c346f288931de64b1470187910f4d224e18c86150c22150475381f710da20c43d28eff1117184c307887b881e0f1a43bc6110c1e08ac20b867090af184c30783c690773f0c44947a5ae6e14f629e8f068a830cec7764145845e07aa09bc5411dee012402d80f908161e9207cc6130c2214a42a08ef708160f9202ec60701de188cbd3405b8c2a184402d805d1ce205040a3813b1c6a3b5c72980f906320cc49628ea72b56051207cc05d1ce204ec72981411c6a051c76b81491dfe04dc6f280f880bb017466e8856828b1854307883a80bb017477f8145109920ee17383051075017602e88579ca604e4426c1711c69210e0c28df690770754748405d82020c6402e805b026e379430a86130c225954ad692b70a5214dc77b8bc907ca231c43581f71d4e0cc476b92c5028638d2412cfbd20791fde332923e8a5f14bc6c6462d84de585431647e1907a2f241ce47c58a3a592c2a78558891f4cb4965995c84471e3cd6440a1808a088c1748fdb091e2134425800b01411d3629280308de30924cb246c5828e20ea35ec0b705521b8c2688ebf125a21f446692d729c1193613f98688c03208c5ec452f8c3e15dc297860119ce312c36282cb0ede5262300cc4b0b6218046538577050a36645c481cf0ede344a300c577050a36645c486011b2e19343338d9314825fdc5f4464d9b32500c5c446018aee0a146cc8b89039e1dbc30f86010cca608c47e894b219518062bb82851b32073c3e7876f0c02350421b844317d209143784443962628ec12986f90722110c0b199830061180664588530546090c130401380265bf2297c52f1b3116c630f826d0b6234722ebc8af17b116c6625876f0aee) (q (ReplayFast.packedGroup 6 0x547c13786652b6e2efa2a5c78f0ee21f2433c866125c6152c29c81bf205e430a330c6790cc25cf497147bdb16a1ef42e68def09411ef6416816905bd184630886e708e91ece1428ce68f63048466447a9901a691a3d3cb5516ae1b649a645658aca43aa3d2cdef09cd1d56a6a87911a19193e3278c588e933e7c7d191c08e7b24d460f472da68265ac4974717834e0d641d347138b6a041c30a46f58f02008200ecda7003a0482126c1a9034e0934c2f46ad839e4904c60825e83ab075412f46578c362efa13bc2770691193e5c08cf12fe649a4455880d1b6e2f644058dc28c7b51b498e463988321abc3da8255006104460888b988c6f17c4317451390ce00c2083c76505ba041c289462fb1ea203c2d285b52c7a493c66e971f150a4e2a312c8071b2d18563ce8ad68c27166c52e46078dc64b9a2fad1af0ffa469a179c79530320bca2f2ce65054d176e38192e08ae32f941528b848acb3fcc0cd90928a8b1be43989181013514de3c68660819b033489480d11fb109ce29b82728a8305dc8e142f58eea0bd434f453fb12a5df229ec7071ce914ae73c8e13187d013e02790e481f703ec17c45178be20cca262cdf312b64c5a25fd2412c36099a25dc4d71ed912c644c8c42895f113401844a98e0a26c2253c17f070911c62dc83df262a0fdc7599673097e1554afd850682731c5438e86a6806b04e401a446f85aa0434071956321664ae2062c7cf286a03944e780c4889f29947e09107263a1874114841725490f96a7c928680bf017c1e2c367022e28b214dc7750e52190a02fc29b06ca017c402880f00fe01dc0eb8a2d02e20f9214dc80b00be0b543ba87cf0f2612c41e2878f057e20b41ee869f15ba16cc28f872f089e4a9c943953330fa11bc2a597bd0dea378493f829b100a0e82237c55508365e8c040444f8f261f3c0b3846f0e2e188c27c844e88df688c41f846e878b201425887931016017cb0b83c488df113c6d7405f85aa017c3dd92a680bf1e84405842705aa1dd43e7869f0d722124237825302d629ec0b3817d08e220e429f880f00be039428193b31ef111be3e782d510921dd435c869f08de109c1c0816702d611c441c853f0a3e201402f83a10a0615c47f24471b08e36ba237c159084e4ae4b3a8259120240d2086c23b153d00d602280350219119e273802704a2660c10286ab26f611fccb4445d8406689a215c707205910a639797c8884b174c0f6429384aa2fd4149829c88330b74cc3440d9c860f5a04dc69d01350a3e31984bf1c260a3c5718d42881714bc6be44098c125772203c15b132510164b5881087d31e3493f43e78b360a9a1f2c17d02ce240401240078822001a1e2c3c500490f8ea40946d32e601e499d43cd860a523a1e3c5890b650f160b585b282af055cc5041f3899201360269110836f087c0db81f287633d647b5819b1efd0d161998e3a86830a44b8d406b80d6358a196c7810a2e52ac4a287db0d1a1a3ca46432b807e242c0de9364863f54bc47a804b289e1b2439b873d2a01031606286f70e8102860a1825d01410c7629183be85fb1f343e242f38f9a1ab2161c6d70799075e01781d6851f2cbc5f540698b2a01a211ec79d1611062625d81888173203c05c42358f962a4210ec40912d9086e3ab831e84331afc69742178bea43ba0fcc78d0bb507d61ca8d4c83d71dd417e41d381d20b0a0cad69315d9062607184a6830b18e40f24145832a0bca09bc7ad08cd04c6874906d063a434a096c1670061049e9eb8198821f1b4c24241038e920d12080c12d026614840818ad481f30edc70d40f5895e2fc44b487b081bf4594856831d2371020e39788ec80bf233c3c792010aba2e5c28f81d706710176bf494ed04e64b1202dc1bd34e900ee08089c0806f1c1c73340179c9e5d12009c2390c6e5e84ad44009806e049c73880f500123bfc07c8e35006e049c73880ef01be005c72980f70076011402d86150c261844ad78013108a020c04288c31c32131402e80c08013043c02f8e1900123bcc01b84211bca049c3d986071ce1043e01b805f1c3212b4783405f821e3bdc0988df7002e394c07c8e3501ee00ec01b80091de6011430a86130c22021440d881510d623140a2849107d204dc1f1812702463c3402f8e7103ee05740778fc91d4d051601b80171ca600ec07c8e3501ee04c46fb80450c2618540428817106e049c73887132e9d043e01b8009021e3bca09bc6130c22102c1f1413180123bcc01b834100520f9a087c3b32e9a3c1a07cc0f902e239c207cc127006d037e294803700123bcc00b8e530a563c1c6148ef6806f00dc01dc035006638d40bc8df6806f00ec7388f0701be3c0c2c280371dfe1794776810f1df6184c30887fd12ca172424884b70a523bdc20383e9117203e206fc10f007639c477683151d7a00dc77f80091de63c1c06f8de5026238d41d18ed70bde195a098c03b1ab9037e087809300123bcc6f280df017e3bb414790e6821f00ec73880170312394a02ec49107d23bda01dc0371dfe05c471a80351df6005c729804500b6184430781731bee035c3dd87b700ba3b5a01bc0171ca600dc738803b01ee213201dc0371ce204c477d8413002e394c02286150c2600ec0878e19026e05144708813010a03d209bc5d3026d043e77d80371ce205c471a805b02e65aac6fb8491021e) (ReplayFast.packedGroup 6 0x683c4ad895912ae257c1268879259a65ec46f9247104660344949a4131c2034449a8ce11aa6145419181c90396541c0fb8c53105e1e040d1881886471dc4393825fa9660482126c7711492255c923893519c2271c14241198f22004419a8a9b0cca1dc40ea86c302325484d07895b12ae087c43c92cd10aa4c246a989c7301a24a434e851503ce118429b85950af615247f28c3282331e4419a80110232683c10fc6e125ce20340ea86c312b6255c43c8855248e603437e893519825e5460a41198f220cd454d86650ee21f243618d53341e256c966885512521a740f384610a6e162419e954681af00440ea8a490d861b8410f80d70232645c496922f10fa49cc3f78929197a325c3c081e7262a32aa08cc01103aa087c06b826b0fd21c1c4088a49055e1b0c264811922c21e0c3c08cbd192e11c465541198022075410f80d70e0e09ac3f4840510220af412282af0dc21f0c337866d07424624999895b259a65ec4949a4131c2114c068922f0ba2138446b889504d61c1c15e82af10e622acc06826330be069c1d590dd0296046466e8609211d087e13587e90e0e0af4157824c83ab1b0c0ea8335322d07563e18225048a4b349ac84933481035e06b826b0e0e1e443f48811057a004415786e119aa1f3c16d824703aa35143c087eb12b621e410f980d0f7615cc61d83330691091e38387e9102215ac10f822592b6683a10fc87911fe603454d98f91875035e38387e91022004452480d707be364206bc26b0e0e0af40088a49055e1b0c37081d501ae199463893e122c224c4399878111fa18a462a40d78f36035a0eac1e72552207ca8395b311e5035e6708db10f9e1fac4ad8879301a31bc3ba8fe531e200e60a9875480231b0c01c80d30022369c0ea80d719fe0894122821f15364d043328d5b048e375ccaf843302d63712123d0ed2a42079c43f8daa843f034c01c81d50022369c06b8cff044a091436186e10f8624bc496922f25d21cec0b589250866371206bc1d50632004473d82af0d861b8422c87eb2cb2256c4ab895f01ae21e447f881d1046091c9738a8d074a0ea422f8d87028e0d6c41d825e83ab004415786c30dc23284c0782c10f06256c4ac895722c221e447f888f103a4b9c20a84db043e529c41c8a8d163e347c39c824708be0d541a98323087100460088ca1043e036e36182af0f06458437082c112b623fc973841512be208c4ac888f10f2603ca538839163e347c1d487390496091c1aa835301b60c8c413883510ca028c0ea421f81a6362a008c0d300720abc36186e1043e047400882252ca61ccc8b04011855e1b0c10f801118e1087e01c82af0fd21c1c332845504d60af410f824d86d662f210fc0d30fd21c1c3328455102217441228319055e1b842628af915fa33fc0b58dc5091e4ccc4ad895d12be4b3446888ff10be208c4949a4125ce087c0688415049a617c1d5813d0339131612297fd01ae2a8222acbe301a600e4b8995b708aa08942628945245e1b8432b877f0fd51316884936c88ab034c3708fbb1bae35a498b422599fe5c4c5fe40d380720abc36186e1044a0924549811d2e56369cac8962f07520e94496808901a6051c9738771006652cc0518a571e790e2e28a945e844b08940b58284844b203472b8cf480731b84112845500723284c0788a718d60e2c60e40398b4e0c6411287e90e0e13145fe88110ba2089422a8c6b071e2bf457c8039055e1b0c370816b1b8a4ccc65d97fb12b60d641ab81a9259a234447f8a9b25ce1054126861130b5131622a838f044a2bf457c8039055e1b0c370816b1482371472b864f1bae458433586691102657c2628021197606a40a3843330bd115622a8ca10582255c9238225071a0e1c49a8cfe88ab0b4c3ba82250dc2169c1c38cff2896371430a89351f1a36aa112c039055e1b0c370851b05ce20e422a8f552ca6098420a82252c424c6c2398671028e23ac44d835a88ab00e428d82e701af1cd43998839055e1b0c37087c30fd645844ad895f10f223fc486882330722764973808908aa0e941d480d7044a1b1241cc2af0d861b843e18ba91a3e0b043c1835512b62564b2c887911fe223c39a8739163e60e4973832301ae390404388379c62576a418d39b1c45146e28d88158ed22a8228dc6c30dc2146c1a78831102a1e0470f48318fa21b843f48707044623547e2481580720abc36186e118a22ae455d95c10eda0d641ab894d1eaa594c98d887934ae616a28dc8d52c4110e64138fc304bd00e62d3824504921b0c3708039177e33fc884931b294e594c67098d9194100e62d382470496091434c82af0d861b841c3843917fa2edc4dd89bf08e63d54b2996212636069c0d480388873395c15786c30dc21fa4383864f0fd645844ad895f0cca21e447f8823163e4b9c1d483a5082a069c0d4834f1b0e10e4650835118d6279cb2c87690e6e4e6c1118e2318a110e6370864f0fd6256c47f86c3055e257c41183a51b0e0ea40d481a722c24b9c20a8879163e255c40e9309122e0c64520816b106268dc413882911320d6cae08dc50b0210e428d88149063375cae08c688c9f1ccc3c1877f194229045508dd68b4f0e2c1c68b81101a395c67a8da72896349432786d90b4e39b240dce612c3d205e173944b0c9e1fbc2d5924f0f0236a23e2c3512c4d19860e793cd10f2))) (q (ReplayFast.packedGroup 6 0x74927880d03da05acbca87b108d61b445ac838d133601bc3ba8ce319ce31ec15784d701a22d4200ed24f003a2004069846b133601bc368880d03162e6c5a7888d173d062e0d58b7b171256e45a640d3803a001c59f401d9002202c0b5924f000e203406982af003a312c4cd838d00de0e7471d818b197258fc6d2418b901a06ac8b8937921ed034e003924f02d6034c63a8db313360e340378ca3073a38ecb1f40d3a49e348c65180d3133601ba069c007188d01be1c68ea4800f2004405816b00de0b9c0038f1f1b1e338c1658b8504920dcc9b9895f262e365a003c5ab1002202c927816b00de12440c580d3170a0b9c406959b03ca0694165880b0ee21244124837311464dcc93493cd10f2257c45581d5074e0ea40e7890735264904133834f06a20d5c1ac82ad0cca10443908ca3000e190cbb68fe083171dc4173880d16be341467b8a35146233ac67e81ab0f02225c3f78ca312b625744af8791279a20844118bed24820e9c1d48665045210441a78359055a1efc030855f119217742f0845b09c5034e2d588011016493c0b5806f088e0b2c069824f0db2062c124837311464dcc9e6887912be12fc0ea418b901601bc5c240d38b562004405924f02d601bc173880d0f9211440fb82030e0a22ec06987e310b200944b09a71073a0b240f18b85059609241b988a326e64f3443c895f03160752101c2cb073e44f41b988a326e64f3443c895f03aa080c176924104ce118c8874203975607bc59a40d391761f8c06941f785960b9c121935506e6228c9b993cd10f2257c0ea818b175654ec5c741d5902e37720c5c2ed2482099c0e784632199034e2d58801249e0b9c4068eb5004901be40085ab00de034c0c582cb05ce20340ea8b9f2c3e0924c0888a31b9a5a3c02084df0dbe373a0eac06f03160b2c40d8b8883170b2c3f640d380de0b2c2d5924f02d6203440080d3003a387448e84fb1665034e383880d057a301c1cf917101a6589cbf98249069e228c43c89d9039205ec82540d3973e2ce40d589ae80df05ac069806f040605ac2d5924f01a601bc361816b177e0aa438382bd03162004c5e418b82d62efc1548707101a0af44008cfb073e06ac86e9a9f0316132426b83c90f6101be5df86e505521c1c15e82e70fa21fa41cf81d500de45c46c08f1f12b6692a0eac80d12e22d72069c0d302d607dc0ea820390022d8a0fbc80d100233ea0eac7050b56493c2eb88ff279a05ac17387c90ee2200467781f719c21e34770820303ca34040e786611516320c1ce812320f5034e38285ab249e05ac2238491101a1f2437081d5301e395c6748c7d25f2087c4ad8ce1279a3a3c06986d52d1e384426f41d58e0a16ac927816b05ce111c248880d0f922d6c5ae87713342256c4ac88ff111e550c5a5821f0f2233840ea86650cce2e0426e87e325c61a9c6f7902f202257843df41d58f221dc42d5924f02d61f24469864902420f6436c81d51bde1a7c08484e6843f0b9c40695b70cca087c5ad8b5d1dc266845c0911d189e256c3b784c909ae4f34b2287a6843f0cd454d41f782d62d8c157880d19f616ac74786df1a024b9cced86d52d1e13243d8817f322507563b29229088e0b7425083bf0782202c0b581cb12ae491c0ea946f16b1075640581cb12ae491c4ad88ff279a05ac920946f19c21b9c67185ab0eca689416984470b260b743ac8751249e20341578a9b01a632ec33286d50f7a60f41a787bf2bc207720e5d317341e363a0d1c775101a1f9c40586d90a1104662df82f281af167400f40d18dc20b044ad88ff25ce1b0c157878322c21994406870729660464a908ee280df395c037801101a2035c0fb8011149220343f287e31a4e39b4d6540d7802201bc06880d7101a1f943f1822503961df40ea82450d861b843e1887911fe65ec42a914125ce10b437e809d099265fa06bc01101a2072c06b81a283971b843f5881f12b6011c43c82630395035e3c080110f22075406b8d450dfa539411241f78e0e1fa4202881103aa29241788b0d1abe34cc0e58db100e263f40d297fa8397075415786c30dc21fac8b0919d245a256c337866d028e21e447f9141228a4b9a0d1c06f0022292437081a3197a603c4538c6f070e33820d1c1d50dc21e340d181cb0dfa53944ad92730cfe4ba20e5c1d50c1e0abc36186e10f86325cc0782c10f06229c68f8c3b12b625648b0881f19aa0c6c41e88790a2a188413741a3855e1b0c0d18c97301e1e0c68f8c3b22c20d3c3ba8e9281a3004430782af0dc21f0c068822483474c543fb952081af1fa4383881103aa0f7c12340d1848a21e4720914080df00440ea82451492183c36186e10e0e035c4068771066a2a6c973866501a2068c0e581f71b4e01bca908cb119c2603c1608c6112b60b5423a882d1b7101be6d386c30dc2324c037980f058230d44ad82d508ea20b46a341f783962034008833503462a6c332877103aa07dca9094b31a1107de0e5880d0ee2004452494b31a4d072e13587e900220cd406881a30f1e2a6c370877114920abcced9a0f12b6255c43c9247301a24d4a5981f719c2072c61541f792b621e4c06826b0e0e1fa43c78a9b0cca1b849739521043e46b40e5c3a10a21068e406877103da046615786e133b6097a068c011066a2a6c336866f0dc24b9c1228a49055e1f0c18c81191532) (q (ReplayFast.packedGroup 6 0x191c54c96ba815b474c8e58b230e8e00bc01380ad0dee1bcc06194cf07f63fec8af906b239212545eb40ad90de242c05683d12cba3ffa0b6c74701fa1ee47c2823b04b247140b642598f9a17aa0b6c23b0e8e1f341728d550a4600c412a82ba81fb203c3dd82b1100a3fd401280fd0f9a1c8c38c82ed0d4e05b41ce82591aaa160c8e84259838a3d9a0b6c7cd0e461c6417686a704b2095c0b680310a460e0c6aa42b181fa1c8c3e6871905da1a9c3d7882d038a0e0c7b340fd85621cbc3e687a30f5e1eec3dc836103f603ac27c80fd105a0bf428e8327064a503495e863b25fe3ffa07ec2b103f603bc07280eb06c60d843c9880f100a1f343d787bb004a16245818007101e1f3407e812721a10bb6158880f100a1f343d787bb088e1104225844d0a1603bc3a382df1aaa18542c3802485631ebc3d1880f100a1eec20d82fd056213cc2e642b1800e2044210863b2cba108415884fd0f7218ec17642b1800e0ac2176c7cd0e5e275c77242e9877a149425742c985ba634a07dc199021203ea160cc91112e352a15acbe132610a5638d872513610a162bc931507ee16e427242758356698a0fec6f9056e07f2137c205168504960d298190fd205ac0ba91d1073a0e7c16e87913002081420083491c260d3c68783a7115648bc99681251a85086610c86ed0ad616d42d28505005618bc38998190a3a69643ce85530aae046c094827504de50ca13ac60d034a37449994219901e1f3428e862f2c7a18dc0b594370b6a16940839a590e261da41338505005660643ce8e2931ea086409487d726362514934827528de609461b427599c209be3d5861884cf001c69f41af800e16fc3c78811249e147422096690da605cc0da95dd2502644c246814f035e1564131d2370f7d09760039604849f45248b8825d1f49093640880079002001c153824d049e001c142944b16b1093e5c4824d849a20041278007101a07b4153824704e9093e00387b2849b0934405824e84bf09245d28e170e8a561a127c007054e0a14a258ce2849b203472b81ec848f24ec72f41dd91661fba0eacec3054d072ea8f8ca083870124022853081eb03d414a41a3a1ee469c1d19170826f19dc662401180222e02092d133199904863e386e304921cb2037d1a11d3e468a003c8010242110436c85ab02d601bc003880b08c205fc24683c108ae049409b81a31cae070c6ec87df12121b7437386ed2482363c7708d588387202c0928457000e01bc0b581370346395c67141a396b20b2c3f699cd212904de794933312ae491c59f8e570e7904960038457101605ac03781251692308461e81f718e9049622b81ab0242203400386d90b5611840bf83c909921104246817b02ea202c3b8816b00de04945d58b7916c61b8c8d4946f23263aa459c88a3114a2d4c1a788ff10421e442f0855f0f7e1994009870b20ca1ef488e412588ae048400386d90b5611840bf83c90992202c0b581251a0a335c37192e708f62f62092c45710160b2c40d8d968243202c22b800700de05ac09088010ee2203428481ab0346070c092839d2216566cbfc9185055e0eec3608b89341e47c4627895d0b9a199441085e10abe04dcd1141c3834620040b5806f000e070c5a48c2103ee30f20e1c1a3000e01bc0908f29341e256c47f92e7167d068e400816b00de001c0d18c7518722d1460f86f1185d068e0d5800700de05ac0908801101a14240d181258356001c037816b024220043b8880d0a121f24092839f057a442cacd87a92a8a401c8f885cd0a3a20b4a50914f038646d4174905d030e472a0e1d14f230a033c0ad87bb16061ee419384ab23da42a48f991631eca09c415a41a3901a0e74651910b06a246d409bc747250104960d580070b5604844068509024a442cacd97f902ea5aacb428460824b001c03785ab024220043c881ab0ee2203428487c90346049436a968f33fe04dc28e8a5500e2179c70096710766156209bc5cd2251049603787910ee21f2409b81e303ca597477c930300f604940ea8d0c826f01bc0908801000e16ac0d181ab101a142409b87b90f6e40fc0bd8ee88347203400385090b56566c3d481a30386079434598272452139c2e683f50941070e2d581752d1d068e3d4880d2b3604dc0ee81e4826f1dc42d58007101a1f24c1384e70b9a1474416832f31be2dfc09b9056824320044068007043e01bc631816b1dc65fcc9b9895f0ee216ac3e4867502421474416878f0346072cd07854b260605a40e1839d073e0b7c1fa922883875fcc9b9895f101a14240e19149039e4cb46ac41c3901a01c40ba824103d9068e406800700de318c3b8816b1dc6087c33a8121105a14742d587c909ce6064013802b0bce164cb41839d038a1aacc2182bd0996462a090d7f326e6257c0909a0f038654ec6a1406f834605ac2d5838d133611ac35185930a3a20040378225873a47420d1c80d000e20042e6851d10161f240ea878f05ae1f842d5838d13365e540d182252b361ea40b981712ff2077c18683d70f723ffa112c2d5058e43dc0d591cb1dc619d4cd69094843f2dcc25d8b6509a22db2101c5870bfd07de37184d125ce24bc923893483ab1dc4416418bb16a18e2069c3a114be0e72003c5ab000d03462de98f2803b35549534007900200740b5800701a22cec405880d1836308472b8c1e81a3) (ReplayFast.packedGroup 6 0x132a10fc0fd001e0d9c1b295f906be05ac1ce8399100e09449bb8833251606ec522420d8f46003c01787cd004e162400640fd82ee1f34007854b0ae61e8c17a830709ce0d9c0da80791fea20cc9bb8d8306be1ebc51487b901fa2b746dd823081fb1f343d1800f05ea0c1c1b2835f0f761ee412680fd0ffa093c10f8b83041a402c8e584252399087eaf5821f239515ce2c684e68a9717dc27344cba4ce012a037c06f179a1314265859d242d101606b81b6800f001c20243c7800e0f1a111c0070445049e00381268a6f001c45a4531800e372228dc0072041029e00380a687c3001c1f04511800e3a62286c007158d03ce00380f28a17001c9604191800e064227dc00727ad13960038c2689c7001c58844df800e674226ec0071a61136e00393b2898b001c60244bf800e36c225dc00713e112be0038dca8957001c5674493800e285223dc007155111d60038cbc88d7001c6404461800e32ba22cc0071955115e0038bf288ab001c6014453800e2ee2226c0071581112e0038cd48873001c61d4421800e36f2208c00719d9101e0038a3c8803001c51c43f7800e33ca1fac0071b8d0fae0038d9887bf001c5f343d1800e32da1e4c00718c90ef60038c968777001c65f43ab800e33e21c7c0071b450e360038d2a8707001c5fb436b800e357a1b1c00717b50d560038996869b001c1c74335800e304a199c00718a90cbe0038c5c8653001c5a34327800e31ba192c0070b650c8e0038bce863b001c646431b800e30c217ec007166d0bce0038b9485e3001c5bb42ed800e2e72174c00716c10b960038ba685bf001c36d42dd800e3712161c00717f90aee0038cfe8563001c6eb4299800e329214ac0071b150a3e0038d9483f7001c6c841bf800e35ba0dcc007189106de0038b86824b001c67240e9800e2a92007c16b000e0e3c00740d581aa4ee2061c2dd32d2162c273408b93265d9c0e3401785c600c2007c7af0f72003c00b880701d2022cc0c80c302b64ddc6c1928100f24a3c3208ee4818703a40458017100e1eec14c408b8f5e005c3e6854f0b8216fc3fe80e90f462504403800f01161eec3dc858d1aaa04940ad81732d564ddc940938100f21d1c18c832731460ffc8358fc72396368406141258332564cd3840e98b0a005c3e687a30f5e03a49128589065e2c0ccb0817728da4342074c7bb002e201c0458747250216a471f8cb503d9005e003808b080a2044007816b0f9a1ebc074807916461c4c6fd8125036e16342db9461002d06de03c8505304e3922092c5f70a0a609c1cf91d081d3001c0458811001e05ac3d787b901d217dc2a08173036606e494781fb0c820e747ff40e9800e055c04584050332001c045881102d61f343dd80e91aaa163473a80eb03f60892074c0070116101440887bb0eca50dc0748107288a143473a40e9800e1eec0b5808b0f9a003c4088765286e1ebc3dc87a3067a180cc7a81250c82564c0b4858f01d20b7c7939a7081d3001c3b294372b261f3476e831d065e07ec19383ff01d21914adb826d20d6195c5d88bdd13662f9a092d5930f5e1d943dd87b90f460cf4301928f1dba005e1979a70801f08dca508007011606dc40884050f461f343d7833d046e05ac3dd87b91aaa2b5c29185910b1a57a46fd8e2d037e0d8c921839f051e049420d80171cea05ccc4a8fb1001d049600387bb011608dc0db8811080a1f346aa858d0f461ebc19e95e90f7205ac56b85231bf638b40df8363051e01e425085911c2635c414a860b1fc659741618124852b001c3dd808b046e06dc40884050f9a35542c687a30f5e0cf4af487b902d62b5c2918dfb1c5a06fc1b18e75033213fc562428f810206c4bd18e74837f2c8c1ce8633052906de3d187cd0f5e0cf40b581b70b1216146aa9755065e2c0c91299610b0a05a40bb80c721a106de3e68237037e16340db41bf8f5e1eec04587cd0f461ee4c0c84e71c5a06fc56b8dfb100e0a3c14ccee703d90a3e4038237080e3fd4bfc92811066489403c915b051d0a560038e13069a35c46b78c3f19b23b1464d423b9d5a2f520dbd4a11aa903f600385c1249a2042061d1cb23a647347d2914922be3ebc0db408b81fa022c3d787bb100a203c38d8725047655dc3e6829501860ca416f829908962b9a14cd57734e109661f582fc81871f343d787bb0186355211dd5770f9a0c9419780c38c2a030a0b6d1cf2396174c8e640fd901e022c07e87b902d60d8c3e6816d2502360c0bb80791a1608ec28e8109295a18ecb2e8ee484770d843d787b91aaa0cbca508231807e0f5c7ff416d901e1eec0b68ee903d905b63d787cd0b12161419791d0827f105420b8c2c81bb08a4b5d408b82d6022a056cee90b0a32d2045c7cd0f461ebc19e89cd011602b437c816d1646203c40287cd0f760374a3c87250372054435388bb0b16163c2c8802533764e8a06ec6f901fa242cafe82992cba08c47c3880f100a1f343d187af0f76355456b81c72ece056c061c5890049022e0b680ad1bce1be459188050f9a1e8c3dc82e51aaa103429182e90c7600c4353969d0e4a0e749c4808b1ffd02b60b68b2301fa201438387cd0f461ebc3dd87b90736472c8e991cd082638cc8b880dd045202b41728d5515ae148c703909d008a04fc061886f12160f448178605238d030e38386f70de620ac9c2915f2392))))) (q (q (q (ReplayFast.packedGroup 6 0x2d341ee812302ea42721eec5bf16f50f1e3fe87f50eea16fc3e58a8b0b7e2d342f181ab20de048c5bd4393900a2e12183c951104609e2181c4e50b36167462b405f80be0f141af953314461f3c6fc816702fa05e43bc84cb0fb263c2180c4f334190be62cc877685eb183405c84830f422a0441e401388a20b5418787cf09fe57642418013090235fc0ef92a92d02173c4b1802f210627dc237986f080639bc7ad908b13de4b6a14ec50101561c3a12cc7cd06ba145a036c599054d00163fe86a5000a1d94a7a40058d4a1fe43fe85e90f1620f400284fb08fa060c0b380612a6a59d403682590e8e5c648d54259aa6a1d440c1967504b2488c4e187bf26c65e4c1504259830659d4a9a92e100c65c64bc980751386637a002c78b107a0af42f486a50ffa13ec142847d02ee060c0b38163000a59d41c2806d2232068c3a3948130f108c60b58324843b495ca8c4205a19241ec0cd8fdc84031cbc24b81a2827f4c2440e85a280db1d94171862b006101863e5839305b60014381922504a654f4c99806d094e059c0b1816b040a5cf40188061199e1ee46aa87af0672611c1db864113420b7c24192830c6a0a72030c00500da201cb89839305b608040ba953d244a1f2cba082bf00c25c1cbde806b93a201a67d4842521350186002971302f605d43e5880704a6489415f9741127e059c0b1806d040a00c41c982db094e64ccb9e8f61040205ac520953d0e0650b41629223309203243b3812f288e1eac294813f00c2406489291f504825a1a030c13f127e3d8426d84e300d211440358060827f368409f821d242901ae0f68b6f0cd6029a034c04900864012030c82700c220d445c88db00d2159c80486531f663ed424a977e80d301ac3298068800b0a14118880704b205ac15e839303da001417a859923110bd615e81b7051e0f7c0d586c30d7a437413397732bd9096612c8231057a0e4c3e581770306068c15fc7af0a9d0a1670e857084b30e4c15e88071c5e05ac8c59957098a2e4c2cc91f884630e4c15e88070f1608c4b1b8e2f2e5e05ac0ba8167018e0962118c39305b61e2c667880704625dcc2df946d057a1ebc1a5817503060966c3c9957098a2e4c2cc82b48463333c40387cb05b635543dc800d07261e2c2e382db02ce058c10493cb219d08963b6876b1839083647f8879055e1a643498437087660e497398ef2601080e1ce90f6838f0a1423841ad801a1efa09bd9bd0bbd044e3b986810c8504063b6990281fb42ec57490b4812714340f6408db09a343401686b33451015602190a0803317a41b3835f001a1e8c3d787bb0f72006412685cb0b9251fc046805501260e7407dc18334e1024e41e82d5057e641c1e3408d812612dc2ac875d0a420ce4192885304ae687202ad37719160c9200cc1770f5e1ff43e58365001a1e8c3dc801900aa0e1c3b292b92cea0f74352833d02fa2a041f240558f5e1e8c00685e90ff200640c187650f960d949878a1b02fa4a1c0ef86d7064900663d7836706be04043fe87cb001a1e8c41e8d5505ea0b64d0e9a70801b01542c2800c801f0e7458983a0801b01542d4800f0f46080c2ca80fd00320d941b3835f0f9a1ebc3dd87b9030616240b58a291aaa0c1caaa82c7011a201400690d1306645f4cab8703026e68145fc836f0d760b7c9b9984512a2384c3ed838e801b01540c18589001e1e8c3e6816900321eec3d78203001903ae3908fce801b00341b3835f145232d4868887501ca2022046c00f06be089202ac0fd0032003c1af87bb00aa2014046816b073a221c0f6408d8f761ebc3d1800f003203f402a880501d605ac04640eb8f9a0c0c35c82f90a3a0092046c00f00aa20141af839d0f761ebc3d1800f003203f402a880506ca0d9c3e6808d05ea147407d81ed04821e4c4eb408d8f9a00940cc858d011a003412c880903da03ac77440558f7603f4007824d0f9a0d9c1af87af0f46006451485190f7201543fe85c101f60196ac9820c80ab05ac3e6836706be28a428c83653032139c01395f9001a0154cb087010732094445d81ad03b2044c16f806503d906b61289961088e1f34c4b81c7035a0a44a20841b0c2d044e18099c280ab0d9c1b284e72bf2009c1188055018e1c0cd028027018e09440608079005616442a384cb13a64364c3182de80ab0b9c30e91071ef2105c8688303060229947e081ed022625bc2ea884b267a3a0c7ec929d00a908c6ac9817f21a1087e3e6874d001903f607e87bb0f5e1e8c007801906be38dc3e686371c0e201c1b283670f72087c2f984ff0cc608c471b85f3100e0b9c273816b004e0e7435885470b7642bc022844e84631f3418186b9060a0be47fc84e702d61904013839d0d623ffa10fc00f06be1eec00c85070b6e1e8c31b8e370f5e03ecac9880702d60e743e68e07041b05fcd3840fd8f761e8c00780191c6e18dc40783653092244428380fb8f9a05ac07d858d05e900663d1800f003216442ff40198f9a003c3d187b901fa00bc013800d041a087c0b58231005e0d9c0da8079004e00ac6c18ff509960f3c1af834f009607b400c859d0a3606dcd3282988997120c2408e4a8463003c07e820d043e1e8c1b383652bf200bc3e68027001a00ac40785f70c1606cc0ba8171148a05cc8c881bd03b25fe4c2780bf04626254aec925123d641ac5e84231ae4e) (q (ReplayFast.packedGroup 6 0xc7e09581b51b06585c03c816702c605dc0b891a5063e389a07cc59509b603e4241431f8f72132c26d431b89a2126a12fc59704bd007e128801e8607201c6b842ef900e329a14ec807189507f61cb83e481fb0c0c07e407f80fe07f214dc7cd06790a3e1af829a83af01dc0eb41c7900e0faa095c387078903fe1ca85da81e303c421440a78e3e34e2032d2b70c31007e01399828027004c032828f1b2e007c403806103da54346518599027e08d445683a9188e64cc142401f8026365c032828f19c615fc2f14013825601942bb828f2896338c3e782db052e007c0e38595014e07b4009879105de255c40e940f2496362462386d70d06076c714838706ba541ca99808101fe076414e42ef8256546498b8be51482363a0e3c28f00ca0a5c00f9357148654bc19681ed1a7a23d46b684eb0fa6071c4a296431b1d0a5e228859b063d04de36b81d9026d04ae651878300ca0a3c17789212896311c4ab92eb19c60e1c40e813f003e058c0b3940f03da16b46c48389078a120436b86830d0a3ccc04084ff1a7a02acc4440658dfe338c0958065052e0a3c6b6880703da0cfc7ba885d2a55019614b8d6d02560c641ce824d054e0a5c0918007264a42b418d90af0bee17bc03290aa863716dc8574065a0de42bc2f990a92456117c0328f6a852f0a9c095828f063218bc0f682970636311c1b6823486371e54147851d0bfe20f4add8ce329b216549b989512a150a5e18c831a82570a3c14b82a7194617c462383cd1b2e39cc67189c70ee63624a078851128a363c917812b265a34f21e6c5f1188e16fc9128be5079a018467143cd8fd20a3c31289eb03da0db62ca997d01ad0a5e1538ca306da365c6b68061100e54340068b85051e1f346718f75115a244c9a783a917ca0a8c3819225072e170469e83cd2b7a3e0414b8bf5069a65e40d143cd83ce082c3748d8e86db35b45c2828f2686255c7ba816b19c50d567dd81b0867f06c414743318f1e20f428a8580863718bc12643058dfa5f3a17bc4db1ef10a261b6837304920bf211bc78108b1088676f90fe83a336742d88dac8313056445e4157867e53b20a5d68121864af20a4c181325a0c920a0c147029644b209dc3750fb903f618d832f0b2e0f2206cc189051103562d182a681871d940614049809203f205ec0bd0a25021629c84c080932634231845b1edd01161f795210ae900ee11b83cc8017068c00587bb2399002e0d1800b21ee45c4022803b1f4a00cc06c81490f72474c114841700920abc127956f0c3e5972024c2290066105c0a4804901aa176404291cb23a25ef47fd4045808e01148af8655213901260d882ec807738dc0d1800b02ae0662005d17121ee068c01d909d03a204ec02280d900160c140a0400b9f4a093c8a48221001500ee0d183050092093c0e881b1007501260d190f7060a1dd417b804903a20502182c2290f72474a0e8c7b90f76474c20b91cc80933bc402480472392457c2a88331037659e432c8e06807743dc06c82e703460744127830520aa00d484e8141008e00ec8af414181b20b9c182905502824a920e8cfa501b20d540d3800b80660b9c06a88291fb6002c434905503a20c148a4441d8d6e66d21ccc78b07326582201c2af0f890fee1288255043d0f9610597cb06850f8e2e5913087bb1d3ccb440b3a6664bac05943c78ee606b4340824c8363004c0d8816b113e2d6213cc6c90b3a3a320d8c01300de2e22009c2a704f22e24a25839304f22d643e783c7170a2a8431383210ed21dac3b6859501662e0459f86830dae0b541c381db078a06c404084ff02c602accde82f50ece57ac24087b900250f1e407839383da09e4153825d027e255c70b8b8884f3201c12e880502db05b40308b4d170a2a344a8882303da06ac13c9a13165a64cc59f416d82da0e4c35f8a5d16b10e4e5af857f17350de64a8895f24890c1e47b89510b4507ce8e88eb903e508d618394e282db0a9c037c23502d6178c0d5806f0a3a16fccbb85f1331605b45df8b550b3a54c44a88823342620145af416d835605b43b689bd059622b448183a906f20e4c4f58b2924ca2caa1c9ce1d08090de628e9a250b2a525a0b6cb27167a16744bc953080df08d41c9816b06f2178c4029225069a06ac1e3806f0b2a451c4a88823050a0ea2037c5d109ce0f7489b903702da174481b802b004e60640069225057a1e5c3fd965505923dec037981b088e0f8c26143dd9dce44040548510878f003491282bd069a1e5c3e585a909ce0f1c3fd83dd050a436a1eec169331614942d4981909ce11041a685d12b36595489b81711c1e3decb07981b2dfe14aa1e3d0f72bda3f5a1c9c5e302d60de41a681ab0ba217043fe90f7226e20149c091cb02da16a479c4379846a1d842c6816b16b2178c11a9225165a11a41c942358bc62d3411a837903560f1c3288b7a878f178c0d58379046a0f1c08c818322050f1e11a85e303560de40b5834d22050de611a816b0bc617441bc8399078e14743ca998d02d25aac0b28cdd0a8200c4aaa855d083a267423c83fa878f08d45a6954d16f6048c0ba90a486f32d342f185d12b3608d41bc954d24ea1e2c4029a0532c22e3c9c097f90e062dc42688b2f23090de60bb9992846b2d340b585e30b7e08d41a687fd1fda06acaa6909d02462d6c1bc8b40846b1ff43ba83c7046a) (ReplayFast.packedGroup 6 0x113e7288012888b1c1c298443b9b76004a214c90b0025109670580128843382400941d38e0e074a0cac7070329106e80f801287df375400943e59d96004a1edd9df00250f366858012878b158400943c39bda004a1dfcde700250ee66d78012876f1e4c009439593ae004a1c7cb6b00250ade15b801287131de400943859a76004a1beceab00250dee645801286db3d1c009435d8e0e24421a5c70730650cfe3839848865b1c1cab343239426004a01fc03f00250c7e58980128617188c00942f99bc2004a171c707093d0b86c49801285bf279400942c5b25e004a15ed93500250a864378012851b214c0094285908e004a129d7bb0025093e38397ec849b1c1cb98423f8e0e5792117c7072a91014e029801284374fd40094217a6de004a10ac63b0025084ea108012841f1a0400942078e0e09320fac67b002507a6402801283c7203c00941918e56004a0c7c729002505c6392801282db1c8c00941678e3a004a0afc7190025052e38a801282931be400941458dee004a099c6d3002503fe367801281fb1a2400940df8d0e004a053c7072445027e39780128117140c009408389f2004a035c4f3002501a6276801280c713d4009406189fa004a00bc70705bd001639880128007018c15e80632446201c1ca806b26ee078c031880700d6004c1ca8005000634e43c587cf002e31cc0534017802601ac0318069072a001440380032446020c0309377002e1e2c3a7818301161a8c69c85c704a61c0c150822f02e20b143df83870e8d022e3e787650266201c69c85c704a60e5452f8863051a64cc04582410aca0ad407e8351013d005e03488071a72171c031922300c204cc9bb806b00260e5400280030f161f3c41e9479014e037c16f8a5f0952111400b953509b60ad200bc2e1002d037e3c587cf1c52430c0fa40a781b24d8cc7682de80d3018c035878b0f9e004c03483951a72658c053821b001a35cc030922305be04cc3b98e29218607d49b181ac80d30af4031c16b00d234e41ca880702ce01a41ca8005100e004c0018d3900d603fc381806304a601843c587cf2e5a218c25b82df29ee1dcc5b4802f00560b8474e409f991232b42cd83d080d3201c035832500d2201c035819100c2004c14280df013e467c26b8b2906463a6c49540df83220e0c5de8b3322f603e41c38144813f01a4403806b03220a1481b81ab21c501ae0b6839500d605b4c998061100e004c1ca8005000634e40b5814b0f1623e499289a10dae060c0ba85c7326212b412099310b8e004c0a48393055e462404f815f18e6037c6598c1130a232820a4c42107a20e3c0a483c881ef1afc07b416d857a01a4403814b02da0e0c26281ab03d200148c4818f21b907a63fe928d02ee46920b6c2bd00d2201c030814b00260a140b68a8d12a2208c5ec8bbd01f22ed41c386ef0009052e0b581e902965cb4380801301520e541298d39100e165412e82af0bc6083c911820726ee0902107cd39072a03fc25691870ba64612103c4ad09de13a47bb82a08297201c0a541e9900e052c1ca8d3902cf01ac2e3414b80d2142a035c14b02ce01ac0f1c2bd32c6201c9119773000a060ca3184db056a01849c5406b8296078c38181672ee6201c0098005000607a4030838700d507a6cb188070649078ebb98807029614240348013178a0a148c2416782ea00120a5c00502ea07a43c581e300c25dcc002838708ee201c009800300d21f3c1be817f02ce052c03582850a164622035c78b0ffe201c07f97bd28c21d1c035414b80260a8c15e9223267a518cc2194792716120c0f3822f3262052c162825d0ab201e436185150672392cb0782070dae199427186a70dbe10b43868931125e2454984864b0b021ccc3c38d6508c107a60c1800483c71c0c15e82850ff2462a0b8c281252a0f0a0a4c23f095d05165da845317660be45d740f78b32008a002c16b000a03dc03685e281f31db4c7240f781ee5c4cc148807002606e407c82ed07a20abc1a8917128f617d207cc00501ee648c171875130521c0cb3a8807002606ac12e84db055e05140f190f72b3605c4bfc80ff106644e2002c0f7100e473cc918d390e0600140bb817d0302083c09340f7857a0a148b8406987b6004c15480690ffa0ddc8be406980c2201c07c80f7231661e43fc8aa710b64c949c5947f2ee6153403d902d034609ac3e7818306f654541098069061503de40380f904d60184a3680f72902004cbb980a932e605240c1874700d246220a4c0f904d65bec00540f984d659940b580f700c2201c0b3816302ea05dc0b99675006203e40a481e90772625426d918883d359d413597e1042a0c2c26d8a3304ba078c1274149900e01840ba817702e6058c0b39675006203e407b826b0f1603bc0a49059076628ccbf081e321020c2c127825c829303bc0a4869d0d461ffc10b83be8293261c8c4841b0c56136a07cd67504d61d941469817076e0e1410a86a50616123426d40f780c2201c135878b0eea20f416a838702d607a407b9511069659d43ff8163264a1a942e38a812a8e03e4b32812b2c2e23ba07cd87929025becbde8079029203e48c440f7870e07a40b5878b107a1dd4030880704d61f3c3fe812b1452424418f931d0c7a5beca409973070201e407c91a5064a14dc0be86a71c4e413c23e87bb01ee46548d1804f2781))) (q (ReplayFast.packedGroup 6 0x201c056801b0f16013c0548023016e32843b981ad0cca19e464a8b4d2ca64c043b689370c02304205bc0030b5e25349e68879016e132408185a9169a0abc08286ad18150416c0886eb1821040e2be8c88816f000c4a29269016e253447f92e7169902de34a86e318f23a8c606404f83d2201c056801b0a3a16fccc5804b004707b464781ab0b3a008a01bc0ad03d2000c00d87cb0eea00dc05481470f761edc02780c302322e8c2f18595058e06ac5468023128a17b463c404f80e21d8416991432a0e156c29a8a62806f07a400d80ad100e040c05b98f10cca013c2548036809f1d84291878b05a617c4c78835f0f96013c3fe87f92b7a39143a181bb2552045c053821f218618c41499958809f63c43b085fb0be219943ba878b0f96489408289272fd2343474a842b045e07240d88e1d0c5a013c11d41059d9a387431e41038eea201c05681e900361e2c3e581a506e20d7c3b082d331e2199401b85f10a462f0cb058349020606ec25041038cfa061c2b44037800600dc9128103125e24dc40e8823151a684c28541038d7e5e045df850b14ba2f4c6b08bee80471afc01140c3991e179463d40b7969a000c0f686eb18f502b640381e90006049405681ec815f05dc08340ad803607a413381f7036d01de03b86bc80f31b5c3b986830f161f2c381839732ee5dc400683ff0c72148c51940778d1e1a3434882a9016e5384441831a806f171c3e589650931006e0f48371006e01dc00d866500f21eac2f180ad015e030c081832f345e2eca081c57f0371030e0d582cb2352206c5988bff018502be33280790f5602b401b880707a201dc0dc80790f161f2c3d58665015a06ac380803700060b2c40d82f3127651bc45588a50752217c151819f015e5a1450d40ad800602b409240eb8dae062a056c1ab000603acbb98701340a01dc01b8003100e1e2c3e58393055e02b467086df1aca25543b68599183102b61a19a6f014e343203cc66500ee000c4038701072e1ff4056810300f20e0c1e484af0dca0aa4c8c82cb0d821c444508e8b071901e635f869700f1040e5df8c1b05d60eaa056c0370cca0e5c0018807035602b41e880eb977e40acbc040ad835600dc03b8397019602b412381b923520bf2065c0030249030e0d580ad127622acd0983de815b111422b89af065d01e65da876d2939006e1b8807700060d3405685c301521e2c00d807931be0d1a03cc01b015a00dc00187010f161f2c1b087fd0f5e01e4663834b34e101e603c833d1fbe05ba03cce1d22e1006e05687cb057e02b42e180a9100e1e2c3df87fd0206030c105801b014e547200dc1a3211237f4065965500f2006c8c640c3ab9238740d181cd2ca902b63c5972f00ee000c1a6922503f101de3e5877506be1d8403b98f11cee02a40388533047a541c9128a7e80ef00dc00180772ee6170c3cc8397015a4c3cbe040ad80ee5dcc1cb87610a42147c2e1879905a602b4351843d08921bec2b18239065a02fc0ca40ad8ec201dc1af878b05a60d242a49773072e170c380847880ef0b4c3b0835f006e1dd4380878b0f9601dc91280ad069234343b1810500ea551c2939469098d02b6912878b2e5e1d84380833b07e602b429398470052131c89f84bc815b08cc169835f00560454159867d0cf24aa203bc7610006042201bc78b32c200342e09225088e201c38080c3053601dc962833b066e1e6c01b9a2d331a3e3c63f86151d7605a423c977d0f5a0fb449f80eb108265cc81c8e6f015a465c0a68f210e1241d2075c7010922130c2fa823f096a39bc8be82a9074662ac5fd80ea806f003422385c1100e1c04054960f3316547403a8037218d01de3c584470b820824054807707ba06b2104c5c1244a1f2c28e987715b205a43d685e680ef1e2c00685c1244a111c38080a92c1e637c76081690692059423c90d1017e082403c807704d10a6e2f880a931e1030e2e092250f16658406181f9ab92387437740c3888e17043c587ab05361edc00692250e021f2c0618f8f095a12f4261841f288207e4c3d812e895f0f241c199f9075512b633285c1244a201c2648e1d0e2223fc45783a9095306ac0f6437183d2000c1b885e318f61bac0d843d18dd60e4a1b8c1e90006201c1e8846b03562d34c4d8249115a491c1b84097812e5eac04a83b8894f0d3458543478ffa0d1a06ac8f112960352251c4db23f103160b680c487630d348e840a1876220940508204893f0434663403b8076066224dc5c91cb1025e04b84a32f550b7619782dd2a3e0bca1b7c92f125a491c40e922f25d21ccc39f878134f60dbc208427382d60e7a0a0c1411f6e43ca0abc5cd1cb1051e3ba82730a85050e403839c8283051c09e814102863a1c83b81572089066e7b4819b1ead125611c8c5e88fb694c99941db8dae076c27f4479b2ea131a23bc51d334a592a0e5c1cb169911c60348e96888704cc4018442826f0d7c1c38e271c06288cbf481371fc90ece12486c732bd0a1e1d082870c99098e1d9974b04c50d46197835108c1004ece9801280071c1c00142018402004a089c11300250c06180801288d341cc009410f821e004a007c00f0025017e02f801280ff01fc00944438886004a22fc5450025001e3838006827304e400940c5818a004a147c28f0025088e383822286570cac009445b92ee004a229ceb70025) (q (ReplayFast.packedGroup 6 0xec004800301960022001c1b109520abc35f801b0632000c23983a9221222bc45681ed11fe207475f8a8d19961654036851b0732170436b87a48077002401d81b1036d00ee00d82cd01e1002610380e30d7e1f0402a877503620abc072809d0f9e0e1c16a816b054e04ac01d81cd00121d9c8be4009870e114415780090bee45f2004c387055e421c004816b0ba2436c8be81a7035217bc2f9917922ee19742098dbf2092238c4738179106a23647c880a309c2022412584910dc61a6c2e788f5066100ee02a80e3013a0e1c558812b02d62ab416a87cf01ca16b422881b1055e17443ba95c908de127c086994b1a06058c19f8aeb06ba329c514827f05ea032403c85ef0442021c2398fcf21fa04c43b580590f7200ec6c6984521f5021e00486bf0f82069c7fe84131e7e4e6c47188e706a620d446c83a50146138445786e3010d027607181b10d7e02743ed894524d224d4673409d81ca16b422880e303620abc2e88ce7155a2ac412480eb1a82000415398c926d2228c6c688790dae60e404e988a81d70abc7ba88ad075206a40d383a5125e1afc3718e650c0e133c6c388a90b3d039607181b10d7e015402580d901ca00046738d41085e0482072c0e30d7e0a9c3098ce681b306c415787750f9e0e1c16a816b07ce001c06c812b145245ec237849f05690156072805501d6201c00d82cd036203c640d81ec81d7039400d8055059a201c07583c910360ca2075c01b08060bb40d5919280ab039402a81250036305c07c81b081cb01546738207053a038cae082cb128a49a4b0f81b081c7071c10340558006081c07181b100aa0a7407c82ee80ab174414e816b01c657044a2933503621e4416d80030f9e0a9c20587731c52145402a83e7289d0156ae089511046253447f92cd00062ab415786bf009662d41d2834f06ae0d640728be92f026574d219917082a0152072c7cf07221064357812c81c7000c1f540d9ae26572471b917a818f1da41a786650445030e2d6812b070e1f3c1a28fe503b604da060c4430eb60e2c02540b98fd2081a05bc4db26fd02be08d8123037e1e3c2b598770ab216e41ec83f904cd02b60b880d8815304cc2454047808e410204dc1390f7d01e60cd8f7c80ef1efc1f48f2480df1edc2344065828e5cda011d325040e003c011837b28da3962031c207063d016e35b86a53336282a027c3bb08c21164690831c80570be40fa878d07b214b40d6401f900e007c282802b004e1694c0c87cd009e05ac02d94c52caa0964057851d2c7a078c2f38ebb0ed2137410c8ce7189652740e3405b809e05ac28291d1073a0e7c3c8800d04dd013e0ba801f803e63d400f862f0252141401585a5020e6064d2c851d00021f3405c8c67123e019414f401f8002201c0278505004e007c06382731cb1013e00f85050b4a013c000802701820394306800d0f4209bc3db81e3100e4d740b5805b0286068a02dd4bf1ee1013e027801f02d60d34868404f803e05ac72c804f06be050a027c01f02d639642828807073a609c3c882c8806f05fc741401f803e201c13980010a0a009c015812f00ea03042d2984d00fa183400f8135067655c41289827006e1414128802b003e1694c2697e90c1a3e0cab8819920e2074c04f4037b03205fc078841d0026026c1ee97b1091a56a4321401fafd200042d28505004e00ac0978135309a01d40a8860d018200dcc13801f08ce60fc0af824f033100de03e98191f3600dc23f998b079e47a402581a313a205fc2318e54806f05ac716867d0761008e1d08017af6e3962000c16b0b6e008c0318001006e005ca1b87570e9e06b433284c90b4a111cd2c804f2fd205ec868831732e6384c23683030d760dbccec404f89d613dc25340178b6e008c0318001006e0034a1b87570e9e06b427584f709e21d942d2816b238605a431f844734b21f34027811702c20c4c9928e2d03b2016c24a8305002e0b8a027c4f709e2198c0ff817b03ad00de01184eb09ee093403140238b4a05ac2db91c302d2111c0009a59100e18340f187b71c9a008cab980e31ee1008e7f181f108ba02fa000c807088e16dc24885d102d616940d99a5902ea05ccaf680230c160e747f1853f2396473c8e380011f49008e3c888070b6e05ac31f80af001a09dcb2d401b803607a400180ad0046030c0118037100e02b40f4801b0726013c375806f32025702037cc571cca30d2027c39300061e2c3e5804f177e19dc3818397244a012c2e381fd00de306c60a8c19035603da037cce10dbe0abc3b695c130a25e0c4a8882303da06ac26883ad19a20d3c3b980ea809f0abc001834d04d657243c44023806e201c05681e90036008c027806f0d7e0abc03b8f750dd622b449789e113c630d41d483a50c0e632c37184d3034e361c96140778006306c60a81ab0dc601dc2688f4d177e5e0c02580790449013e01181e9000600dc40380ad0d7e006cae0894d128a23fc934804f0cca06c4bf980a9322e4b9c5df86df0c3502a6ae0894524d25fcc157894d10f24f34001878b09923304c9c85a901521ab40d6877319bd013e00180b703620d34157804f22fe56dcae440b7ab822514934894d11fe4f343b680030d7e02dc33c81b1055e594ca8f98cb0d2a3a8c66840b7800601bc027d5c1129a23fc3b686bf055e3594c658ce10dd6353a011c1e9006e) (ReplayFast.packedGroup 6 0x646c206803f08520e541458126803f49bc3dd801f084e12942ba81eb02b216140b584a6803f012c2c290e70e9226ac1d18a02800f008c025800103c644dc93795e1028a07a43db87bb02e2027c00385c9275202b4212844712c20bec1ed90b31ea60624bbe827b024e15944128e5b201e0d340c1841504560b9c01a8048800f000404f81710046078c89b95e1028a1eb43d09255002e001cab1844f07ca007c4e5401783c605143db87ad0f42054c022808c800f012c72c801704fa22ec42c8006804700040f18069010e114c011848903020db2011c00103c6021c1098323070a10f489b81e90f6e1e84211857502a6027401182812e89021e00083852bc207a42e48087011102763dd800103d20e1421e81e32bc249bc0a28421013a01a409987ad0f423f5c3a9960b0f6a0a1419580890b9102760008133001e09ec1cf875f1741023e3af8348811310f40008069026605143e685a90876248c1b69a9730dd021e21e838500d204ccaf08145042a00fc1e587a100f217249d484250b5210ec707808f037a087a03cc213050a558c78e407780ae0e7202cd5e10aea0edc211810e80af00040f4401181da0042027c0ef009d015626d81330506083c1e64011806605d401980010022078c0da928100fa07a4d19819131be05dc0a78ba105460694a39828707fe478c2718e13110235c2027c001013e000401981e3092e06d43e7812b2b3605dc027815f04ba05cc02a81751f4d01560f28e0f06d20852027c17523c500ce00081e303da00ec019404782661f3c109828510065bec20d403b800207a42e44033835614ec881401f9cb20ddc86840118022000c00081e303d21f3c2e484530462128a00dc6cd2295004600187cf0002078c0f487b712c21724229801102ba29ec9bb976d07dd00462e48001064a0bdc02580c5062a21641be83c51f61001e1928fb080071f3c00081e303d21e843d687b70f7625842e395e124de44dc001814103c607a42e3800300ae1f3c0b1837f0702518434f9107308e2a0429383b9042a31dc01780cd03c2077c6944003a8c2126a000c001036e000c3f480010066006c00386e108fa1994c78933312b623fc97384c910f24f341578cbb069e190c3b9801103721ab40e79241340e012a00dc0030dc2007c000803b2666256c47f92e70992257c41188790ba200cc157801b008e0e1c65d8b1f0752069429e816b000601540d481a70dc211f4115933312b623fc97384150fd20d442e78491009e617a02ac493301e12ea023c003055e1b84023834f1975011e00f80030fd2006c01d816b00661b84000933312b623fc97384c900aa14f42e78491055e11f43328007082a257c41188790ba24c944f78cbb163e0ea411581a9008e0d44027820d30be042c226404f8fd21144690804f301e0cca023d60f02d613242e8877500ee389c023817930be196c37087e92666256c4688451015e013a02ac0030dc24ccc4af8823055e06941d4403380aa000c370801f00764ccc4af8823055e006c3e783a90bde1eec4b0907906ee00ca02ac0030dc2007c01d847d2666256c47f92e7082a257c4118879055e006c3e794d519762c7c1d487ad0bde1e8411581a70352015c9a4884b006601541c38b9680ab0ddc82f95af215d00ce8be9003062a4742010c7733445007e00080030fd2081c003801f006615ac15786e1266611f465d895b12be19941a793cd10f223fc4118b7f25ce0ea43b984c9034a004429e85b9004100ce00187e90036081c01985b90ad60abc370847d197645f4332834f014e572411197130bf900ce00180010fd2081c00f8007055e1b84999847d1976256c332834f279a21e447f822325ce1dcc00880218372132435684de803f15ac15786e10eea11f43398cba800306c400082af00061b843f48aa108fa031c65d40018066124400181b1003e395c15786bf0dc21fa402a820700022a8423e8cbb0e661db411581dd004227744ed8c4d034e06a420a832130bd015600181b1003e006c3f4820701b2012c55080c30ed6036c64d4033800606c415786e10fd200cc550847d19761da4332834f0446173c10381b1055e1afc001803315421ccc01084c903ba069431385950eda1dac00f801b0dc218342b582a707ce30fc05980db0186326a019c16b0035007e72b82af0d7e1b849a1878112b62564550847d197600840ee887911be1cdc3b6822b270e10540d48b1f03864e6c9a48e231d61006e00186e100360d54001801b036e1b846b49332803700cc200840700121b0c157801b0f9a15dc00186e11cae0eac10c8001003e1694208844b08fa32ec3c081110dea133c2698665069e08ac0ee8bbf099a069c9a488fb0b4217bcc6f960f00aa1e44adb8e2901e5015620880030fd20e74235932526a500ce0198815000500ce004801b006600ec2f7801e807702e4001403380061fa41038e570d860abc370821908fa32ec5508665069e08ac39b87330c8600840ee8a21144a336463d8415034e06a4418401b8006006c1538033052e0492019c00300360024370933312b6255c9848033035600ec550820d0e6e160201dc00300360492019c00300121b84a48401b803606c4a2582f280371b8415786c31f760474b958a931b4e0924455892d0066512cb1783a9074a4b9c2558089034e06a441b400983620ba2001c009100e)))) (q (q (ReplayFast.packedGroup 6 0xe3c00f820f06165e2405582c4803f00040f680691e160a141bd401d8002003c3c781ed249e25bc153806900d6020c0c79635010208547cb80e2802b000410b878f0a3a16f40b5924f032e154c0b4816507da0fc40188cb501060c44040801f00fe0312007c01d001e16f4068816b032e04a403b91d0801f000400e807d002a012c007815b029e009c014820f004100a6b408e4b1329009e000836d031a0b12007c001054e007400a804b087a009c029800f022662fc071402780020a9c0f68015009610f40348075028a02cc01384c1007a000409987cf00ae1d02013c01d03da00540258027016601b42a684b701f664c2013c00100d204cc3c781450646084c785956d0966025449c8257038209440e28943018e013200ac001003a1e3c05986c903da01b415380d50fb6005444489450e6e1d1401380e3015a00fc3b9820f03924d843df402782560372012c5292c6a487486090672406103c184401d83da00940258109004a024c00e80b3005a00a4013805b00c5009e00086a5088e1f3403a807b00fa05143ba8367022e026c3ac878d0626077c017802707fa02fc0b684c08053000403e801d088e1f3403a81450d4e0104048812b06ce045c50098df22ea063c0fa802922a1024600e80250096024c01680b3015e1b243ee805b929a21e402480a7014660340564041804a0074016807b269500b600084470f9a01f40a280ff007e085435383cf005206f403d81850256096a012c001003a01d40a2813300d210f401287cd0b52644c150816b012200fc02d4025803a01ec0008069026607b40a2803b05c2084c7858a1d0851007600081ed01660074099880300d2009401682a7007b15fc044402d800204cc2d4817332250096000801d00d204cc01685a9322605fc012402d8002007421e8069026607b406c802d2d0211c401d8cb4805b000403e8215041e4c64131836700810076000807d0166012c04986c901b603fc01f8215041e0f041da977d295a007401682a701b210cc264803d08c900b6000807d042a0f3c016803f01fe01ec00688bb0226404409a99be803b000403d814502b605543a598df0d4e40440ba801c81b7012c0f680eb020e042406d807b02aa05d4186410981660a9c243809881d7012c059800d06ce0a9c24380ea820f000404981ed020e1f343a58325031e367a083c093020e024c02581ed016602640538487296a0a9c4a292690146042406dc16b01b5042609598f101124eac06541078cca1e7c05980a733f6041c05681cf0145041e08b816113ea1d946f841058b7a1f52057c76b0eda02ba081c77b1cb103e635a8255037a0ce417f40f7ac0e2b5a07ac783046d03cec09819c80c7235409d405780ae018a049c057012503c602b83c681d7015c0e8400f80ae003a072c0570405038e02b852e81bb015c32f402580ae009206dc05704d9036602b8f8a81a7015cab940cd80ae1732065c057194d032602b8ab0818f015c1cd40c580ae0e7a061c0570b8902e602b85ca8167015c1f540af80ae31b2056c0571895029e02b8d8c8147015c5c440a180ae350204cc0571ae1019602b8aac80bf015c6c9404980ae2fa201ac001006a0e1c02f40358092015c16980010eea16a430a85cd09ce0f0c1cf80351c5a1d0a024c06500ae172c00081ed01323c2c1478a7b0091026602b8001073e05243c881330eea286a032c0570002172c78e80a12c160d7c3c887750132272c032809a8143582c09981490ef502762c685a90f9a07b40d5837910c2208c0cf819d074e0ea4067809d035e43da04ec11b02ea05ec0bf8c230141023e240818f0bbd021e0d886cb03da0004043804b0b3a51ac4a2894f245e49a4410808f013a499402b97f319ad02763b6809c811f06c4043804b03da1674a35895110462514917894d279a00040a486cb0eda023cbff9317265a06ac6da89470e2e0ea426484d909aa0a8c21480a302d629046a440a393f627f406e81ca811f015c0d88087009607b42ce946b12a2208c4a78821035649849328c9902d65c4ca9e817507c5021e00081b10d961db49258945245e021c047809d9ce65ffc98b8ce104364cb463c408f8362021c925894524d20236bf9808980ae339a043c1b124962514917800103da05ac2218087054e166402b8235194d021e02b81ab265a36d4160404983563a1a022d91b07aa0f5cb409397132900e63e681491792148c1fd87cd01fe17e4353403780ae51840ab403580ae05ac1cf95bc803f060c00bc58523a10056a9892d1289d002eb9b8e58800f1eec000814503c6578493791370046012c003801f002a00d4005925521ce3ec40c181a2801700040f18e5929021eb43d0816d162e50d406282f9002e0ee450d839504a2139c0c1800a802f1ad43e68753309e4c3c1084015803e00040f1926f2bc21eb40a98f5f0072005c00a86a8806b007c011800103c649bcaf0814503d21eb43d087bb006a108c92a991b076a5df40b682df01a6131c1a0808f01e900d600f80230002078c89b81e90f421eec01a816d0096011463b90df1ef2118c01b90d0808b50d4cb980f501a60a4404740358002085400f80070046012c0f1926f2bc205143db87a104a600141be88590d4206247d883250b12060c7028ee4803f1e8400081e3226e008c00381e90b924ea40a2801f03c657843d0842319a6) (q (ReplayFast.packedGroup 6 0x348c194401ba0fa0ef437687df169900460f6835127e1003e00081250016000c007832f03de115c10d83f509720bca007c1ed000a003c0d58104801f000c092800f265a255c923801a801f0004931843906c60b2c10d90950dce0daa005c1ed000636d4001944b0249001600881bf000a012c007800303aa07b2002c011000a049400080030022002c00f821b01ea1fbc4ab9247004d007e0018011097e1fbc4ab9247003e0014010401f801e0a9a008c00f000600740f6400b8002003c00880c3000a04cc00a80c51e3a47f4005815f013e025c04580612316040c80681b5081208a4acd8d51019e05548fb90af20be105c5dd400b800a03140078011018607b400f804d28da002a00fc00f0022001406180c523e207b489b91f70ba607ca008c001001e00540f6806906f600ec7858284800b003c002803b0002011a002c0010266003c00a80c3003e05240198011009e001200fc00f000607b400e81b707be123c133401d9b6a0a9a007c16b0002003c025801d0046007c22085a900b2054c0ae926f0a46128401b83c30189008e066998a803f000422085a9001a1f343a787570a46583c078809b031e5e2497d401d8002003c02585a903da008c03482bd02fe05cc774400f82d6003c00181ed0b3a54c44a2922f1bb254ec66c400f837e05ac000801d0eea0b9c00181ed0f02114400687cd00620c646fc81b70a2a003c23d812501d254ec4ac895712be237c923882300563e64b0f801f05a20b3c21a8431102622440d5891d074e0aac1ad4031800654ec4ab9247024a009e14c93ab036d0076001816b2a76255c9238125003706e4bf981b6801f000410782150a46627cb07400788960ef469182f08007028c00080030132003c05981ed003a012c06b9147129a21e40138049054a091400d8007039202b4a83877506be17c400a8b7e804f00040f680b3003a035c8a38945000602640078027015a17c4ca580dc804f00040f680b3003a035c8a38945266a009c044816b093a0a9a013c1010165007600080b30d96000c04c800f003a01242218089004e04040564027801e02cc0f685f1054e01b452e401d816607b41528245000e02b42f8806d3475001e00080b30eda09840e481cf007e029a001c0010a520324032800f0f220c6405981ed0356007405681b10d96000c3e6816b1792022428a85231eea22b446e934f074e0ea40138049044e052410d803907f6017c05382a10f0a1dac06b8f992976251c258835a8007003c05981ed002a0a9cc78857f000e000c044401d800214a405981ed003a0a9c0368109007615fca71804b011225140239335276e028200ec0b30362492c4a2926902d60232007c1ed001e026406580b3003a0a9c18388612a5500760f6800f0132032c09181ab016605ac04482cd03620924079400f806202cc0f6801d00da0a9c00a857f060e04fc41189032846157c00780b303da032c044823527e202b41a78d7e806302cc0f6801d00da0a9c01881b11256251499a80a1086e032c1988235015900c605981ed003a0a9c1839373019602249d580a2803b05ac00081ed035600a400e87730a3a003403b803102ea00f42d4818d009601141009266807b000428e80b303da473c06b81af331500c60f681ab005200743ba834d01c900a6cc6819702d6039200ec00103da06ac00680b3003a688c5bf855f0ade00a40b5807701ca473c53d899d1b060f3406b402983da06ac05985a904f2012a00ec0010f9a1edc10780291452053c00e85a900610076000818f03da3ba4018817f003900a600080df03ea083c3db818f0a3a26540149431006216a40874031816607b40258f4d014100be12183be804f06a415683a8804b10dc2874021824a63240db401d800202a4241843f2f11005600087b9003a0054059866503c607b41538599004267ec0e49a17128a2abc05981ed054e166406e40218002005410780a6803b000400a82a7041e038a00ac2a70002083c0109a75003a078c0f68db5002a1ee4012802705a606dc092802d9a460a62013c001140209941c44021800200740f181ed1b6a00543dc82d70042280413283890049008600081bd002a0b5c017801d03c607b46da87b901be03f4107818f02ce008463386b307a600942449a5f090a064c186402583da012c0db825f02490086000801d03ea083c3ae8139085a007e09281fb036e0ecc14a401d800200540f181ed0f3e1ee406f8191031e389c41e851502fa05e402a8e24802b00040f181ed0f3e1ee43d581f5041e199400a8db5003a1dfc98b895b12ae25749e689172612217c4a481b9003e0084012931712b64f34a8f82c303560872010cdb50002008417e802581820ae40e5402183ce09ac1f082db0692046c0d581a104e2077200fd31712b64f343bf86e7003e0aec25c8b80803f547c72e82e8803b36d4193801d1b6a000417282b127c2243ca8f845508ea242499a80c0803b36d467082e5120e0ac200ac01d002a0fd200ec375003a316c6e09403172100763bf86e72cb22144ab2401585ba590c484400f83da003c00a80b300da1e3c00f801d004206d4000855507da03bc07080ed04265f340124021800200740f6800f002a007c3c7908904260c040259635004203bc0738fb08043007400781b4803b07b40078015003e007200ad98d0029007e000800f064a) (ReplayFast.packedGroup 4 0x543218b7f254e0c3c511801380360064000856d0ade1e3c15b80f90026233c04180bb003e01ba009c0010ade15b415b845b03ae08b4c8d80bd0025007e000808301a6117a00dc0010eea0d7c321856d0ade2dfc10b837b056e00660628e46802300040028009000e004400c856f345a00541bd856d00e204cc0a287750f1e006c086875f1435006e0008069087a0514798808500f100660008005345a00541bd80690eea07b4d1180532aee013400c8240802300040028009000e003c0258217000606dc0088433024a48e40fd401187ee1184a0a83f4801f1dd43c78ad70b7a0b5c25083f108ed001e0008005001e1474004878f0eea2b5c16b801109420ebc2d4965f035e17fc09999a905b205a404781ed000617c403b800d0356001c7e890eb014a4cb402180b1016a255c4ae924710be067408d813d0036100423582e9057601441a9811f255220648b782048037000456b82c701ee00bc1444011800207b40018005001e00242f880110a3600b420240118096000c002800f001217c40f69553000d003e13380030dda000c15387f112ae491c0104009801e002c0088c170eda00140f681ab020a021c5df82750011002e00582a68023003c44f8002801f003c0018125001637644558011003e07b40018005035600a400d401f866a))) (q (q (ReplayFast.packedGroup 3 0x17fc04d8243002e1fcc02e830c802f00143c780090eea2b5c1638003000e3384d2e8378801b004403b8009000a1e3c3dd800d06ca02e478e80730aae148400c4013802201dc0048775000a1e3c3df8a2325aa004c3b280190bfe474400b800103da000c0088077000e0024002878f239e035c09999a9013900660f6801100ee001c05c806d23f268740bb8e58802707b40088077000e00243ba8005105a4a9c05c806d02fa47e2008c00700121dd400281ed0be20d7c00a8b7f00da004401a83250172478a008c00106be1dd45bf8a2305a60c3c9538643042e004a003c00100121dd40028007042e00442f8835f05a6) (ReplayFast.packedGroup 2 0xc0f68ec7004a012c1468266801305ac003c00500120044003800f0015001e000800700121dd4002878f000600340098b7f06f2059c0a58015041e07d49b987cd0a3a2b5c2ff83750d4e0b1c121801706e61dfc373910c8027000400680090eea00143c780030026199400a87b7041e03f40fa87cd0a3a)) (q (ReplayFast.packedGroup 1 0x6ac0db821d0005001e000800700125c4c1c88443016d001600281ed0356000c44b8298800b06e400482a70002001c002878f107a14543e780670702) (ReplayFast.packedGroup 0 0x40f181ed0006002400e81ed000a06ac00383df03da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39975 : (runProg 6 (evenMask 217) (s39975,get4 s39975 0) p39975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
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
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h47 h64 h77 h78 h86 h96 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39975 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u124 Z3291 124) 128),(R Z6997 u30 30),(R u1 Z4 1)⟩,⟨Z948,(R (R Z4329 u42 42) u106 106),(R Z7805 u47 47),Z948⟩,⟨Z1817,Z5303,Z1817,Z1817⟩,⟨Z2495,Z6006,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z174 68),Z3540,(R Z7217 u30 30),(R u68 Z174 68)⟩,⟨Z1161,(R (R Z4554 u42 42) u106 106),Z1161,Z1161⟩,⟨Z1969,Z5429,Z1969,Z1969⟩,⟨(R u124 Z2703 124),Z6334,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3758,(R Z7449 u30 30),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1325,Z4690,Z1325,Z1325⟩,⟨Z2071,Z5576,Z2071,Z2071⟩,⟨(R u117 Z2846 117),(R Z6550 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R Z4162 u86 86),(R Z7652 u31 31),(R u78 (R u77 Z687 77) 78)⟩,⟨(R u77 Z1487 77),(R (R (R Z5151 u42 42) u86 86) u106 106),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2321 u13 13) u47 47),(R (R Z5769 u42 42) u106 106),(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨(R u57 Z3011 57),Z6785,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,(R Z7024 u47 47),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R Z4381 u42 42) u106 106),(R Z7849 u47 47),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z5339,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2575,Z6077,Z2575,Z2575⟩⟩,⟨⟨(R Z249 u14 14),Z3593,(R Z7252 u30 30),(R Z249 u14 14)⟩,⟨Z1181,(R (R Z4574 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2005,(R (R Z5467 u42 42) u106 106),Z2005,Z2005⟩,⟨(R u117 Z2739 117),Z6394,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3800,Z7470,(R u15 Z506 15)⟩,⟨(R Z1364 u31 31),Z4730,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u121 Z2125 121),Z5680,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z6602,Z2898,Z2898⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4194,(R Z7675 u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5178 u86 86),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2372 u14 14),Z5798,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6833,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3384,Z7077,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,Z4418,Z1018,Z1018⟩,⟨(R u117 Z1905 117),(R (R Z5374 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2610,Z6146,Z2610,Z2610⟩⟩,⟨⟨(R Z329 u79 79),Z3641,(R Z7287 u47 47),(R Z329 u79 79)⟩,⟨(R (R Z1232 u86 86) u96 96),Z4615,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2026,Z5521,Z2026,Z2026⟩,⟨(R u53 Z2756 53),(R Z6456 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3866,Z7510,(R u4 Z557 4)⟩,⟨Z1387,(R Z5079 u86 86),Z1387,Z1387⟩,⟨Z2224,(R (R Z5716 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u57 Z2926 57),Z6674,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4234,Z7708,(R u65 Z849 65)⟩,⟨Z1712,Z5231,Z1712,Z1712⟩,⟨Z2441,Z5823,Z2441,Z2441⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6898 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3467,(R Z7143 u31 31),(R u4 Z158 4)⟩,⟨(R Z1098 u30 30),Z4508,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1941,Z5398,Z1941,Z1941⟩,⟨Z2663,Z6218,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z365 68),Z3725,Z7428,(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z4660,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,(R (R Z5546 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u53 Z2808 53),Z6509,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z595,Z3930,(R Z7595 u30 30),Z595⟩,⟨(R u124 Z1429 124),(R Z5113 u86 86),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2264 u42 42),Z5746,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2942 121),Z6734,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z914,Z4285,(R (R Z7760 u30 30) u47 47),Z914⟩,⟨Z1787,(R (R Z5270 u42 42) u106 106),Z1787,Z1787⟩,⟨(R (R Z2479 u47 47) u64 64),Z5864,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u128 Z3196 128),Z6955,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3298 128),(R Z7004 u31 31),(R u1 Z12 1)⟩,⟨Z958,Z4344,Z7821,Z958⟩,⟨(R u4 Z1827 4),Z5312,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2499 128),Z6022,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u1 Z182 1),Z3566,(R Z7229 u31 31),(R u1 Z182 1)⟩,⟨Z1165,(R (R Z4560 u42 42) u106 106),Z1165,Z1165⟩,⟨Z1973,Z5447,Z1973,Z1973⟩,⟨(R u124 Z2710 124),Z6342,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3775,(R Z7454 u31 31),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1330,Z4701,Z1330,Z1330⟩,⟨Z2077,Z5656,Z2077,Z2077⟩,⟨Z2878,(R (R Z6558 u30 30) u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z691 78),(R Z4172 u86 86),(R Z7656 u31 31),(R u78 Z691 78)⟩,⟨Z1533,(R (R (R Z5156 u42 42) u86 86) u106 106),Z1533,Z1533⟩,⟨(R u77 Z2328 77),(R (R Z5775 u42 42) u106 106),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u57 Z3015 57),(R Z6790 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R Z7034 u47 47),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z4394,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z5356,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2582,Z6094,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z263 78),Z3613,(R Z7259 u31 31),(R u78 Z263 78)⟩,⟨(R u32 Z1191 32),(R (R Z4583 u42 42) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,Z5476,Z2010,Z2010⟩,⟨(R u117 Z2743 117),(R Z6410 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z529,Z3808,(R Z7476 u47 47),Z529⟩,⟨Z1370,(R Z5061 u86 86),Z1370,Z1370⟩,⟨Z2189,Z5689,Z2189,Z2189⟩,⟨(R u128 Z2902 128),(R Z6618 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4206,(R Z7691 u30 30),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5188 u86 86),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u78 Z2383 78),Z5803,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3088 124),(R Z6848 u31 31),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3415,(R Z7108 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4474 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R (R Z5380 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2634,Z6174,Z2634,Z2634⟩⟩,⟨⟨Z334,Z3651,(R Z7402 u31 31),Z334⟩,⟨(R u57 Z1239 57),Z4624,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z5531,Z2030,Z2030⟩,⟨(R u53 Z2761 53),Z6469,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3875,(R (R Z7522 u30 30) u31 31),(R u4 Z564 4)⟩,⟨Z1391,(R Z5087 u86 86),Z1391,Z1391⟩,⟨Z2230,Z5727,Z2230,Z2230⟩,⟨(R u121 Z2930 121),Z6682,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z864,Z4248,(R (R Z7734 u30 30) u31 31),Z864⟩,⟨(R Z1738 u42 42),Z5250,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2450 u79 79),Z5833,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6910,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3495,Z7190,(R u68 Z162 68)⟩,⟨(R Z1102 u30 30),Z4520,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1951,Z5403,Z1951,Z1951⟩,⟨Z2672,Z6294,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z372 68),Z3730,(R Z7434 u30 30),(R u68 Z372 68)⟩,⟨Z1302,Z4670,Z1302,Z1302⟩,⟨Z2057,Z5552,Z2057,Z2057⟩,⟨(R u53 Z2818 53),(R Z6522 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R Z4124 u86 86),(R Z7620 u47 47),(R u78 (R u77 Z634 77) 78)⟩,⟨(R Z1441 u96 96),(R Z5131 u86 86),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z5754 u42 42) u106 106),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z2946,(R Z6754 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z922,Z4292,(R (R Z7773 u31 31) u47 47),Z922⟩,⟨Z1791,(R (R Z5276 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u128 Z2483 128),Z5958,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3211,(R Z6968 u47 47),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R Z3314 u96 96) 128),Z7010,(R u1 Z16 1)⟩,⟨Z967,Z4356,(R Z7830 u47 47),Z967⟩,⟨(R u4 Z1834 4),Z5320,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6046,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3581,(R Z7235 u47 47),(R u65 Z208 65)⟩,⟨Z1172,(R (R Z4564 u42 42) u106 106),Z1172,Z1172⟩,⟨Z1977,Z5456,Z1977,Z1977⟩,⟨(R u53 Z2725 53),(R Z6361 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3784,(R (R Z7458 u31 31) u47 47),(R Z464 u42 42)⟩,⟨Z1337,Z4706,Z1337,Z1337⟩,⟨Z2081,(R (R Z5664 u42 42) u106 106),Z2081,Z2081⟩,⟨(R Z2884 u64 64),(R Z6570 u31 31),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4176 u86 86),Z7661,(R u78 Z695 78)⟩,⟨Z1590,(R Z5167 u86 86),Z1590,Z1590⟩,⟨(R u77 Z2339 77),(R (R Z5781 u42 42) u106 106),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6819 u30 30),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7047,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4405,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1877 53),Z5361,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2599,Z6122,Z2599,Z2599⟩⟩,⟨⟨(R u15 Z290 15),Z3618,(R Z7263 u31 31),(R u15 Z290 15)⟩,⟨(R u32 Z1200 32),(R (R Z4587 u42 42) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2014,Z5488,Z2014,Z2014⟩,⟨(R u117 Z2748 117),Z6425,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z543,Z3828,(R Z7483 u47 47),Z543⟩,⟨Z1375,(R Z5065 u86 86),Z1375,Z1375⟩,⟨(R Z2215 u47 47),Z5696,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2908,(R Z6642 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4214 u42 42) u106 106),(R Z7695 u30 30),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),(R (R Z5198 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2394 78),Z5809,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u124 Z3092 124),(R Z6860 u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3422,Z7123,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4486,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z5384,Z1924,Z1924⟩,⟨Z2647,Z6190,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z341 4),Z3684,Z7409,(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),Z4644,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2038,Z5536,Z2038,Z2038⟩,⟨(R u117 Z2781 117),Z6478,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3879,(R Z7535 u31 31),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),(R Z5100 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2235,Z5734,Z2235,Z2235⟩,⟨(R u121 Z2934 121),(R Z6702 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z885,Z4258,(R (R (R Z7738 u30 30) u31 31) u47 47),Z885⟩,⟨Z1761,(R (R Z5258 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2454,Z5849,Z2454,Z2454⟩,⟨Z3158,(R Z6937 u31 31),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3506,Z7196,(R u68 Z166 68)⟩,⟨Z1135,Z4536,Z1135,Z1135⟩,⟨Z1961,Z5411,Z1961,Z1961⟩,⟨(R Z2690 u60 60),(R Z6309 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z379 68),Z3737,Z7440,(R u68 Z379 68)⟩,⟨(R Z1313 u30 30),Z4676,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2061,Z5560,Z2061,Z2061⟩,⟨(R u53 Z2822 53),(R (R Z6536 u30 30) u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R Z4134 u86 86),(R (R Z7643 u30 30) u31 31),(R u78 (R u77 Z679 77) 78)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),(R Z5139 u86 86),(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨(R u124 Z2285 124),(R (R Z5760 u42 42) u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6760,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z935,Z4307,(R (R Z7784 u31 31) u47 47),Z935⟩,⟨Z1802,Z5288,Z1802,Z1802⟩,⟨Z2487,Z5978,Z2487,Z2487⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z6979 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,Z7018,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z4366,Z7838,(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5332,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6061 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3586,(R Z7245 u47 47),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1177,(R (R Z4569 u42 42) u106 106),Z1177,Z1177⟩,⟨Z2000,Z5463,Z2000,Z2000⟩,⟨(R u53 Z2735 53),Z6374,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3793,Z7464,(R Z490 u106 106)⟩,⟨Z1341,Z4714,Z1341,Z1341⟩,⟨(R u57 Z2100 57),(R (R Z5668 u42 42) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2893 128),(R Z6586 u31 31),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4184 u86 86),Z7669,(R u78 Z704 78)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5173 u86 86),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2351,(R (R Z5788 u42 42) u106 106),Z2351,Z2351⟩,⟨(R u121 Z3039 121),Z6825,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3376,Z7071,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z4413,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z5369,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2605,(R Z6134 u31 31),Z2605,Z2605⟩⟩,⟨⟨Z304,Z3633,(R Z7275 u47 47),Z304⟩,⟨Z1218,Z4597,Z1218,Z1218⟩,⟨Z2022,Z5493,Z2022,Z2022⟩,⟨(R u117 Z2752 117),Z6442,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3835,(R Z7502 u30 30),(R u4 Z548 4)⟩,⟨Z1381,(R Z5072 u86 86),Z1381,Z1381⟩,⟨Z2220,(R (R Z5710 u42 42) u106 106),Z2220,Z2220⟩,⟨(R u57 Z2918 57),Z6660,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4228,(R Z7701 u31 31),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5206,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,Z5818,Z2432,Z2432⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6874,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3428,(R (R Z7134 u30 30) u47 47),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z4496,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1933,Z5391,Z1933,Z1933⟩,⟨Z2659,Z6202,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z351 4),Z3692,Z7423,(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z4655,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2045,(R (R Z5542 u42 42) u106 106),Z2045,Z2045⟩,⟨(R u117 Z2787 117),(R Z6494 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3883,(R Z7568 u30 30),(R u68 Z587 68)⟩,⟨(R u32 Z1406 32),(R (R (R Z5105 u42 42) u86 86) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2239,Z5739,Z2239,Z2239⟩,⟨(R u121 Z2938 121),(R Z6722 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z899,(R (R Z4274 u42 42) u106 106),(R Z7754 u30 30),Z899⟩,⟨Z1765,Z5264,Z1765,Z1765⟩,⟨Z2472,Z5856,Z2472,Z2472⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6943 u47 47),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3531,Z7200,(R u68 Z170 68)⟩,⟨(R Z1154 u31 31),Z4548,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1965,Z5420,Z1965,Z1965⟩,⟨(R u124 Z2694 124),Z6318,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3745,(R Z7445 u30 30),(R u65 Z415 65)⟩,⟨Z1317,Z4685,Z1317,Z1317⟩,⟨Z2066,Z5570,Z2066,Z2066⟩,⟨(R u117 Z2836 117),(R Z6542 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R (R (R Z4149 u42 42) u86 86) u106 106),(R Z7647 u30 30),(R u78 (R u77 Z683 77) 78)⟩,⟨Z1478,(R Z5147 u86 86),Z1478,Z1478⟩,⟨(R Z2316 u47 47),(R (R Z5764 u42 42) u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 Z2979 121),Z6781,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z942,Z4316,(R (R Z7791 u31 31) u47 47),Z942⟩,⟨Z1813,Z5297,Z1813,Z1813⟩,⟨Z2491,(R Z5990 u30 30),Z2491,Z2491⟩,⟨(R u128 Z3245 128),Z6990,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3292 128),(R (R Z6998 u30 30) u47 47),(R u1 Z8 1)⟩,⟨Z950,(R (R Z4330 u42 42) u106 106),(R Z7812 u47 47),Z950⟩,⟨Z1818,Z5305,Z1818,Z1818⟩,⟨(R u128 Z2496 128),Z6010,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨Z175,Z3542,Z7220,Z175⟩,⟨Z1162,(R (R Z4556 u42 42) u106 106),Z1162,Z1162⟩,⟨Z1970,Z5430,Z1970,Z1970⟩,⟨(R u124 Z2706 124),Z6336,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3759,(R (R Z7450 u30 30) u47 47),(R u65 Z427 65)⟩,⟨Z1326,Z4692,Z1326,Z1326⟩,⟨Z2072,Z5577,Z2072,Z2072⟩,⟨(R u117 Z2847 117),(R Z6553 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R Z4164 u86 86),(R Z7653 u31 31),(R u78 (R u77 Z688 77) 78)⟩,⟨(R u77 Z1490 77),(R (R (R Z5152 u42 42) u86 86) u106 106),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2322,(R (R Z5770 u42 42) u106 106),Z2322,Z2322⟩,⟨(R u57 Z3012 57),Z6787,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,Z7027,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R (R Z4382 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5352,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,Z6078,Z2576,Z2576⟩⟩,⟨⟨(R Z250 u14 14),Z3594,(R Z7253 u30 30),(R Z250 u14 14)⟩,⟨Z1182,(R (R Z4576 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2007,(R (R Z5469 u42 42) u106 106),Z2007,Z2007⟩,⟨(R u117 Z2740 117),Z6402,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3801,(R Z7471 u47 47),(R u15 Z512 15)⟩,⟨(R Z1367 u31 31),Z4731,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u121 Z2126 121),Z5686,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2899 128),Z6606,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),Z4196,(R Z7679 u47 47),(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47)⟩,⟨(R u32 Z1623 32),(R Z5181 u86 86),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2376,Z5800,Z2376,Z2376⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6835,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3385,Z7078,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4420,Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R (R Z5375 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2611,Z6150,Z2611,Z2611⟩⟩,⟨⟨Z330,Z3642,(R Z7290 u47 47),Z330⟩,⟨(R Z1233 u96 96),Z4616,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2027,(R (R Z5522 u42 42) u106 106),Z2027,Z2027⟩,⟨(R u53 Z2757 53),(R Z6458 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3868,(R Z7512 u30 30),(R u4 Z560 4)⟩,⟨Z1388,(R Z5081 u86 86),Z1388,Z1388⟩,⟨Z2225,Z5721,Z2225,Z2225⟩,⟨(R u57 Z2927 57),Z6676,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4238,Z7719,(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z5234,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2444,Z5824,Z2444,Z2444⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6902,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3488,(R Z7155 u47 47),(R u68 Z159 68)⟩,⟨Z1099,Z4510,Z1099,Z1099⟩,⟨Z1942,Z5399,Z1942,Z1942⟩,⟨Z2665,(R Z6222 u47 47),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z366 68),Z3726,Z7430,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z4666,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,(R (R Z5547 u42 42) u106 106),Z2053,Z2053⟩,⟨(R u53 Z2809 53),Z6510,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z3934 u42 42) u106 106),(R Z7599 u31 31),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u124 Z1430 124),(R Z5114 u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2265 u42 42) u60 60),Z5749,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u121 Z2943 121),Z6740,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z915 u86 86),Z4287,(R (R Z7763 u30 30) u47 47),(R Z915 u86 86)⟩,⟨Z1788,(R (R Z5271 u42 42) u106 106),Z1788,Z1788⟩,⟨(R Z2480 u64 64),Z5868,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u128 Z3199 128),(R Z6956 u47 47),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 (R u124 Z3301 124) 128),(R Z7005 u31 31),(R u1 Z13 1)⟩,⟨Z961,Z4346,(R Z7824 u47 47),Z961⟩,⟨(R u4 Z1828 4),Z5313,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u128 Z2500 128),Z6030,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3568,Z7231,(R u65 Z202 65)⟩,⟨Z1166,(R (R Z4561 u42 42) u106 106),Z1166,Z1166⟩,⟨Z1974,Z5448,Z1974,Z1974⟩,⟨Z2715,Z6350,Z2715,Z2715⟩⟩,⟨⟨Z440,Z3776,(R Z7455 u31 31),Z440⟩,⟨Z1334,Z4702,Z1334,Z1334⟩,⟨Z2078,Z5657,Z2078,Z2078⟩,⟨(R Z2880 u64 64),(R (R Z6560 u30 30) u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4173 u86 86),(R (R Z7657 u31 31) u47 47),(R u78 Z692 78)⟩,⟨(R u78 Z1536 78),(R Z5158 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u77 Z2330 77),(R (R Z5777 u42 42) u106 106),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6794,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z7038,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4396,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5357,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2583,Z6110,Z2583,Z2583⟩⟩,⟨⟨(R u78 Z269 78),Z3614,(R Z7260 u31 31),(R u78 Z269 78)⟩,⟨(R u32 Z1193 32),(R (R Z4584 u42 42) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2011,Z5479,Z2011,Z2011⟩,⟨(R u117 Z2744 117),(R Z6414 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z535,Z3823,Z7477,Z535⟩,⟨Z1372,(R Z5062 u86 86),Z1372,Z1372⟩,⟨Z2198,Z5691,Z2198,Z2198⟩,⟨(R u128 Z2903 128),Z6622,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4210,(R Z7692 u30 30),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5189 u86 86),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u78 Z2384 78),Z5805,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6850 u31 31),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3417,(R Z7109 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z4475 u42 42) u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1914 117),(R (R Z5381 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z6178,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z335 4),Z3675,Z7405,(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z4632,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,(R (R Z5532 u42 42) u106 106),Z2032,Z2032⟩,⟨(R u53 Z2762 53),Z6470,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3876,(R Z7525 u30 30),(R u4 Z566 4)⟩,⟨Z1392,(R Z5088 u86 86),Z1392,Z1392⟩,⟨Z2232,Z5731,Z2232,Z2232⟩,⟨(R u121 Z2931 121),(R Z6690 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z871,Z4250,(R (R Z7735 u30 30) u31 31),Z871⟩,⟨Z1744,Z5251,Z1744,Z1744⟩,⟨(R Z2451 u79 79),Z5841,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6914 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3498,Z7191,(R u68 Z163 68)⟩,⟨Z1129,Z4524,Z1129,Z1129⟩,⟨Z1954,Z5406,Z1954,Z1954⟩,⟨Z2673,Z6298,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z373 68),Z3732,(R Z7435 u31 31),(R u68 Z373 68)⟩,⟨Z1308,Z4673,Z1308,Z1308⟩,⟨Z2058,Z5555,Z2058,Z2058⟩,⟨(R u53 Z2819 53),Z6526,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4126 u86 86),(R Z7633 u30 30),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1447,(R Z5133 u86 86),Z1447,Z1447⟩,⟨(R u124 Z2274 124),(R (R Z5755 u42 42) u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z2951 57),(R Z6755 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z924,Z4298,(R (R Z7779 u31 31) u47 47),Z924⟩,⟨Z1793,Z5281,Z1793,Z1793⟩,⟨Z2484,Z5962,Z2484,Z2484⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6972 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7012,(R u1 Z18 1)⟩,⟨Z968,Z4362,(R Z7834 u47 47),Z968⟩,⟨(R u4 Z1836 4),Z5325,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6050,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3582,(R Z7239 u31 31),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1174,(R (R Z4565 u42 42) u106 106),Z1174,Z1174⟩,⟨Z1981,Z5457,Z1981,Z1981⟩,⟨(R u53 Z2728 53),(R Z6362 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3786,(R Z7459 u31 31),(R (R Z466 u14 14) u42 42)⟩,⟨Z1338,Z4707,Z1338,Z1338⟩,⟨Z2082,(R (R Z5665 u42 42) u106 106),Z2082,Z2082⟩,⟨(R Z2885 u64 64),(R Z6577 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4181 u86 86),Z7663,(R u78 Z696 78)⟩,⟨Z1592,(R Z5168 u86 86),Z1592,Z1592⟩,⟨Z2342,(R (R Z5782 u42 42) u106 106),Z2342,Z2342⟩,⟨(R u121 Z3036 121),(R Z6820 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3372,Z7048,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z4406,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z5365,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2600,Z6126,Z2600,Z2600⟩⟩,⟨⟨(R u15 Z295 15),Z3619,Z7266,(R u15 Z295 15)⟩,⟨(R u32 Z1202 32),(R (R Z4588 u42 42) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2016,Z5489,Z2016,Z2016⟩,⟨(R u117 Z2749 117),Z6426,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3829,Z7484,(R Z544 u79 79)⟩,⟨Z1377,(R Z5066 u86 86),Z1377,Z1377⟩,⟨Z2216,Z5700,Z2216,Z2216⟩,⟨(R u57 Z2914 57),Z6646,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4216 u42 42) u106 106),(R Z7697 u31 31),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),Z5200,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2395 u106 106),Z5813,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u124 Z3093 124),Z6864,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3424,Z7124,(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),Z4488,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1926,Z5385,Z1926,Z1926⟩,⟨Z2648,(R Z6193 u30 30),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z345 4),Z3686,(R Z7413 u30 30),(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),Z4646,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2040,Z5538,Z2040,Z2040⟩,⟨(R u117 Z2782 117),(R Z6482 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3880,(R Z7537 u31 31),(R u68 Z581 68)⟩,⟨(R u32 Z1399 32),(R Z5101 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2236,Z5736,Z2236,Z2236⟩,⟨(R u121 Z2935 121),Z6716,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z887,Z4266,(R (R Z7739 u30 30) u31 31),Z887⟩,⟨(R Z1762 u106 106),Z5260,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2465,Z5852,Z2465,Z2465⟩,⟨Z3175,Z6940,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3527,Z7197,(R u68 Z167 68)⟩,⟨(R Z1150 u31 31),Z4538,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1962,Z5413,Z1962,Z1962⟩,⟨(R Z2691 u60 60),(R Z6310 u30 30),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z384,Z3738,(R Z7441 u47 47),Z384⟩,⟨(R Z1314 u30 30),Z4678,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2062,Z5564,Z2062,Z2062⟩,⟨(R u117 Z2833 117),(R Z6537 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z4143 u86 86),(R Z7644 u30 30),(R u78 (R u77 Z680 77) 78)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z5141 u86 86),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u124 Z2287 124),(R (R Z5761 u42 42) u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6761 u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z938,Z4308,(R Z7785 u31 31),Z938⟩,⟨Z1803,Z5290,Z1803,Z1803⟩,⟨(R u128 Z2488 128),Z5982,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z6983 u31 31),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R Z7019 u47 47),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z4368,(R Z7840 u47 47),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5333,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6062 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3587,Z7246,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1178,(R (R Z4570 u42 42) u106 106),Z1178,Z1178⟩,⟨(R Z2001 u47 47),(R (R Z5464 u42 42) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2736 53),Z6377,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z3794,(R Z7465 u47 47),Z493⟩,⟨Z1343,Z4716,Z1343,Z1343⟩,⟨(R u57 Z2102 57),(R (R Z5670 u42 42) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2894 128),(R (R Z6590 u31 31) u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4186 u86 86),(R Z7670 u47 47),(R u15 Z710 15)⟩,⟨(R Z1601 u96 96),(R Z5174 u86 86),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2356,Z5789,Z2356,Z2356⟩,⟨(R u121 Z3040 121),(R Z6829 u30 30),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3378,(R Z7072 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z4414,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),Z5371,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2607,Z6138,Z2607,Z2607⟩⟩,⟨⟨Z317,Z3635,Z7279,Z317⟩,⟨(R (R Z1229 u86 86) u96 96),Z4599,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2023,Z5494,Z2023,Z2023⟩,⟨Z2753,Z6450,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z551 4),Z3837,(R Z7503 u31 31),(R u4 Z551 4)⟩,⟨Z1384,(R Z5074 u86 86),Z1384,Z1384⟩,⟨Z2221,(R (R Z5712 u42 42) u106 106),Z2221,Z2221⟩,⟨(R u57 Z2920 57),(R Z6662 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4229,(R (R Z7702 u31 31) u47 47),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5207,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2435,Z5819,Z2435,Z2435⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z6878 u47 47),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3430,(R Z7137 u31 31),(R u4 Z155 4)⟩,⟨(R Z1070 u86 86),Z4498,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1935,Z5392,Z1935,Z1935⟩,⟨Z2660,Z6206,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z352 4),Z3696,(R Z7424 u30 30),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),Z4656,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2046,(R (R Z5543 u42 42) u106 106),Z2046,Z2046⟩,⟨(R Z2805 u86 86),(R Z6498 u31 31),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z589 68),Z3884,Z7576,(R u68 Z589 68)⟩,⟨(R Z1418 u60 60),(R Z5106 u86 86),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2240,Z5741,Z2240,Z2240⟩,⟨(R u121 Z2939 121),Z6725,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z905,Z4277,(R Z7755 u30 30),Z905⟩,⟨Z1773,Z5266,Z1773,Z1773⟩,⟨(R (R Z2475 u47 47) u64 64),Z5858,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6947,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3534,(R Z7206 u31 31),(R u68 Z171 68)⟩,⟨Z1157,Z4550,Z1157,Z1157⟩,⟨Z1966,(R (R Z5421 u42 42) u106 106),Z1966,Z1966⟩,⟨(R u124 Z2697 124),Z6322,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3746,(R Z7446 u30 30),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1319,Z4686,Z1319,Z1319⟩,⟨Z2067,Z5571,Z2067,Z2067⟩,⟨(R u117 Z2843 117),(R Z6545 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),(R (R (R Z4150 u42 42) u86 86) u106 106),(R Z7648 u30 30),(R u78 (R u77 Z684 77) 78)⟩,⟨(R u77 Z1479 77),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R (R Z2318 u13 13) u47 47),(R (R Z5766 u42 42) u106 106),(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨(R u121 Z2981 121),Z6782,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z943,Z4325,(R Z7792 u31 31),Z943⟩,⟨Z1814,Z5298,Z1814,Z1814⟩,⟨(R u128 Z2492 128),(R Z5994 u31 31),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R u128 Z3246 128),(R (R Z6992 u30 30) u31 31),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u124 Z3295 124) 128),(R Z7002 u31 31),(R u1 Z9 1)⟩,⟨Z954,(R (R Z4332 u42 42) u106 106),Z7818,Z954⟩,⟨(R u4 Z1822 4),Z5308,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2497 128),Z6014,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3550,(R Z7224 u47 47),(R u1 Z176 1)⟩,⟨Z1163,(R (R Z4557 u42 42) u106 106),Z1163,Z1163⟩,⟨Z1971,Z5443,Z1971,Z1971⟩,⟨(R u124 Z2707 124),(R Z6338 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3762,(R Z7451 u30 30),(R u65 Z428 65)⟩,⟨Z1328,Z4694,Z1328,Z1328⟩,⟨Z2073,Z5583,Z2073,Z2073⟩,⟨(R u117 Z2848 117),(R Z6554 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4166 u86 86),(R Z7654 u31 31),(R u78 Z689 78)⟩,⟨Z1495,(R (R (R Z5153 u42 42) u86 86) u106 106),Z1495,Z1495⟩,⟨(R u77 Z2325 77),(R (R Z5772 u42 42) u106 106),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u57 Z3013 57),Z6788,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,(R Z7028 u47 47),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R Z4383 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R (R Z5353 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2580,Z6082,Z2580,Z2580⟩⟩,⟨⟨Z251,Z3595,(R (R Z7254 u30 30) u47 47),Z251⟩,⟨(R u32 Z1184 32),(R (R Z4581 u42 42) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2008,(R (R Z5471 u42 42) u106 106),Z2008,Z2008⟩,⟨(R u117 Z2741 117),Z6406,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z517,Z3803,Z7472,Z517⟩,⟨Z1368,Z4732,Z1368,Z1368⟩,⟨(R u121 Z2128 121),Z5687,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2900 128),Z6610,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z758,Z4198,(R Z7682 u47 47),Z758⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5182 u86 86),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u78 Z2378 78),Z5801,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3086 124),(R (R Z6839 u30 30) u31 31),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3412,(R Z7079 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4470,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R (R Z5376 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2613,Z6154,Z2613,Z2613⟩⟩,⟨⟨(R Z332 u79 79),Z3644,Z7399,(R Z332 u79 79)⟩,⟨(R (R Z1234 u86 86) u96 96),Z4621,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2028,Z5525,Z2028,Z2028⟩,⟨(R u53 Z2758 53),Z6462,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3873,Z7518,(R u4 Z561 4)⟩,⟨Z1389,(R Z5084 u86 86),Z1389,Z1389⟩,⟨Z2226,Z5723,Z2226,Z2226⟩,⟨(R u57 Z2928 57),(R Z6678 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4240,Z7728,(R u65 Z854 65)⟩,⟨Z1735,Z5247,Z1735,Z1735⟩,⟨Z2448,Z5826,Z2448,Z2448⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6905,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3489,(R Z7160 u47 47),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),(R (R Z4514 u42 42) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1945,Z5401,Z1945,Z1945⟩,⟨Z2666,(R Z6224 u47 47),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z367 68),Z3727,(R Z7431 u47 47),(R u68 Z367 68)⟩,⟨Z1282,Z4668,Z1282,Z1282⟩,⟨Z2055,(R (R Z5549 u42 42) u106 106),Z2055,Z2055⟩,⟨(R u53 Z2810 53),Z6514,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z3971,(R Z7601 u31 31),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u124 Z1435 124),(R Z5127 u86 86),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2266 u42 42) u60 60),Z5752,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u121 Z2944 121),Z6742,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z916 u86 86),Z4290,(R (R Z7766 u30 30) u47 47),(R Z916 u86 86)⟩,⟨Z1789,(R (R Z5273 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2481,(R Z5914 u30 30),Z2481,Z2481⟩,⟨(R u128 Z3200 128),Z6964,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u124 Z3302 124) 128),(R (R Z7006 u31 31) u47 47),(R u1 Z14 1)⟩,⟨Z964,Z4352,Z7825,Z964⟩,⟨(R u4 Z1831 4),Z5316,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2502,Z6034,Z2502,Z2502⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3574,Z7232,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1167,(R (R Z4562 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1975,Z5452,Z1975,Z1975⟩,⟨(R u53 Z2721 53),Z6354,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3778,(R Z7456 u31 31),(R Z461 u14 14)⟩,⟨Z1335,Z4703,Z1335,Z1335⟩,⟨Z2079,Z5662,Z2079,Z2079⟩,⟨(R Z2881 u64 64),(R Z6561 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4174 u86 86),(R Z7658 u31 31),(R u78 Z693 78)⟩,⟨(R u78 Z1545 78),(R Z5159 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u77 Z2334 77),(R (R Z5778 u42 42) u106 106),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6800,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,Z7042,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4398,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z5358,Z1871,Z1871⟩,⟨Z2585,Z6114,Z2585,Z2585⟩⟩,⟨⟨(R Z277 u86 86),Z3615,(R Z7261 u31 31),(R Z277 u86 86)⟩,⟨(R u32 Z1196 32),(R (R Z4585 u42 42) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2012,Z5481,Z2012,Z2012⟩,⟨(R u117 Z2745 117),Z6418,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3826,(R Z7480 u47 47),(R Z540 u79 79)⟩,⟨Z1373,(R (R (R Z5063 u42 42) u86 86) u106 106),Z1373,Z1373⟩,⟨(R Z2210 u47 47),Z5692,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2904,Z6630,Z2904,Z2904⟩⟩,⟨⟨(R u32 Z777 32),Z4212,(R Z7693 u30 30),(R u32 Z777 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5192 u86 86),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u78 Z2389 78),Z5806,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6852 u31 31),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3418,Z7112,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z4476 u42 42) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1917 117),Z5382,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z6182,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3680,Z7407,(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),Z4636,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,Z5533,Z2033,Z2033⟩,⟨(R u53 Z2763 53),Z6471,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3877,(R (R Z7528 u30 30) u47 47),(R u68 Z574 68)⟩,⟨Z1393,(R (R (R Z5092 u42 42) u86 86) u106 106),Z1393,Z1393⟩,⟨Z2233,Z5732,Z2233,Z2233⟩,⟨(R u121 Z2932 121),(R Z6692 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z879,Z4252,(R (R Z7736 u30 30) u31 31),Z879⟩,⟨Z1750,Z5254,Z1750,Z1750⟩,⟨(R Z2452 u79 79),Z5842,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6934,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3500,(R Z7192 u30 30),(R u68 Z164 68)⟩,⟨Z1130,Z4528,Z1130,Z1130⟩,⟨Z1957,Z5407,Z1957,Z1957⟩,⟨Z2678,Z6302,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z377 68),Z3733,Z7438,(R u68 Z377 68)⟩,⟨(R Z1310 u30 30),Z4674,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2059,Z5557,Z2059,Z2059⟩,⟨(R u53 Z2820 53),(R (R Z6533 u30 30) u31 31),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u77 Z644 77),(R Z4128 u86 86),(R Z7634 u31 31),(R u77 Z644 77)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5134 u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u124 Z2276 124),(R (R Z5757 u42 42) u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z2953 57),Z6756,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z926,Z4300,(R Z7782 u31 31),Z926⟩,⟨Z1796,Z5283,Z1796,Z1796⟩,⟨Z2485,Z5970,Z2485,Z2485⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6973 u31 31),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7013 u47 47),(R u65 Z20 65)⟩,⟨Z969,Z4363,Z7835,Z969⟩,⟨(R u4 Z1837 4),Z5329,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6054,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3583,Z7242,(R u65 Z213 65)⟩,⟨Z1175,(R (R Z4566 u42 42) u106 106),Z1175,Z1175⟩,⟨Z1984,Z5459,Z1984,Z1984⟩,⟨(R u53 Z2729 53),(R Z6366 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3787,Z7461,(R u78 Z472 78)⟩,⟨Z1339,Z4708,Z1339,Z1339⟩,⟨Z2083,(R (R Z5666 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u128 Z2890 128),(R Z6578 u31 31),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4182 u86 86),(R Z7664 u47 47),(R u78 Z697 78)⟩,⟨Z1594,(R Z5170 u86 86),Z1594,Z1594⟩,⟨Z2348,(R (R Z5784 u42 42) u106 106),Z2348,Z2348⟩,⟨(R u121 Z3037 121),Z6821,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3373,(R Z7050 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4407,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1881 53),Z5366,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2601,(R Z6129 u30 30),Z2601,Z2601⟩⟩,⟨⟨(R u15 Z296 15),Z3620,Z7268,(R u15 Z296 15)⟩,⟨Z1205,Z4592,Z1205,Z1205⟩,⟨Z2018,Z5490,Z2018,Z2018⟩,⟨(R u117 Z2750 117),Z6430,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3830,(R Z7486 u47 47),(R Z545 u79 79)⟩,⟨Z1378,(R Z5069 u86 86),Z1378,Z1378⟩,⟨Z2217,Z5704,Z2217,Z2217⟩,⟨(R u57 Z2916 57),Z6654,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4224,(R Z7699 u31 31),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z5201,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z5816,Z2428,Z2428⟩,⟨(R u124 Z3094 124),Z6869,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3425,(R (R Z7128 u30 30) u31 31),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z4490,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,Z5388,Z1928,Z1928⟩,⟨Z2649,(R Z6194 u30 30),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z346 4),Z3690,(R Z7414 u31 31),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z4650,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2041,Z5540,Z2041,Z2041⟩,⟨(R u117 Z2784 117),Z6486,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3881,Z7562,(R u68 Z583 68)⟩,⟨(R u32 Z1400 32),(R Z5103 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2237,Z5737,Z2237,Z2237⟩,⟨(R u121 Z2936 121),Z6719,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z888,Z4268,(R (R Z7745 u30 30) u47 47),Z888⟩,⟨(R Z1763 u106 106),Z5261,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2467,Z5853,Z2467,Z2467⟩,⟨(R Z3179 u64 64),Z6941,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3528,Z7198,(R u68 Z168 68)⟩,⟨(R Z1151 u31 31),Z4540,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1963,Z5414,Z1963,Z1963⟩,⟨(R Z2692 u60 60),(R Z6314 u31 31),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z387,Z3739,Z7442,Z387⟩,⟨Z1315,Z4679,Z1315,Z1315⟩,⟨Z2064,Z5566,Z2064,Z2064⟩,⟨(R u117 Z2834 117),(R Z6538 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R Z4146 u86 86),(R Z7645 u30 30),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1474,(R Z5144 u86 86),Z1474,Z1474⟩,⟨(R Z2290 u106 106),(R (R Z5762 u42 42) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6779,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z940,Z4310,(R Z7787 u31 31),Z940⟩,⟨Z1805,Z5294,Z1805,Z1805⟩,⟨Z2489,Z5986,Z2489,Z2489⟩,⟨(R u128 Z3243 128),Z6986,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,Z7022,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z4374,(R Z7843 u47 47),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5334,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6070,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z228,Z3589,(R (R Z7248 u30 30) u31 31),Z228⟩,⟨Z1179,(R (R Z4572 u42 42) u106 106),Z1179,Z1179⟩,⟨(R Z2003 u47 47),(R (R Z5465 u42 42) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2737 117),Z6378,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3795,Z7466,(R u15 Z500 15)⟩,⟨Z1349,Z4718,Z1349,Z1349⟩,⟨(R u121 Z2121 121),(R (R Z5671 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2896 128),(R (R Z6592 u31 31) u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),(R Z4188 u86 86),Z7671,(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5176 u86 86),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2362,Z5795,Z2362,Z2362⟩,⟨(R u121 Z3041 121),(R Z6830 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3380,(R Z7073 u31 31),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z4415,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z5372,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2608,Z6142,Z2608,Z2608⟩⟩,⟨⟨Z323,Z3637,(R Z7280 u47 47),Z323⟩,⟨(R (R Z1230 u86 86) u96 96),Z4604,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2024,Z5501,Z2024,Z2024⟩,⟨(R u53 Z2754 53),(R Z6453 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3854,Z7504,(R u4 Z554 4)⟩,⟨Z1385,(R Z5076 u86 86),Z1385,Z1385⟩,⟨Z2222,(R (R Z5713 u42 42) u106 106),Z2222,Z2222⟩,⟨(R u57 Z2921 57),(R Z6664 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4230,(R Z7703 u31 31),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5215,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z5821,Z2438,Z2438⟩,⟨(R u124 Z3098 124),(R Z6892 u31 31),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3462,(R Z7139 u31 31),(R u4 Z156 4)⟩,⟨Z1088,Z4499,Z1088,Z1088⟩,⟨Z1937,Z5395,Z1937,Z1937⟩,⟨Z2661,Z6210,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z353 4),Z3718,(R Z7425 u31 31),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),Z4658,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,(R (R Z5544 u42 42) u106 106),Z2047,Z2047⟩,⟨Z2806,Z6502,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z590 68),Z3885,Z7586,(R u68 Z590 68)⟩,⟨Z1423,(R Z5108 u86 86),Z1423,Z1423⟩,⟨Z2241,Z5742,Z2241,Z2241⟩,⟨(R u121 Z2940 121),(R Z6728 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z911 u86 86),Z4279,(R (R Z7756 u30 30) u47 47),(R Z911 u86 86)⟩,⟨Z1779,(R (R Z5268 u42 42) u106 106),Z1779,Z1779⟩,⟨(R (R Z2477 u47 47) u64 64),Z5859,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3183 u30 30),(R Z6950 u31 31),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3536,Z7209,(R u68 Z172 68)⟩,⟨Z1158,Z4552,Z1158,Z1158⟩,⟨Z1967,Z5424,Z1967,Z1967⟩,⟨(R u124 Z2700 124),Z6326,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3749,(R Z7447 u30 30),(R u65 Z421 65)⟩,⟨Z1320,Z4687,Z1320,Z1320⟩,⟨Z2068,Z5573,Z2068,Z2068⟩,⟨(R u117 Z2844 117),(R Z6546 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),(R (R (R Z4152 u42 42) u86 86) u106 106),(R (R Z7649 u30 30) u47 47),(R u78 (R u77 Z685 77) 78)⟩,⟨(R u77 Z1481 77),(R (R (R Z5149 u42 42) u86 86) u106 106),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R (R Z2319 u13 13) u47 47),(R (R Z5767 u42 42) u106 106),(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨Z2999,(R Z6783 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z944,Z4327,(R (R Z7794 u31 31) u47 47),Z944⟩,⟨Z1815,Z5301,Z1815,Z1815⟩,⟨Z2493,Z5998,Z2493,Z2493⟩,⟨(R u128 Z3247 128),(R Z6995 u30 30),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u124 Z3296 124) 128),(R Z7003 u31 31),(R u1 Z11 1)⟩,⟨Z956,Z4342,(R Z7820 u47 47),Z956⟩,⟨(R u4 Z1825 4),Z5309,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2498,(R Z6018 u47 47),Z2498,Z2498⟩⟩,⟨⟨(R u1 Z181 1),Z3563,(R Z7228 u30 30),(R u1 Z181 1)⟩,⟨Z1164,(R (R Z4558 u42 42) u106 106),Z1164,Z1164⟩,⟨Z1972,(R (R Z5444 u42 42) u106 106),Z1972,Z1972⟩,⟨(R u124 Z2709 124),(R Z6340 u47 47),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3763,(R Z7453 u31 31),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1329,Z4696,Z1329,Z1329⟩,⟨Z2076,(R (R Z5653 u42 42) u106 106),Z2076,Z2076⟩,⟨Z2859,(R (R Z6557 u30 30) u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z690 78),(R Z4167 u86 86),(R Z7655 u31 31),(R u78 Z690 78)⟩,⟨(R u78 Z1532 78),(R (R (R Z5155 u42 42) u86 86) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2326,(R (R Z5773 u42 42) u106 106),Z2326,Z2326⟩,⟨(R u57 Z3014 57),Z6789,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R Z7031 u47 47),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z4384 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z5355,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2581,(R Z6090 u47 47),Z2581,Z2581⟩⟩,⟨⟨(R Z254 u14 14),Z3596,(R Z7257 u31 31),(R Z254 u14 14)⟩,⟨Z1186,(R (R Z4582 u42 42) u106 106),Z1186,Z1186⟩,⟨Z2009,(R (R Z5472 u42 42) u106 106),Z2009,Z2009⟩,⟨(R u117 Z2742 117),(R Z6409 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z523,Z3806,Z7475,Z523⟩,⟨Z1369,(R Z5057 u86 86),Z1369,Z1369⟩,⟨(R Z2131 u106 106),Z5688,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2901,Z6614,Z2901,Z2901⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4200,(R (R Z7688 u30 30) u31 31),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5185 u86 86),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2382,Z5802,Z2382,Z2382⟩,⟨(R u124 Z3087 124),(R (R Z6845 u30 30) u47 47),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3413,Z7080,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4473 u42 42) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1911 117),(R (R Z5378 u42 42) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,Z6162,Z2623,Z2623⟩⟩,⟨⟨(R Z333 u79 79),Z3649,(R Z7401 u30 30),(R Z333 u79 79)⟩,⟨Z1235,Z4623,Z1235,Z1235⟩,⟨Z2029,Z5528,Z2029,Z2029⟩,⟨(R u53 Z2760 53),Z6466,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3874,Z7520,(R u4 Z563 4)⟩,⟨Z1390,(R Z5086 u86 86),Z1390,Z1390⟩,⟨Z2228,Z5725,Z2228,Z2228⟩,⟨(R u57 Z2929 57),(R Z6680 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z859,Z4246,(R (R Z7733 u30 30) u31 31),Z859⟩,⟨(R Z1736 u42 42),(R (R Z5248 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2449 u79 79),Z5830,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6907 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3493,(R Z7167 u47 47),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R (R Z4516 u42 42) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1949,Z5402,Z1949,Z1949⟩,⟨Z2667,Z6226,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z371 68),Z3729,Z7432,(R u68 Z371 68)⟩,⟨Z1288,Z4669,Z1288,Z1288⟩,⟨Z2056,(R (R Z5550 u42 42) u106 106),Z2056,Z2056⟩,⟨(R u53 Z2817 53),Z6518,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R Z4122 u86 86),(R (R Z7602 u31 31) u47 47),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u124 Z1436 124),(R (R (R Z5128 u42 42) u86 86) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2267 u60 60),(R (R Z5753 u42 42) u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2945 121),Z6749,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z917,Z4291,(R Z7772 u31 31),Z917⟩,⟨Z1790,(R (R Z5275 u42 42) u106 106),Z1790,Z1790⟩,⟨Z2482,Z5954,Z2482,Z2482⟩,⟨Z3209,Z6965,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u124 Z3307 124) 128),(R Z7007 u31 31),(R u1 Z15 1)⟩,⟨Z966,Z4354,(R Z7827 u47 47),Z966⟩,⟨(R u4 Z1833 4),(R (R Z5317 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6042,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3575,Z7233,(R u65 Z207 65)⟩,⟨Z1169,(R (R Z4563 u42 42) u106 106),Z1169,Z1169⟩,⟨Z1976,(R (R Z5454 u42 42) u106 106),Z1976,Z1976⟩,⟨(R u53 Z2724 53),Z6358,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3780,(R Z7457 u31 31),(R (R Z462 u14 14) u42 42)⟩,⟨Z1336,Z4704,Z1336,Z1336⟩,⟨Z2080,(R (R Z5663 u42 42) u106 106),Z2080,Z2080⟩,⟨(R Z2883 u64 64),(R Z6562 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4175 u86 86),Z7660,(R u78 Z694 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5161 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u77 Z2336 77),(R (R Z5779 u42 42) u106 106),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6812,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R Z7044 u31 31),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4402,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z5359,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2598,Z6118,Z2598,Z2598⟩⟩,⟨⟨Z281,Z3617,(R (R Z7262 u31 31) u47 47),Z281⟩,⟨(R u32 Z1197 32),(R (R Z4586 u42 42) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,Z5486,Z2013,Z2013⟩,⟨(R u117 Z2747 117),Z6422,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3827,Z7481,(R Z541 u79 79)⟩,⟨Z1374,(R Z5064 u86 86),Z1374,Z1374⟩,⟨(R Z2212 u47 47),Z5694,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 Z2905 128),Z6634,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4213 u42 42) u106 106),(R (R Z7694 u30 30) u47 47),(R u32 Z778 32)⟩,⟨Z1659,Z5196,Z1659,Z1659⟩,⟨(R u78 Z2390 78),Z5807,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z6853 u31 31) u47 47),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3420,(R Z7115 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z4484,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1919,Z5383,Z1919,Z1919⟩,⟨Z2645,Z6186,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z340 4),Z3682,(R Z7408 u47 47),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),Z4643,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2036,Z5535,Z2036,Z2036⟩,⟨(R u117 Z2780 117),Z6474,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3878,(R Z7533 u31 31),(R u68 Z577 68)⟩,⟨Z1394,(R Z5095 u86 86),Z1394,Z1394⟩,⟨Z2234,Z5733,Z2234,Z2234⟩,⟨(R u121 Z2933 121),Z6694,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z882,Z4256,(R (R Z7737 u30 30) u31 31),Z882⟩,⟨(R Z1760 u106 106),Z5256,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2453 u79 79),Z5846,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6936 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3505,(R Z7193 u31 31),(R u68 Z165 68)⟩,⟨Z1132,Z4530,Z1132,Z1132⟩,⟨Z1959,Z5410,Z1959,Z1959⟩,⟨Z2679,Z6306,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z378 68),Z3735,Z7439,(R u68 Z378 68)⟩,⟨(R Z1311 u30 30),Z4675,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2060,Z5558,Z2060,Z2060⟩,⟨(R u53 Z2821 53),(R (R Z6534 u30 30) u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R Z4130 u86 86),Z7641,(R (R u77 Z651 77) u79 79)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),(R Z5137 u86 86),(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R u124 Z2278 124),(R (R Z5759 u42 42) u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z2955 57),Z6758,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z930,Z4306,(R Z7783 u31 31),Z930⟩,⟨Z1797,Z5285,Z1797,Z1797⟩,⟨(R u128 Z2486 128),Z5974,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z6976,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z7016,(R u65 Z21 65)⟩,⟨Z970,Z4364,(R Z7837 u47 47),Z970⟩,⟨(R u4 Z1838 4),(R (R Z5330 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6058,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3585,Z7243,(R u65 Z214 65)⟩,⟨Z1176,(R (R Z4568 u42 42) u106 106),Z1176,Z1176⟩,⟨(R Z1998 u47 47),Z5462,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2732 53),Z6370,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3789,Z7462,(R u78 Z478 78)⟩,⟨Z1340,Z4713,Z1340,Z1340⟩,⟨(R u57 Z2095 57),(R (R Z5667 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2891,(R Z6582 u31 31),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z698 78),(R Z4183 u86 86),Z7665,(R u78 Z698 78)⟩,⟨Z1597,(R Z5171 u86 86),Z1597,Z1597⟩,⟨Z2350,(R (R Z5785 u42 42) u106 106),Z2350,Z2350⟩,⟨(R u121 Z3038 121),Z6823,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3375,Z7070,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z4408,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5367,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2602,(R Z6130 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R u15 Z301 15),Z3632,(R Z7269 u47 47),(R u15 Z301 15)⟩,⟨Z1215,Z4596,Z1215,Z1215⟩,⟨Z2021,Z5492,Z2021,Z2021⟩,⟨(R u117 Z2751 117),Z6434,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,Z3832,Z7501,Z546⟩,⟨Z1379,(R Z5071 u86 86),Z1379,Z1379⟩,⟨Z2219,(R (R Z5709 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u57 Z2917 57),Z6658,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4226,(R Z7700 u31 31),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5202,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z5817,Z2429,Z2429⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z6871 u47 47),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3427,(R Z7131 u30 30),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z4491,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z5390,Z1931,Z1931⟩,⟨Z2658,(R Z6198 u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z347 4),Z3691,(R Z7420 u47 47),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z4651,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,Z5541,Z2044,Z2044⟩,⟨(R u117 Z2785 117),(R Z6493 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3882,Z7567,(R u68 Z586 68)⟩,⟨(R u32 Z1405 32),(R Z5104 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2238,Z5738,Z2238,Z2238⟩,⟨(R u121 Z2937 121),(R Z6721 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z892,(R (R Z4273 u42 42) u106 106),(R (R Z7751 u30 30) u47 47),Z892⟩,⟨(R Z1764 u106 106),Z5263,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2469,Z5855,Z2469,Z2469⟩,⟨(R (R Z3180 u30 30) u64 64),Z6942,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3530,(R Z7199 u47 47),(R u68 Z169 68)⟩,⟨(R Z1153 u31 31),Z4546,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1964,Z5417,Z1964,Z1964⟩,⟨Z2693,(R Z6316 u31 31),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z389 1),Z3741,(R (R Z7444 u30 30) u31 31),(R u1 Z389 1)⟩,⟨Z1316,Z4680,Z1316,Z1316⟩,⟨Z2065,Z5568,Z2065,Z2065⟩,⟨(R u117 Z2835 117),(R Z6541 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R Z4148 u86 86),(R Z7646 u30 30),(R u78 (R u77 Z682 77) 78)⟩,⟨(R u77 Z1476 77),(R Z5146 u86 86),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2295,(R (R Z5763 u42 42) u106 106),Z2295,Z2295⟩,⟨(R u121 Z2977 121),Z6780,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z941,Z4314,(R (R Z7788 u31 31) u47 47),Z941⟩,⟨Z1808,Z5296,Z1808,Z1808⟩,⟨(R u128 Z2490 128),(R Z5989 u30 30),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 Z3244 128),(R Z6989 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,Z7023,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4380,Z7844,(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5336,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,Z6074,Z2560,Z2560⟩⟩,⟨⟨Z244,Z3591,(R Z7251 u30 30),Z244⟩,⟨Z1180,(R (R Z4573 u42 42) u106 106),Z1180,Z1180⟩,⟨Z2004,(R (R Z5466 u42 42) u106 106),Z2004,Z2004⟩,⟨(R u117 Z2738 117),Z6386,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z505 15),Z3799,Z7468,(R u15 Z505 15)⟩,⟨(R Z1363 u31 31),Z4729,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u121 Z2123 121),Z5675,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,(R Z6594 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),Z4192,Z7674,(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5177 u86 86),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2370 u14 14) u42 42),Z5796,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6831,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3382,Z7076,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z4416,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R (R Z5373 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2609,Z6145,Z2609,Z2609⟩⟩,⟨⟨(R Z328 u79 79),Z3639,(R Z7284 u47 47),(R Z328 u79 79)⟩,⟨(R Z1231 u86 86),Z4608,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2025,Z5508,Z2025,Z2025⟩,⟨(R u53 Z2755 53),(R Z6454 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3861,Z7506,(R u4 Z555 4)⟩,⟨Z1386,(R (R (R Z5078 u42 42) u86 86) u106 106),Z1386,Z1386⟩,⟨Z2223,(R (R Z5715 u42 42) u106 106),Z2223,Z2223⟩,⟨(R u57 Z2922 57),Z6666,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4231,Z7706,(R u65 Z845 65)⟩,⟨Z1706,(R (R Z5225 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2439,Z5822,Z2439,Z2439⟩,⟨(R u124 Z3102 124),Z6895,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3465,(R (R Z7142 u31 31) u47 47),(R u4 Z157 4)⟩,⟨(R Z1097 u30 30),Z4506,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1939,Z5396,Z1939,Z1939⟩,⟨Z2662,Z6214,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z361 68),Z3719,Z7426,(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),Z4659,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2050,(R (R Z5545 u42 42) u106 106),Z2050,Z2050⟩,⟨(R u53 Z2807 53),Z6506,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3886,(R (R Z7588 u30 30) u31 31),(R u68 Z592 68)⟩,⟨(R u124 Z1424 124),(R Z5111 u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R u121 Z2941 121),Z6733,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z913 u86 86),Z4284,(R Z7759 u30 30),(R Z913 u86 86)⟩,⟨Z1782,(R (R Z5269 u42 42) u106 106),Z1782,Z1782⟩,⟨(R (R Z2478 u47 47) u64 64),Z5862,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u128 Z3195 128),Z6953,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3538,(R Z7212 u47 47),(R u68 Z173 68)⟩,⟨Z1160,(R (R Z4553 u42 42) u106 106),Z1160,Z1160⟩,⟨Z1968,Z5427,Z1968,Z1968⟩,⟨(R u124 Z2701 124),Z6330,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3756,(R Z7448 u30 30),(R u65 Z422 65)⟩,⟨Z1322,Z4688,Z1322,Z1322⟩,⟨Z2070,Z5575,Z2070,Z2070⟩,⟨(R u117 Z2845 117),(R Z6549 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R Z4160 u86 86),(R Z7650 u30 30),(R u78 (R u77 Z686 77) 78)⟩,⟨(R u77 Z1485 77),(R (R (R Z5150 u42 42) u86 86) u106 106),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2320 u13 13),(R (R Z5768 u42 42) u106 106),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u57 Z3010 57),(R Z6784 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z945,Z4328,Z7797,Z945⟩,⟨Z1816,Z5302,Z1816,Z1816⟩,⟨(R u128 Z2494 128),Z6002,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3263,(R Z6996 u30 30),Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39975 ok39975)
