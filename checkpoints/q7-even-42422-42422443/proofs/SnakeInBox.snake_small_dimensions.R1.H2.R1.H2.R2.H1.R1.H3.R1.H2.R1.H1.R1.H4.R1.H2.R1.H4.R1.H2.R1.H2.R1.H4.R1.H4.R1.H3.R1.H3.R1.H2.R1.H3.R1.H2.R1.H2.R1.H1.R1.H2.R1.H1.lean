import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s34667 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 8191075029336124031002) (lf 90117)) (node (lf 10805829785) (lf 963870386419318838) (lf 10805829785) (lf 10805829785)) (node (lf 963880284776317062) (lf 1080966172667314234) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1007727) (lf 1022438074846249028) (lf 1007727) (lf 1007727))) (node (node (lf 1253521) (lf 102265185689658) (lf 990879885126254624) (lf 1253521)) (node (lf 15637815465) (lf 138550008840236) (lf 15637815465) (lf 15637815465)) (node (lf 7583948873) (lf 1035947769116541018) (lf 7583948873) (lf 7583948873)) (node (lf 1153054011731837160) (lf 8117450174931155845132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11879456909) (lf 983047) (lf 8191237165519779430438) (lf 11879456909)) (node (lf 62125695688745) (lf 1144009971320078382) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191327264458147414166) (lf 1022435872601735188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 1153049057485979662) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 117656670634070) (lf 1153043563014766652) (lf 1269787)) (node (lf 1126003273486450858) (lf 16107044964) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778333) (lf 1022424878559035428) (lf 778333) (lf 778333)) (node (lf 3293461) (lf 8191327227616722354196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204359) (lf 3424613) (lf 1153040262198132762) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1035940075085283404) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 1135019264605536332) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1022439175968505948) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 139648581017726) (lf 1153042461624074272) (lf 10403045515)) (node (lf 12550758539) (lf 9298077842039919706156) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 1144052852273938552) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 6789077437138304417806) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 102263641718842) (lf 990888681219276848) (lf 12013756563)) (node (lf 8855234388183685070992) (lf 9372080992216517935150) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232909905947) (lf 1022439171270885398) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 6125039689778361270292) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 131948912345095) (lf 8560262135479863541828) (lf 120409073901723)) (node (lf 16980091053) (lf 8486340043499488362550) (lf 16980091053) (lf 16980091053)) (node (lf 57731139018789) (lf 1130525563401519142) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 7231844335302459260950) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3424627) (lf 6936723457217891975200) (lf 1351813)) (node (lf 127004935774371) (lf 1080983767940464730) (lf 127004935774371) (lf 127004935774371)) (node (lf 981896882577490058) (lf 1135019264605880396) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175177933) (lf 6789068428839538032652) (lf 16175177933) (lf 16175177933))) (node (node (lf 11611021453) (lf 1080958477629521964) (lf 8560118002699601379364) (lf 11611021453)) (node (lf 130304007577741) (lf 112161863598126) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832672917) (lf 1022438071088152588) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 1153011674090078222) (lf 1728691) (lf 1728691))) (node (node (lf 100615985504407) (lf 112156897542151) (lf 1153043562209460272) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 140754333941786) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050865) (lf 6494001592850987663380) (lf 17249050865) (lf 17249050865))) (node (node (lf 12684894349) (lf 11544018988) (lf 8560289170271767347292) (lf 12684894349)) (node (lf 17248428193) (lf 981884782378696758) (lf 17248428193) (lf 17248428193)) (node (lf 9076870068535266394310) (lf 1022424879901212728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 6789194535126662774806) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335877) (lf 3359103) (lf 828750296527601696) (lf 335877)) (node (lf 3825541159) (lf 95669054717996) (lf 3825541159) (lf 3825541159)) (node (lf 1062970472097464460) (lf 138546787418190) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449731119) (lf 8191075021639542636556) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 12214902838) (lf 6789194543922755797030) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 9297978763947629002798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511405016791359471638) (lf 1022425976594284558) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 990869989521604622) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 9060515918) (lf 1153043562746331192) (lf 2214797333)) (node (lf 66524279136281) (lf 15435874382) (lf 66524279136281) (lf 66524279136281)) (node (lf 8523604055) (lf 1130512368859136032) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 846758097967349780) (lf 3178765) (lf 3178765))) (node (node (lf 88521357582479) (lf 1144009973467955246) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 1035930175722340410) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 140752723607612) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211583) (lf 999881586957074454) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548871) (lf 3490135) (lf 1153012774407028762) (lf 548871)) (node (lf 1335331) (lf 100066162311222) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 8855473085556978401338) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 614443) (lf 140752723673156) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 10604290126) (lf 7305793446681575456800) (lf 1646745)) (node (lf 3154485291) (lf 9371765739143089799212) (lf 3154485291) (lf 3154485291)) (node (lf 925773) (lf 9372081016405773746266) (lf 925773) (lf 925773)) (node (lf 1153054011731804336) (lf 8191345237617185357836) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1543675923) (lf 17046683653) (lf 1153042462026727462) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 9298140893534214635566) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 1044959918052671508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 6493929535256949604372) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834265098) (lf 1144031962157006934) (lf 1044943972181000254) (lf 1270064576834265098)) (node (lf 1126002723126591642) (lf 131956831289446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778273) (lf 1022439172210409508) (lf 778273) (lf 778273)) (node (lf 3227927) (lf 1153042460818767892) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3424615) (lf 1153049058291286042) (lf 1335435)) (node (lf 774711505958748292) (lf 117658348077134) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012101) (lf 981896877006602316) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 140754334482524) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 819749699107340332) (lf 6789149506826970382372) (lf 13624369291)) (node (lf 26941055082509) (lf 94566053691436) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1022401787203895308) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8559964868217642598414) (lf 2007267) (lf 2007267))) (node (node (lf 1243006692703223812) (lf 1035930175722176517) (lf 7969876242132420296752) (lf 1243006692703223812)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 1130491477735243802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544365527102) (lf 720657308400746516) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805797005) (lf 1080990361923141639) (lf 8191327255104513048646) (lf 10805797005)) (node (lf 69823216672815) (lf 918834387595395126) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 1022420481317765168) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 8191075027137100775446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3408249) (lf 8191102054232423186464) (lf 188423)) (node (lf 100617059360931) (lf 131951999451236) (lf 100617059360931) (lf 100617059360931)) (node (lf 5167947789) (lf 1035945568885194830) (lf 5167947789) (lf 5167947789)) (node (lf 15906480301) (lf 1153002877862707212) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 1144008871808172037) (lf 1153024869706203172) (lf 1171471)) (node (lf 8707709976289488486564) (lf 11677761582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990910679371776148) (lf 140752723214348) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131109) (lf 8117315068041846112270) (lf 8121131109) (lf 8121131109))) (node (node (lf 118209782145171) (lf 1080976069815566412) (lf 1153024871048380472) (lf 118209782145171)) (node (lf 101717107859607) (lf 13690847308) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 1130494776672829472) (lf 1810651) (lf 1810651)) (node (lf 3260675) (lf 8560036929110215540756) (lf 3260675) (lf 3260675))) (node (node (lf 14832279693) (lf 1080958479173025836) (lf 14832279693) (lf 14832279693)) (node (lf 140750106263712) (lf 9371981917422762115126) (lf 140750106263712) (lf 140750106263712)) (node (lf 1908841) (lf 1130525564609478712) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 8191147084731138834454) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335897) (lf 3473791) (lf 8560118000500578123808) (lf 335897)) (node (lf 7046766629) (lf 8855220876281263800364) (lf 7046766629) (lf 7046766629)) (node (lf 6375989323) (lf 1135039055815114830) (lf 6375989323) (lf 6375989323)) (node (lf 17114718439) (lf 8191093036038052151308) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 1105998) (lf 1153018272770555942) (lf 3288473615)) (node (lf 97318524477583) (lf 837765196256067630) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 140752723230734) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783927) (lf 8191237152325639897102) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972959257) (lf 131950455947342) (lf 1044938474622795836) (lf 5972959257)) (node (lf 1405189058262794264) (lf 17046683726) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364451407) (lf 1130524463487221792) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293453) (lf 1153024868632461332) (lf 3293453) (lf 3293453))) (node (node (lf 122606218076311) (lf 1294414) (lf 122606218076311) (lf 122606218076311)) (node (lf 13490495683) (lf 1144016568389845050) (lf 13490495683) (lf 13490495683)) (node (lf 132506789404841) (lf 124807857881150) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 8560172038198548529174) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 1153022670011826202) (lf 286739)) (node (lf 11476967587) (lf 1035930179480633402) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 9298239979323086733370) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 10604306532) (lf 8560181050895361425440) (lf 1006739467)) (node (lf 11745468587) (lf 8855274919476792344620) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 1144040757645852772) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 5903624714399380570126) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 100064618463286) (lf 8117396151526836600880) (lf 1812127763)) (node (lf 11879702697) (lf 1135002771931299886) (lf 11879702697) (lf 11879702697)) (node (lf 8120901657) (lf 1130491477466808342) (lf 8120901657) (lf 8120901657)) (node (lf 14020088513050675216444) (lf 7969669061156398088212) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698143899) (lf 1080983766396960858) (lf 1044953867785797694) (lf 14698143899)) (node (lf 12685107373) (lf 16107110512) (lf 12685107373) (lf 12685107373)) (node (lf 729121) (lf 1022413883576811558) (lf 729121) (lf 729121)) (node (lf 3162395) (lf 8191048005539336503318) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3391851) (lf 6936714450018637217824) (lf 1597603)) (node (lf 1368103) (lf 10604183630) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1080976068271964236) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 140754334498910) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797105876965343236) (lf 94566926106668) (lf 792723698531827748) (lf 9887797105876965343236)) (node (lf 33538124849165) (lf 8855419034664868462636) (lf 33538124849165) (lf 33538124849165)) (node (lf 14161584277) (lf 1022408384273760268) (lf 14161584277) (lf 14161584277)) (node (lf 2023651) (lf 6789122473134578204686) (lf 2023651) (lf 2023651))) (node (node (lf 1220755) (lf 102263642062906) (lf 8560181059691454447664) (lf 1220755)) (node (lf 837769598262853778) (lf 12214796342) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 1022424877887946778) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106334) (lf 8117288049742616723476) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684845205) (lf 1144040758250029158) (lf 1153042464174211142) (lf 12684845205)) (node (lf 12685090977) (lf 1035927976699084854) (lf 12685090977) (lf 12685090977)) (node (lf 108202919607636519910162470) (lf 1022438073504071728) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3457325) (lf 8117306065240637866006) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3219847) (lf 6936768493214165762080) (lf 1237127)) (node (lf 6715398561535624495238) (lf 1080990365010231398) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713566560397) (lf 119853479051342) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 8191029985643268849676) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593105863934074886) (lf 95666437734446) (lf 8117450188125295378468) (lf 9961593105863934074886)) (node (lf 8707709976289488437388) (lf 138550143057966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269854576788) (lf 1130491476929937422) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523817079) (lf 8191147080333092323342) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026202252887867526) (lf 1135019265344110668) (lf 140749836894264) (lf 7896026202252887867526)) (node (lf 828762948696850582) (lf 126457528238156) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810637) (lf 1130504672277626912) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 7231916391796985692180) (lf 3514795) (lf 3514795))) (node (node (lf 990879889287708812) (lf 819750800296689710) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4765294659) (lf 1144014369366933558) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 1022424880169648188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 8117396137233185439766) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187975) (lf 9060335621) (lf 7969840204539308245024) (lf 1187975)) (node (lf 11342766245) (lf 102266124582956) (lf 11342766245) (lf 11342766245)) (node (lf 6375989263) (lf 9298140915524447191126) (lf 6375989263) (lf 6375989263)) (node (lf 1974385) (lf 8560081960708442816524) (lf 1974385) (lf 1974385))) (node (node (lf 139277) (lf 15435874309) (lf 1153022670817132582) (lf 139277)) (node (lf 792729753094504590) (lf 8043699246124900122670) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 135804250415303) (lf 1130493676355878932) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 8560181040999756775438) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393367) (lf 138547525812302) (lf 8191246184813662093372) (lf 12416393367)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 1130531060557086752) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244303) (lf 1044916484390240276) (lf 3244303) (lf 3244303))) (node (node (lf 8191075032088930599054) (lf 15436333158) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 138003608223806) (lf 128108541313192) (lf 128108541313192)) (node (lf 3342661) (lf 8191327228716233981974) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 990876586591371290) (lf 1138821)) (node (lf 12013887651) (lf 1144016570537721914) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 981896874993238092) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 1022439175700070488) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 131951999639664) (lf 8560262115688654241824) (lf 9597722763)) (node (lf 11745452195) (lf 8043699245025388494892) (lf 11745452195) (lf 11745452195)) (node (lf 1761491) (lf 1080990362460094566) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 8559955861018387841038) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1080963973643681799) (lf 8191201142220318539824) (lf 12013707411)) (node (lf 11879686289) (lf 9371981913024715604014) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1022424877619511318) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 6493947549655459119124) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111115) (lf 1135026961925505114) (lf 140752387293246) (lf 14698111115)) (node (lf 16980091067) (lf 17046683768) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 1022424878693253158) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 6125039690877872898070) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3408241) (lf 8191093047033168429088) (lf 303109)) (node (lf 88859811120682653817520134) (lf 1035945572643422294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698520779) (lf 1035940072535146572) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 5534689831825006821388) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731940491) (lf 94564711235591) (lf 1153018272636338212) (lf 9731940491)) (node (lf 95119232770189) (lf 9371981911925203976236) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443449541) (lf 124803965501452) (lf 16443449541) (lf 16443449541)) (node (lf 2056403) (lf 7969714093854136991758) (lf 2056403) (lf 2056403))) (node (node (lf 10256777027746147745798) (lf 1144016568994218042) (lf 8191345257408394657840) (lf 10256777027746147745798)) (node (lf 34638441930775) (lf 12482887738) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 1022439171539320858) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1148555360443678942) (lf 6493992585651732906004) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14832607387) (lf 138547391594616) (lf 8191345279398627213400) (lf 14832607387)) (node (lf 17248526497) (lf 8855401025763917086774) (lf 17248526497) (lf 17248526497)) (node (lf 131407277777063) (lf 140752723509296) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440943) (lf 8117315072439892623382) (lf 3440943) (lf 3440943)))) (node (node (node (lf 139271) (lf 3441021) (lf 8191147090228696973344) (lf 139271)) (node (lf 8486322024707295297670) (lf 1135039058096914544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629901) (lf 1135026961187029070) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 6493974566855176880140) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 1080959575597105159) (lf 1153042461892509732) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 8043600166933097791534) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 1022418280012775438) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 846754799432466446) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 119852807864325) (lf 1153040264211398712) (lf 1677910037)) (node (lf 1107986675685179542) (lf 139651667968076) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6376087639) (lf 137999447212064) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 828743699457835028) (lf 3227913) (lf 3227913))) (node (node (lf 990895282853150860) (lf 963865988372807726) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13624713411) (lf 8855355991966666555450) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1130524465366270012) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 846759197478977558) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 94568603549701) (lf 1153024869437767712) (lf 1187973)) (node (lf 11879653541) (lf 119858310889516) (lf 11879653541) (lf 11879653541)) (node (lf 5302231113) (lf 9372081014206750490710) (lf 5302231113) (lf 5302231113)) (node (lf 141303419363505) (lf 1153024868095590412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731956877) (lf 16107217008) (lf 891803990382592038) (lf 9731956877)) (node (lf 1071953480082833550) (lf 1035923578652573742) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 135804653068487) (lf 1130506870495608852) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 8191345238716696985614) (lf 1024123) (lf 1024123))) (node (node (lf 12416458905) (lf 117656804687958) (lf 1153040264479834172) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 14630715482) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144036915530088606) (lf 1022413883442593828) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178773) (lf 8560172037099036901396) (lf 3178773) (lf 3178773))) (node (node (lf 999886538786652302) (lf 17046945918) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821732469624815622) (lf 981886981401952314) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 17181728830) (lf 893027) (lf 893027)) (node (lf 3293511) (lf 1153042460952985622) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 8560009910810986151962) (lf 90119)) (node (lf 10805829777) (lf 981884784928833590) (lf 10805829777) (lf 10805829777)) (node (lf 1035937878814244998) (lf 102262635266106) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909387) (lf 1022439174357893188) (lf 909387) (lf 909387))) (node (node (lf 1384593) (lf 112160790323276) (lf 999887084515213344) (lf 1384593)) (node (lf 15637881001) (lf 139649520484396) (lf 15637881001) (lf 15637881001)) (node (lf 925775) (lf 9298239996915272777818) (lf 925775) (lf 925775)) (node (lf 9445818464107210014896) (lf 8191237151226128269324) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879587985) (lf 1106040) (lf 1153030367398641702) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 8043744282121173909550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 1022438071625023508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 5682272796012252938260) (lf 2089211) (lf 2089211))) (node (node (lf 1270046982567772170) (lf 117656804851798) (lf 1153049060572987452) (lf 1270046982567772170)) (node (lf 1126003273486450842) (lf 983140) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6376103969) (lf 1022425978070679588) (lf 6376103969) (lf 6376103969)) (node (lf 3326229) (lf 1153040261795479572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3457381) (lf 8560280126788628873242) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1080976071359070284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 9298122895628379537484) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 1130525567025397852) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 139648581034110) (lf 8560289137286418513952) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 94564711514156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 124805308178464) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 6936651389728249266190) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 981886982408585274) (lf 999895880608235568) (lf 14161240211)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1130525562327777302) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529118) (lf 6493974571253223391252) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073868947) (lf 131950455947364) (lf 8191345268403510935620) (lf 120409073868947)) (node (lf 34638576148527) (lf 8855274924974350483510) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 1044959919260631078) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 7305631311597431685142) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3473779) (lf 747685503234785312) (lf 1613957)) (node (lf 100617059377319) (lf 1135026963469008986) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 9372081008709192351820) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 6936642381429482881036) (lf 16175177901) (lf 16175177901))) (node (node (lf 13758505101) (lf 94566053412871) (lf 1153022670682914852) (lf 13758505101)) (node (lf 130303739076749) (lf 11677581358) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482261) (lf 1022439170599796748) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056518695862450) (lf 6936723447322287325198) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118208171548823) (lf 112159246549068) (lf 1153049059767681072) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 12483231802) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369933) (lf 1022407286104293408) (lf 8389369933) (lf 8389369933)) (node (lf 141304291885296) (lf 6789149498030877360148) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14832377997) (lf 837764099294576684) (lf 1153043565162250332) (lf 14832377997)) (node (lf 103366442483872) (lf 9298140897932261146678) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870068535266394278) (lf 1022435875017654328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 7231916392896497319958) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204817) (lf 3383707) (lf 7969822190140798730272) (lf 204817)) (node (lf 7046766631) (lf 6715398563727063498796) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 1080990361923141710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 8560009903114404757516) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 12483338298) (lf 8117360117232259432486) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 9371765740242601426990) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 1022435872199081998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 999877188910563342) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 126452897726542) (lf 1153049060304551992) (lf 3825410069)) (node (lf 1405154423445192728) (lf 16107044942) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8523604047) (lf 1022435873407041568) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 7969840197942238478356) (lf 3195149) (lf 3195149))) (node (node (lf 122606352326807) (lf 12215107638) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953832472922519257092) (lf 1080966172667134010) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642281) (lf 140754334220348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 140747555192854) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 6789194537325686030362) (lf 155659)) (node (lf 2617548835) (lf 1135007172259708982) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1035930176930496570) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1022435875957178438) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 10604306510) (lf 8117450185926272122912) (lf 1646761)) (node (lf 3959791659) (lf 837764093925867564) (lf 3959791659) (lf 3959791659)) (node (lf 925769) (lf 1080990361923141732) (lf 925769) (lf 925769)) (node (lf 1153054011597586608) (lf 1153042460281896972) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1812111379) (lf 17046741118) (lf 1153043561538371622) (lf 1812111379)) (node (lf 97318524526761) (lf 9371927869829187059758) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777753) (lf 140752723279892) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 6789077440436839301140) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671579283) (lf 119855693725786) (lf 140750776483902) (lf 10671579283)) (node (lf 1548349) (lf 15436021862) (lf 1548349) (lf 1548349)) (node (lf 761945) (lf 1130525563267301412) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 1153043560330412052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3457383) (lf 6125057710773940551712) (lf 1597579)) (node (lf 92370051022980) (lf 119857371365454) (lf 92370051022980) (lf 92370051022980)) (node (lf 15638143177) (lf 9298140910026889052236) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1044959923018727518) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 837764097616855084) (lf 8560036937906308562980) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 1135001672419491884) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832836819) (lf 1022405085738827788) (lf 14832836819) (lf 14832836819)) (node (lf 2007251) (lf 1153003977508569102) (lf 2007251) (lf 2007251))) (node (node (lf 151734215417860) (lf 1035930175722176519) (lf 8117450194722365145136) (lf 151734215417860)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 1022420479841370138) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457101795695841518534718) (lf 7231844334202947633172) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684894363) (lf 1080990363466727526) (lf 8560262136579375169606) (lf 12684894363)) (node (lf 1432213954964701230) (lf 9371864823832450269238) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 57731273252903) (lf 124806381420592) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 8560009908611962896406) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3424633) (lf 8560036935707285307424) (lf 319495)) (node (lf 127005338427555) (lf 10604183652) (lf 127005338427555) (lf 127005338427555)) (node (lf 6241755149) (lf 1080981565829988430) (lf 6241755149) (lf 6241755149)) (node (lf 1135039063399170220) (lf 5903633720499123699724) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 43433863553039) (lf 1144008871808172039) (lf 990882084149510180) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 126455514972206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098999269854691476) (lf 140754333827084) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566565) (lf 1153012773601722382) (lf 8389566565) (lf 8389566565))) (node (node (lf 118209782210711) (lf 112159112495180) (lf 891813885987242040) (lf 118209782210711)) (node (lf 135802102669463) (lf 117661435084876) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853197) (lf 1022413883174158368) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 1153012774004375572) (lf 3416479) (lf 3416479))) (node (node (lf 14832607381) (lf 1135001674701570092) (lf 14832607381) (lf 14832607381)) (node (lf 140749837828256) (lf 9298239977124063477814) (lf 140749837828256) (lf 140749837828256)) (node (lf 62129454243941) (lf 1044959920468590648) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211577) (lf 1153018271696814102) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598041) (lf 3506559) (lf 1153022670414479392) (lf 598041)) (node (lf 3825606697) (lf 9297942734051098345516) (lf 3825606697) (lf 3825606697)) (node (lf 5302214671) (lf 138546787582030) (lf 5302214671) (lf 5302214671)) (node (lf 16040911023) (lf 1153011673955860492) (lf 16040911023) (lf 16040911023))) (node (node (lf 139279) (lf 14630821978) (lf 7231952430489609371686) (lf 139279)) (node (lf 131403519221903) (lf 9297996778346138517550) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 140754333843470) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 1153029266276384782) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 8926462030) (lf 140750105329724) (lf 5973155865)) (node (lf 12416639145) (lf 131955757547606) (lf 12416639145) (lf 12416639145)) (node (lf 69825364418639) (lf 1022439171941974048) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 891794094777942036) (lf 3326221) (lf 3326221))) (node (node (lf 122606218076303) (lf 14362591318) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758931139) (lf 8043744288718243676218) (lf 13758931139) (lf 13758931139)) (node (lf 131957033582792) (lf 124809065988158) (lf 131957033582792) (lf 131957033582792)) (node (lf 3227973) (lf 1153029266813255702) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 8191201130125690634266) (lf 548883)) (node (lf 12013838499) (lf 1080966175754420282) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 1135009369001230394) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1044959921408114758) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 126454441500774) (lf 1153030366995988512) (lf 1812045835)) (node (lf 11611234467) (lf 9297996777246626889772) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 138546787582052) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 666610814337318926) (lf 958515) (lf 958515))) (node (node (lf 3422740499) (lf 981884783385329718) (lf 8560118009296671146032) (lf 3422740499)) (node (lf 11879702673) (lf 1144009971320258606) (lf 11879702673) (lf 11879702673)) (node (lf 14564384969) (lf 1022408384944848918) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050138345532) (lf 8117243013746342936596) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550627475) (lf 119855693889626) (lf 140751984590910) (lf 12550627475)) (node (lf 1548475) (lf 138554572243056) (lf 1548475) (lf 1548475)) (node (lf 1585318752055656480) (lf 1022418281623388198) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3195163) (lf 8559982887014198624278) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 738678303980027936) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 138549069316174) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107537483) (lf 112158239916108) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 140753059471464) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017446539126980612) (lf 963864887183458348) (lf 8117360116132747804708) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 981879284820557868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832836805) (lf 1022413881831981068) (lf 14832836805) (lf 14832836805)) (node (lf 2023635) (lf 6936696425724523053070) (lf 2023635) (lf 2023635))) (node (node (lf 1253525) (lf 1135009369000722437) (lf 1153030368069730352) (lf 1253525)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1022425977399590938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118619886) (lf 8191075026037589147668) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14832328853) (lf 1135039056419192944) (lf 8560289158177139441734) (lf 14832328853)) (node (lf 17248526521) (lf 1080963973643878454) (lf 17248526521) (lf 17248526521)) (node (lf 108203214755541699262988326) (lf 1130525564072607792) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522861) (lf 8191093041535610290198) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3375485) (lf 7231916398394055458848) (lf 1368199)) (node (lf 8486285992611741450374) (lf 126454441377894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793849485) (lf 1035947767908483150) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 8559964867118130970636) (lf 7584211023) (lf 7584211023))) (node (node (lf 87420906365067) (lf 95666571952174) (lf 8560172045895129923620) (lf 87420906365067)) (node (lf 1433647) (lf 139649654702126) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1022407284896333838) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1153018271159943182) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551489900678) (lf 1144026464598868044) (lf 8117450199120411656248) (lf 7896026205551489900678)) (node (lf 1107986675685277862) (lf 131955086458956) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2072797) (lf 1022420480244023328) (lf 2072797) (lf 2072797)) (node (lf 3383707) (lf 8117360107336654782484) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853200020) (lf 837765198806204462) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5570601027) (lf 9372080996614564446262) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243913) (lf 1022425979681292348) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 8191183113528157863958) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 126452897726469) (lf 8117414157129253093408) (lf 1253511)) (node (lf 11879653543) (lf 112161729380396) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 9371927891819419615318) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161841) (lf 1153018271025725452) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288604689) (lf 15436128358) (lf 8191201136722760400934) (lf 3288604689)) (node (lf 1071953480082866342) (lf 8855355985369596788782) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311441649815) (lf 1022413882368851988) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 1153030365788028942) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877015) (lf 139646433083397) (lf 1153030368875036732) (lf 14563877015)) (node (lf 34638710399003) (lf 14630551642) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579551) (lf 140752723378208) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260687) (lf 140747420975124) (lf 3260687) (lf 3260687))) (node (node (lf 999887088878043286) (lf 16107421808) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 56630687948871) (lf 9371909862027747311674) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110232232) (lf 127550328954942) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162439) (lf 1153040261929697302) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 999883785980330010) (lf 1204357)) (node (lf 8338730055520019054755) (lf 112160789872716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 729161) (lf 112156897558604) (lf 729161) (lf 729161)) (node (lf 1958091) (lf 1130525566756962392) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 10604306552) (lf 1153040262600785952) (lf 10403029131)) (node (lf 12550791339) (lf 918828888695078956) (lf 12550791339) (lf 12550791339)) (node (lf 1794259) (lf 1135033558257041510) (lf 1794259) (lf 1794259)) (node (lf 974899) (lf 1153002877996924942) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1135007170716205110) (lf 8560136023695180660784) (lf 10403111059)) (node (lf 16174686381) (lf 9298239972726016966702) (lf 16174686381) (lf 16174686381)) (node (lf 52233044189211) (lf 1022425977131155478) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445872513900345000124) (lf 8559982885914686996500) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 1144034161180262490) (lf 140753058463806) (lf 14698373275)) (node (lf 1548461) (lf 139654889193596) (lf 1548461) (lf 1548461)) (node (lf 1892579) (lf 1022425978204897318) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 6493974572352735019030) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3457393) (lf 8560027928508030550048) (lf 565253)) (node (lf 88859811120685952419553286) (lf 1080981568917209174) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980235) (lf 9298194953222417596492) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 5903624713299868942348) (lf 8389500973) (lf 8389500973))) (node (node (lf 11610988683) (lf 1035922479140667399) (lf 6936804524210208047140) (lf 11610988683)) (node (lf 103915728511141) (lf 9298239971626505338924) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564237461) (lf 1022424876948422668) (lf 14564237461) (lf 14564237461)) (node (lf 2056371) (lf 8191075022739054264334) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546404981246148614) (lf 112159112151116) (lf 8560280138883256778800) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 1130525562596212762) (lf 1810525) (lf 1810525)) (node (lf 141304359002353) (lf 6789140490831622602772) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10805747853) (lf 138547525812344) (lf 8560280160873489334360) (lf 10805747853)) (node (lf 12416589985) (lf 9298122883533751631926) (lf 12416589985) (lf 12416589985)) (node (lf 128108608413863) (lf 140754334122032) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 8191102048734865047574) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204807) (lf 3473789) (lf 8560081971703559094304) (lf 204807)) (node (lf 1384489) (lf 1144046257351671920) (lf 1384489) (lf 1384489)) (node (lf 1062970472097464516) (lf 1144034160575987790) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927727) (lf 6789122472035066576908) (lf 7449927727) (lf 7449927727))) (node (node (lf 711647915559436422) (lf 1080959577141149742) (lf 8560289139485441769508) (lf 711647915559436422)) (node (lf 34637770711055) (lf 8486322024702932336686) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232641372183) (lf 1022420479036063758) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 8191201123528620867598) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 119855693643854) (lf 8191345261806441168952) (lf 2214797335)) (node (lf 1107986125593821334) (lf 14362001486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087631) (lf 1022424878290599968) (lf 6376087631) (lf 6376087631)) (node (lf 3260681) (lf 7969822183543728963604) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615255) (lf 1080959578684653614) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624729795) (lf 963872580610670650) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 1022439173821022268) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522875) (lf 8191201127926667378710) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 94568604278828) (lf 882793492458749984) (lf 1253509)) (node (lf 12416524453) (lf 11543543852) (lf 12416524453) (lf 12416524453)) (node (lf 647245) (lf 119854821310554) (lf 647245) (lf 647245)) (node (lf 132507057856689) (lf 990868890009976844) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715087) (lf 16107044871) (lf 990883183661137958) (lf 10805715087)) (node (lf 1071952929991475342) (lf 1080959575597367342) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976533143) (lf 124804502372372) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 1153042460416114702) (lf 1040507) (lf 1040507))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 8191345264005464424508) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 138553095848026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139652943790238) (lf 1022418281489170468) (lf 139652943790238) (lf 139652943790238)) (node (lf 3195157) (lf 8191246162823429537812) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 837769596852715574) (lf 1318945) (lf 1318945)) (node (lf 118210990497987) (lf 9298140900131284402234) (lf 118210990497987) (lf 118210990497987)) (node (lf 893003) (lf 17181925438) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 8560289131788860375062) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 1153009475872096282) (lf 155655)) (node (lf 1319065) (lf 1035927980457377846) (lf 1319065) (lf 1319065)) (node (lf 8486466154191170060422) (lf 1135009369001066554) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 1130525565414785092) (lf 909355) (lf 909355))) (node (node (lf 1646737) (lf 112160790339660) (lf 1044923081460006944) (lf 1646737)) (node (lf 8560118009301034123428) (lf 6863008545114027376684) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 647185) (lf 1135026961187274842) (lf 647185) (lf 647185)) (node (lf 1085498367919587504) (lf 1153029266142167052) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 792721505079378060) (lf 16912523388) (lf 8191327237512327004198) (lf 792721505079378060)) (node (lf 91882494582086001678942224) (lf 9371909855430677545006) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 1022439171136667668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 5903633724897170210836) (lf 2056411) (lf 2056411))) (node (node (lf 1270064574753816586) (lf 1135024762768031830) (lf 140750642249790) (lf 1270064574753816586)) (node (lf 1126003273486385306) (lf 16912449636) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778329) (lf 1022435873675477028) (lf 778329) (lf 778329)) (node (lf 3162391) (lf 8191345242015231868948) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3359079) (lf 1153042461221421082) (lf 1597575)) (node (lf 10773348921001831055364) (lf 112160790216780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012103) (lf 8486484170782192386124) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 1044959922884509788) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 11543814188) (lf 1153043561135718432) (lf 13624270987)) (node (lf 1417261) (lf 1035922479140945964) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1022398488668962828) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7305586271203111387150) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 102263507681338) (lf 1044931877553029168) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 1044959918186889238) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529086) (lf 6789122476433113088020) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8043618172539877081226) (lf 8926462052) (lf 1153042464039993412) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 837769594302578742) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 140752723427366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 7969714098252183502870) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3252619) (lf 7305658338692754096160) (lf 1105927)) (node (lf 127005338443943) (lf 1144034162723766362) (lf 127005338443943) (lf 127005338443943)) (node (lf 5167996941) (lf 981902372551442510) (lf 5167996941) (lf 5167996941)) (node (lf 16980484301) (lf 7231790286609372577804) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758734477) (lf 1135001672419213317) (lf 846766894060372004) (lf 13758734477)) (node (lf 130304812884109) (lf 117659421818926) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443285653) (lf 1130525561656688652) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 747675607630135310) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 1035940073541779532) (lf 8117414170323392626744) (lf 100615985488019)) (node (lf 101717107957927) (lf 138550948364346) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 1130493677161185312) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 747678906165018644) (lf 3162371) (lf 3162371))) (node (node (lf 14832607393) (lf 981879287370694700) (lf 1153049062720471132) (lf 14832607393)) (node (lf 140750106329264) (lf 1144014369366769718) (lf 140750106329264) (lf 140750106329264)) (node (lf 8781695141208057757862) (lf 1022438074040942648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 7305703369191469744150) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3408255) (lf 8117396142730743578656) (lf 335889)) (node (lf 3288670245) (lf 6862972516317008347180) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472097415308) (lf 126451891093582) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114734831) (lf 1153009474932572172) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 13691297868) (lf 8191147093527231856678) (lf 1140973581)) (node (lf 97318524510375) (lf 837765193437495342) (lf 97318524510375) (lf 97318524510375)) (node (lf 122610110882003) (lf 1022438071222370318) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 140747018321934) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 131950321729614) (lf 990895278289043516) (lf 5972893717)) (node (lf 1405189058262908968) (lf 983118) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 52232909938767) (lf 1130522264463933472) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 8191201126827155750932) (lf 3244301) (lf 3244301))) (node (node (lf 122606352326799) (lf 12483543098) (lf 122606352326799) (lf 122606352326799)) (node (lf 97926681079912863791333380) (lf 102262635085882) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 124807723647038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 8117450180428713984022) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 8560081968405024210970) (lf 286731)) (node (lf 3422855203) (lf 1144014371514466358) (lf 3422855203) (lf 3422855203)) (node (lf 4899528773) (lf 9298194943326812946490) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022438074980466758) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 119857371734106) (lf 8191237162221244547104) (lf 7379454317793767374980)) (node (lf 3154468899) (lf 8043618180232095678508) (lf 3154468899) (lf 3154468899)) (node (lf 925713) (lf 126451891093604) (lf 925713) (lf 925713)) (node (lf 974965) (lf 1153043559793541132) (lf 974965) (lf 974965))) (node (node (lf 3422724115) (lf 17046683655) (lf 1153049059096592422) (lf 3422724115)) (node (lf 11879702701) (lf 1035923578652753966) (lf 11879702701) (lf 11879702701)) (node (lf 8120901719) (lf 140754333892628) (lf 8120901719) (lf 8120901719)) (node (lf 14020088513050675347548) (lf 675621312126959636) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579275) (lf 1035947770123173978) (lf 990910671452045374) (lf 10671579275)) (node (lf 68723570860077) (lf 138553901154406) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241853473) (lf 1044959919126413348) (lf 6241853473) (lf 6241853473)) (node (lf 3293463) (lf 1153049057888632852) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3178857) (lf 6493992592248802672672) (lf 1335443)) (node (lf 94569074278532) (lf 126454441230414) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296258756) (lf 9371927886321861476428) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194661) (lf 1130531064717836382) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 918828890909671468) (lf 1153012775078117412) (lf 1155085)) (node (lf 33538393350157) (lf 8043744281021662281772) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564352197) (lf 1130491476795719692) (lf 14564352197) (lf 14564352197)) (node (lf 2007219) (lf 1153006176531857422) (lf 2007219) (lf 2007219))) (node (node (lf 10268876947) (lf 1080966172666970119) (lf 8560172052492199690288) (lf 10268876947)) (node (lf 12550824099) (lf 12214632502) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 1130506870898262042) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358953183) (lf 7305631310497920057364) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14832378011) (lf 1135033558861054054) (lf 8191345269503022563398) (lf 14832378011)) (node (lf 1432213954964668462) (lf 963870381587415094) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 108203214782563847118798918) (lf 1022424879364341808) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 1153009475603660822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3449251) (lf 1153012774809681952) (lf 581639)) (node (lf 127005875298467) (lf 138549069316196) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458639373) (lf 1135024762163740750) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 6493929530858903093260) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 11678031918) (lf 1044925280483262500) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 131953073193006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098997070428668052) (lf 1022398488803180558) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2072821) (lf 792711603903922190) (lf 2072821) (lf 2072821))) (node (node (lf 6715326495144419672198) (lf 112159246712908) (lf 990893079265787960) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 119860458373196) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1130500274231050272) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 6789194534027151147028) (lf 3449251) (lf 3449251))) (node (node (lf 14832607373) (lf 1144008873956327468) (lf 14832607373) (lf 14832607373)) (node (lf 1153024871049330848) (lf 9372026953419035902006) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 66527500755045) (lf 140752723574840) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 7305739397988488773654) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598057) (lf 3539327) (lf 846764695037116448) (lf 598057)) (node (lf 7046832169) (lf 9371729710346070769708) (lf 7046832169) (lf 7046832169)) (node (lf 6375989319) (lf 139646433427534) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 8191102043237306908684) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 1089636) (lf 8117396146029278461990) (lf 2214731789)) (node (lf 96218744414351) (lf 9371783754641110941742) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653084887) (lf 1022405086275698708) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781943) (lf 8117459183229922230286) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 9060679758) (lf 8117450201319434911804) (lf 10268893333)) (node (lf 12416639129) (lf 14362280022) (lf 12416639129) (lf 12416639129)) (node (lf 140202699612375) (lf 1130525562998865952) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162383) (lf 990873288056487956) (lf 3162383) (lf 3162383))) (node (node (lf 122606218043535) (lf 14631026778) (lf 122606218043535) (lf 122606218043535)) (node (lf 13758963909) (lf 8486466146488078221370) (lf 13758963909) (lf 13758963909)) (node (lf 131957033582760) (lf 138003205521470) (lf 131957033582760) (lf 131957033582760)) (node (lf 3260741) (lf 8191246163922941165590) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 1153024869035114522) (lf 548899)) (node (lf 11476983971) (lf 102265185566778) (lf 11476983971) (lf 11476983971)) (node (lf 598085) (lf 1144016568390189114) (lf 598085) (lf 598085)) (node (lf 1941675) (lf 140752723689542) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 131951999623280) (lf 8117540257918819696672) (lf 1812062219)) (node (lf 12550774955) (lf 9371783753541599313964) (lf 12550774955) (lf 12550774955)) (node (lf 6107586627) (lf 139646433427556) (lf 6107586627) (lf 6107586627)) (node (lf 1007735) (lf 7231790287708884205582) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 100064484425782) (lf 1153022671488221232) (lf 10134659219)) (node (lf 16174686383) (lf 8855473078959908634670) (lf 16174686383) (lf 16174686383)) (node (lf 14564384921) (lf 1022418280549646358) (lf 14564384921) (lf 14564384921)) (node (lf 114852565098911132447113276) (lf 8559964871516177481748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111123) (lf 119855828107354) (lf 999920069864292414) (lf 14698111123)) (node (lf 16980091067) (lf 139654083887216) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 1022420480646676518) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 1153006177068728342) (lf 3244315) (lf 3244315)))) (node (node (node (lf 106501) (lf 3285391) (lf 7231862355198526914592) (lf 106501)) (node (lf 88858040197222780681601030) (lf 139648580960334) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 1135019264605716556) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 5903597691702104670220) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270128132100) (lf 981879285692973100) (lf 8191147092427720228900) (lf 9887797121270128132100)) (node (lf 90673421238059478307651596) (lf 9298140892434703007788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16443482329) (lf 1022418279878557708) (lf 16443482329) (lf 16443482329)) (node (lf 2023603) (lf 720654009865863182) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1135009369000722439) (lf 8117540266714912718896) (lf 1237015)) (node (lf 31339772796951) (lf 139650191573046) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 1022435873004388378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153061709118619870) (lf 8560009907512451268628) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12684845197) (lf 1144046255204073479) (lf 1153043563685855302) (lf 12684845197)) (node (lf 12685025441) (lf 100063611830326) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563297027211302) (lf 1044959919931719728) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359023) (lf 1153011674626949142) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1630343) (lf 3391869) (lf 7969786161343779700768) (lf 1630343)) (node (lf 8486322021408760414342) (lf 1135033560538775654) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121509793800333) (lf 1080983764853276750) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 1153003977374351372) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 981880385204600878) (lf 1153030367264423972) (lf 96217938927759)) (node (lf 34637904994343) (lf 819750794927980590) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232775721031) (lf 1022408384407977998) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 8560117990604973473806) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026205551422750854) (lf 117656670355534) (lf 1153030368606601272) (lf 7896026205551422750854)) (node (lf 1107986675685277846) (lf 13691191372) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980353229) (lf 1130506871300915232) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 8560081965106489327636) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853200012) (lf 918829992099020846) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5033746499) (lf 918836583800078394) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243881) (lf 1022435875286089788) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 8560117995003019984918) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 131950455947269) (lf 8191201133424225517600) (lf 1384583)) (node (lf 12416524455) (lf 11543363628) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 9298194958719975735382) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 1153022669072302092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 270353) (lf 15436144742) (lf 8560136018197622521894) (lf 270353)) (node (lf 8781442908838841073806) (lf 9298077843139431333934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 1022418280415428628) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 8191327224318187470862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 139647037456462) (lf 8117540273311982485564) (lf 12416393365)) (node (lf 34638576050203) (lf 126458467762266) (lf 34638576050203) (lf 34638576050203)) (node (lf 139652943790294) (lf 140754333990944) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293455) (lf 7305793440084505690132) (lf 3293455) (lf 3293455))) (node (node (lf 999887088878043278) (lf 1294456) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 98530627489893313900199942) (lf 981886980059775034) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033337000) (lf 127558583386174) (lf 131957033337000) (lf 131957033337000)) (node (lf 3211591) (lf 8191345243114743496726) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1044919782925123610) (lf 1335429)) (node (lf 1351717) (lf 981896879556739148) (lf 1351717) (lf 1351717)) (node (lf 860233) (lf 1035940071326990412) (lf 860233) (lf 860233)) (node (lf 1958059) (lf 1044959922616074328) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 138549069389948) (lf 8191345248612301635616) (lf 11476770955)) (node (lf 11745452171) (lf 8855355984270085161004) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 1144040757646000230) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 5903633721598635327502) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1144014369970962486) (lf 1153024870511509552) (lf 12013723795)) (node (lf 16174686377) (lf 1135002771931463726) (lf 16174686377) (lf 16174686377)) (node (lf 51133398278171) (lf 1022435872735952918) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513899808129212) (lf 1153006176934510612) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102815008776339) (lf 126452897726564) (lf 8191246189211708604484) (lf 102815008776339)) (node (lf 16980091053) (lf 837769591484006454) (lf 16980091053) (lf 16980091053)) (node (lf 1859779) (lf 1022435873809694758) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 6789122477532624715798) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3482023) (lf 6494001599448057430048) (lf 1155205)) (node (lf 96218610196643) (lf 1144031963700510806) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698504387) (lf 9298239989218691383372) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 6051198665889813790732) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 1035922481355735084) (lf 828752495550857252) (lf 13758472331)) (node (lf 97318390243469) (lf 100067235512366) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443449493) (lf 1022425976460066828) (lf 16443449493) (lf 16443449493)) (node (lf 1859795) (lf 8560009904213916385294) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238889312262) (lf 112159246368844) (lf 1153042462697816112) (lf 10256777044238889312262)) (node (lf 34638307581975) (lf 119859250413626) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 1044959918455324698) (lf 6241869901) (lf 6241869901)) (node (lf 17249067261) (lf 7231862348601457147924) (lf 17249067261) (lf 17249067261))) (node (node (lf 12684894357) (lf 139647037456504) (lf 1153042465382170712) (lf 12684894357)) (node (lf 17248493745) (lf 981884781036519478) (lf 17248493745) (lf 17248493745)) (node (lf 131407143297191) (lf 1022420481854636088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178801) (lf 8560036930209727168534) (lf 3178801) (lf 3178801)))) (node (node (node (lf 335879) (lf 3506557) (lf 1153018272367902752) (lf 335879)) (node (lf 2751782949) (lf 138549069316216) (lf 2751782949) (lf 2751782949)) (node (lf 990904631520952460) (lf 126450683117646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735119) (lf 7231844329804901122060) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 1144009971790233646) (lf 1153043561404153892) (lf 783705509597364358)) (node (lf 91277957943850287122169894) (lf 8855256906177794457646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 124804099719182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 1153024868229808142) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 119855827861582) (lf 8560280143281303289912) (lf 3825410071)) (node (lf 1515577) (lf 14630469710) (lf 1515577) (lf 1515577)) (node (lf 8523604059) (lf 1130511269347491872) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 8560117993903508357140) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615247) (lf 95668115800110) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161600707) (lf 981886979388588090) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 1130525564877914172) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309885) (lf 1153024868766679062) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1384581) (lf 94568604295212) (lf 891800691847708704) (lf 1384581)) (node (lf 15637749925) (lf 131952938975276) (lf 15637749925) (lf 15637749925)) (node (lf 7583948877) (lf 1135026961187111002) (lf 7583948877) (lf 7583948877)) (node (lf 141303419347121) (lf 999876089398935564) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879456911) (lf 983045) (lf 1044926379994890278) (lf 11879456911)) (node (lf 1450033) (lf 95665565319214) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 1022424877485293588) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007707) (lf 8560289127390813863950) (lf 1007707) (lf 1007707))) (node (node (lf 14564139161) (lf 1080981567239487574) (lf 1153042463503122492) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 139652607492186) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139652943757470) (lf 1022420480512458788) (lf 139652943757470) (lf 139652943757470)) (node (lf 3227925) (lf 8560181044298291658772) (lf 3227925) (lf 3227925))) (node (node (lf 158331889188880) (lf 918834390145531958) (lf 158331889188880) (lf 158331889188880)) (node (lf 127008023060679) (lf 9371927876426256826426) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 1022425980218163268) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 1153043560464629782) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286727) (lf 3424599) (lf 6789140494130157486106) (lf 286727)) (node (lf 1319057) (lf 1080963976731164726) (lf 1319057) (lf 1319057)) (node (lf 1035945575462789254) (lf 1144016568390025274) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811083) (lf 1044959921273897028) (lf 811083) (lf 811083))) (node (node (lf 1384601) (lf 10603839493) (lf 140748226281504) (lf 1384601)) (node (lf 1400875) (lf 8043600165833586163756) (lf 1400875) (lf 1400875)) (node (lf 7583948817) (lf 1144034160576233562) (lf 7583948817) (lf 7583948817)) (node (lf 1153054011731837104) (lf 1153040261258608652) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1204243) (lf 16912539772) (lf 1153040263003439142) (lf 1204243)) (node (lf 11216124826914795094032) (lf 8855419035764380090414) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 1130525562193559572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 6124994653782087483412) (lf 2056379) (lf 2056379))) (node (node (lf 1270064576834265106) (lf 1135024762902249558) (lf 999907975236206654) (lf 1270064576834265106)) (node (lf 9224218816401005428890) (lf 17046683748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376071201) (lf 1022438072698765348) (lf 6376071201) (lf 6376071201)) (node (lf 3211543) (lf 8560280123490093989908) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3408231) (lf 1153043560733065242) (lf 1204363)) (node (lf 10773348923201055662084) (lf 1135019266887614540) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 14564270277) (lf 8855419052257054507084) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 140752723869788) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 11543830572) (lf 1153049058693939232) (lf 11476885643)) (node (lf 33538393350181) (lf 1080958476085739564) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569923) (lf 1022399588180606988) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 8191029986742780477454) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 102263641899066) (lf 140749300023344) (lf 1220629)) (node (lf 12550856883) (lf 12214452278) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 1022405086678351898) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902398014) (lf 6936696429023057936404) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805797013) (lf 139647037456484) (lf 8560289157077627813956) (lf 10805797013)) (node (lf 69823216705583) (lf 9297996782744185028662) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1022418282294476848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 8117288050842128351254) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3375481) (lf 7969741125347505913888) (lf 122887)) (node (lf 127005875314855) (lf 126454441230436) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241755205) (lf 117654455763022) (lf 6241755205) (lf 6241755205)) (node (lf 16980484269) (lf 8559955859918876213260) (lf 16980484269) (lf 16980484269))) (node (node (lf 7527046280383705464964) (lf 1135001672419213319) (lf 8191201135623248773156) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 119858445107246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098999269854691524) (lf 1044959917515800588) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389599349) (lf 7305658328797149446158) (lf 8389599349) (lf 8389599349))) (node (node (lf 118208171532435) (lf 1080976068271767559) (lf 8191201146618365050936) (lf 118208171532435)) (node (lf 101717107957911) (lf 139650460008506) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 1022408385615937568) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 8117315071340380995604) (lf 3219847) (lf 3219847))) (node (node (lf 12684796045) (lf 94568604008492) (lf 1153049062854688862) (lf 12684796045)) (node (lf 140750106329248) (lf 1035927977907241014) (lf 140750106329248) (lf 140750106329248)) (node (lf 9076870067985174806694) (lf 1130524465097834552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 8117360108436166410262) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598033) (lf 3441023) (lf 8191183119025716002848) (lf 598033)) (node (lf 3825541157) (lf 783720898397323308) (lf 3825541157) (lf 3825541157)) (node (lf 5302214727) (lf 1135033558256894030) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 7231862344203410636812) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731791) (lf 1089614) (lf 8560081975002093977638) (lf 2214731791)) (node (lf 97318524510351) (lf 8043618181331607306286) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441748167) (lf 1044959917650018318) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 7305793436785970806798) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825475609) (lf 131948912164871) (lf 999902477678002236) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 16912449614) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451415) (lf 1022438072430329888) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 8560136008302017871892) (lf 3260685) (lf 3260685))) (node (node (lf 87421577519247) (lf 13691502668) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940561512800755716) (lf 1135009369000886330) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789404873) (lf 108858295500862) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 8191237156723686408214) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 1153018271965249562) (lf 548875)) (node (lf 11208532131) (lf 102265185222714) (lf 11208532131) (lf 11208532131)) (node (lf 598087) (lf 9371981919621785370682) (lf 598087) (lf 598087)) (node (lf 1941731) (lf 1022439174492110918) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 10604290148) (lf 8560172043696106668064) (lf 1138699)) (node (lf 3959808043) (lf 8486340038001930223660) (lf 3959808043) (lf 3959808043)) (node (lf 12396716463577138528272) (lf 1135033558256894052) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 958563) (lf 1153049057351761932) (lf 958563) (lf 958563))) (node (node (lf 5570207763) (lf 17046757502) (lf 828759092620623920) (lf 5570207763)) (node (lf 132503030849709) (lf 1080959575597547566) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901705) (lf 1022405086409916438) (lf 8120901705) (lf 8120901705)) (node (lf 14020088513050675347516) (lf 7305586274501646270484) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550660251) (lf 1080983766262743130) (lf 999917870841004094) (lf 12550660251)) (node (lf 173726931304492) (lf 139653412798566) (lf 173726931304492) (lf 173726931304492)) (node (lf 761889) (lf 140752723410980) (lf 761889) (lf 761889)) (node (lf 3326231) (lf 6493947550754970746902) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3359083) (lf 6789140497428692369440) (lf 1597587)) (node (lf 94569275629700) (lf 131951999451214) (lf 94569275629700) (lf 94569275629700)) (node (lf 1663051) (lf 1035940071327170636) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 140752723886174) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887652990688889487364) (lf 918828887084204039) (lf 6789194542823244169252) (lf 9887652990688889487364)) (node (lf 59927477755949) (lf 9371909854331165917228) (lf 59927477755949) (lf 59927477755949)) (node (lf 14564352149) (lf 1022407284762116108) (lf 14564352149) (lf 14564352149)) (node (lf 2056439) (lf 6493974567954688507918) (lf 2056439) (lf 2056439))) (node (node (lf 10268876947) (lf 1080966174210916410) (lf 1153029268558086192) (lf 10268876947)) (node (lf 12550824083) (lf 126456051843126) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 124804905025562) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358887647) (lf 7969714097152671875092) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10403094669) (lf 1135033558995271782) (lf 8560280150977884684358) (lf 10403094669)) (node (lf 12685090993) (lf 981884780365332534) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563847118798886) (lf 1022435874480783408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 6493992586751244533782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3187075) (lf 6789194540624220913696) (lf 1171591)) (node (lf 127005875364007) (lf 139648580960356) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939107644646129676) (lf 1144031961552699470) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 6789077436038792790028) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593089371192508422) (lf 819750798753185838) (lf 140748494716964) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 11677925422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269451923604) (lf 1022405085873045518) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 8117360104038119899150) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 1135019264605519877) (lf 1044936275599540280) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 13691027532) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 1022418281220735008) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 792714902438805524) (lf 3482023) (lf 3482023))) (node (node (lf 846764701211852940) (lf 11678236718) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1597507) (lf 1135007169977974838) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 124807186726972) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 7969822184643240591382) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 100064618266629) (lf 7305757417884556427296) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 100067101294636) (lf 7046897705) (lf 7046897705)) (node (lf 5302181903) (lf 1144052852273938510) (lf 5302181903) (lf 5302181903)) (node (lf 1144046262788341934) (lf 8191147079233580695564) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288473613) (lf 819207) (lf 8560118003799113007142) (lf 3288473613)) (node (lf 131403384938639) (lf 918829986730311726) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881943) (lf 1130491477332590612) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 8191246159524894654478) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780631) (lf 138547391594574) (lf 1153029269363392572) (lf 10805780631)) (node (lf 101717040758936) (lf 138552827412566) (lf 101717040758936) (lf 101717040758936)) (node (lf 122610245099679) (lf 1044959918857977888) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211535) (lf 999880487445446676) (lf 3211535) (lf 3211535))) (node (node (lf 720663361889681550) (lf 1294436) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 918844288368394372) (lf 963872582892437562) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110232232) (lf 122052435230782) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293509) (lf 1153030366324899862) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 891797393312825370) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1135009371282964538) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 9372080998813587701818) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1022438076188426328) (lf 1958115) (lf 1958115))) (node (node (lf 2885902347) (lf 131951999451143) (lf 8191327234213792120864) (lf 2885902347)) (node (lf 11611234443) (lf 918828887218683948) (lf 11611234443) (lf 11611234443)) (node (lf 6107586579) (lf 1144052852273938532) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 8191020979543525720078) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1080963975053443126) (lf 8117414165925346115632) (lf 10403094675)) (node (lf 11879686313) (lf 9298194936729743179822) (lf 11879686313) (lf 11879686313)) (node (lf 119311374549144) (lf 1130506870629826582) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345131228) (lf 1153003977911222292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 1135026961791287386) (lf 140752253059134) (lf 12550627467)) (node (lf 12685107373) (lf 16912449656) (lf 12685107373) (lf 12685107373)) (node (lf 843875) (lf 124805710331942) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 6051252714582900473878) (lf 3277083) (lf 3277083)))) (node (node (node (lf 172037) (lf 3375473) (lf 8117306070738196004896) (lf 172037)) (node (lf 88859811084653856798556166) (lf 981902377114878038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 8855473095452583051340) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1152999579327774732) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270329483268) (lf 94566926286892) (lf 8560081973902582349860) (lf 9887797121270329483268)) (node (lf 97318390292621) (lf 9371927868729675431980) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832836757) (lf 1022420478901846028) (lf 14832836757) (lf 14832836757)) (node (lf 2056419) (lf 7305631307199385174030) (lf 2056419) (lf 2056419))) (node (node (lf 10256632912558071889926) (lf 1135009369739460666) (lf 1153040263674527792) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 112162668904506) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224362949183415074970) (lf 1022438072027676698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118554334) (lf 1153009475469443092) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14832328845) (lf 1144046255808168048) (lf 1153049061244076102) (lf 14832328845)) (node (lf 17248526513) (lf 1135007169977630774) (lf 17248526513) (lf 17248526513)) (node (lf 131407277777095) (lf 1044931878828441648) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408175) (lf 7305658333195195957270) (lf 3408175) (lf 3408175)))) (node (node (node (lf 57349) (lf 3416479) (lf 8117360113933724549152) (lf 57349)) (node (lf 8486322024707362447494) (lf 1144040759793533030) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 130305886822541) (lf 119854821228622) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 8191048000041778364428) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 981880385338818606) (lf 8560280132286187012132) (lf 96217938911371)) (node (lf 26941189316623) (lf 7896026214343152943150) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775720983) (lf 1022413881966198798) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 1153022669206519822) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 117656804573262) (lf 8191327247407931654200) (lf 1253401)) (node (lf 9076626847213796245654) (lf 138552156323916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 124805307678752) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1153018271562596372) (lf 3211529) (lf 3211529))) (node (node (lf 990895282450497676) (lf 95668115456046) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13356277955) (lf 8486421110491804434490) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 1022438074309378108) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473723) (lf 1153022669743390742) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 131950321729543) (lf 8560136014899087638560) (lf 1646727)) (node (lf 15637749927) (lf 117659287601196) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644899552838074382) (lf 9372026971011221946454) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363561) (lf 8191201122429109239820) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 401425) (lf 16107044869) (lf 1153024869840420902) (lf 401425)) (node (lf 1071953480082866318) (lf 981880382318821422) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122609976631447) (lf 1022420479438716948) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466033208) (lf 1153040261392826382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877013) (lf 117656670470230) (lf 8191327249606954909756) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610177982622) (lf 1022408385884373028) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326223) (lf 8117450179329202356244) (lf 3326223) (lf 3326223))) (node (node (lf 999887088878010510) (lf 16912728188) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 98531217785703672605851654) (lf 8486484160886587736122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 17180680254) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 8560280124589605617686) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 140747823628314) (lf 1138823)) (node (lf 55528357437477) (lf 112160790052940) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159881) (lf 1080976068271784012) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 140752723837016) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 138549069406332) (lf 8560280130087163756576) (lf 13624254603)) (node (lf 12550758563) (lf 918828890037256236) (lf 12550758563) (lf 12550758563)) (node (lf 1728659) (lf 9372081023002843512934) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 6124994650483552600078) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 918836587625283642) (lf 891809487940730928) (lf 14161207443)) (node (lf 16174686353) (lf 1144009971320422446) (lf 16174686353) (lf 16174686353)) (node (lf 51133398212635) (lf 1022438071759241238) (lf 51133398212635) (lf 51133398212635)) (node (lf 9335178535360133824700) (lf 6051252713483388846100) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 102815008776331) (lf 131950321729636) (lf 8560181070686570725444) (lf 102815008776331)) (node (lf 2072765) (lf 8043618185729653817398) (lf 2072765) (lf 2072765)) (node (lf 1859747) (lf 1022438072832983078) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 720658407912374294) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3391859) (lf 6789149504627947126816) (lf 1220741)) (node (lf 100616656707747) (lf 119857371447386) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698504331) (lf 9372026965513663807564) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 6493920523659648335884) (lf 16980517101) (lf 16980517101))) (node (node (lf 112711552835723) (lf 1080958476085460999) (lf 8117396144929766834212) (lf 112711552835723)) (node (lf 130304007577765) (lf 102266258800686) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443482309) (lf 1022435872064864268) (lf 16443482309) (lf 16443482309)) (node (lf 1859763) (lf 1153009475066789902) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238822162438) (lf 981896878013235276) (lf 8560289146082511536176) (lf 10256777044238822162438)) (node (lf 93696104730989123407855654) (lf 12483067962) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 140752723329050) (lf 8389369947) (lf 8389369947)) (node (lf 17249067249) (lf 8560027921910960783380) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832378005) (lf 1144052852877934716) (lf 1153043564893814872) (lf 14832378005)) (node (lf 17248493729) (lf 8855419040162426601526) (lf 17248493729) (lf 17248493729)) (node (lf 135805189808295) (lf 124806918291512) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211569) (lf 1153012774138593302) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598023) (lf 3539325) (lf 6936804522011184791584) (lf 598023)) (node (lf 3288670247) (lf 1144052854421438588) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 8053882958) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 8117288045344570212364) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206245908614) (lf 1144009971924451374) (lf 1153049058962374692) (lf 783713206245908614)) (node (lf 91277957880799342247591950) (lf 819750797746552878) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 103367511432038939215151126) (lf 1022424877082640398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 891790796243058702) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 8926298190) (lf 1153042463234687032) (lf 5972893719)) (node (lf 66524279136297) (lf 819278) (lf 66524279136297) (lf 66524279136297)) (node (lf 6376054863) (lf 1022425977802244128) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 1153022669609173012) (lf 3326217) (lf 3326217))) (node (node (lf 122606352326811) (lf 1135002774213197870) (lf 122606352326811) (lf 122606352326811)) (node (lf 8338874188302428700867) (lf 102261292908602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 1044959920737026108) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162431) (lf 990874387568115734) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1646725) (lf 1294471) (lf 972865486348337184) (lf 1646725)) (node (lf 12416589993) (lf 11543707692) (lf 12416589993) (lf 12416589993)) (node (lf 647241) (lf 8855473103149164445786) (lf 647241) (lf 647241)) (node (lf 141303419314353) (lf 140746884104204) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805715085) (lf 1089656) (lf 140748628934694) (lf 10805715085)) (node (lf 62125695688749) (lf 1135002771931119662) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 1022425976996937748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 1153043559927758862) (lf 1007675) (lf 1007675))) (node (node (lf 7969822190145161576596) (lf 1080981567373705302) (lf 8560289152679581302844) (lf 7969822190145161576596)) (node (lf 102816351084699) (lf 15435874404) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376104025) (lf 124805576114212) (lf 6376104025) (lf 6376104025)) (node (lf 3277077) (lf 1153030366190682132) (lf 3277077) (lf 3277077))) (node (node (lf 1319071) (lf 100066161967158) (lf 1319071) (lf 1319071)) (node (lf 127008023044291) (lf 1035930175722520634) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 1022435875822960708) (lf 909411) (lf 909411)) (node (lf 3440975) (lf 1153049058022850582) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p34667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c107864d0c3a18641188663049a2e4459883a90e5621a43a787bb24f60b74147927d87022d0a93dc61d0c1a0bf417f914aa4f31b6436e8b8b049a2cc2157c38b0e462de437e80cb041e193430e860d04620e4c5a1828f074e1cac43288690e961d3c3ea88310f760ddc16e869f05fa182c1578a7f07420b2c5cb80c50c722d5293bc39316854986395926105b943163058811107a20ca157c2890dfa0e9c39588650e9620c4305863b073e2e5a155c2890c9a49d45a183a70e562194434874b0e9e20c43dd860b05ba0abc15590c4a4eb187430c8380a4e70c6c164527187360b2292fc0c5059d1c8e3918b8b0cc649765c8918989062d92768c32506ed379e0d089f48e47032c01889030b521c8c36786e10db21b7c5988b9916da12842b68de70dbe2db43708ed11661379e201842324be140a391c5a9019600c44818de70aae1c8c5c886670cca095c5cc8b650ad62db44fa86ef0942052c6f985030846100a391c723172e49748c4926f8d962e0a92ec5970c9a08c44298753104a17928c4c723172e18bc2cb80cb041e19341188b830b9616bc4128753103e20dc8c44de797061c8c5cb8de7172218bc2cb80cb041e193411885cb0d9616bc4128753103e20dc42991898b4a18bc37c864d0c3a1834387867507160a9c17e914b859229fa6f3c723172e1be42d485970196085c32682311206199c3328acf04ae2e645b28de70e56219c3a688290b6a0fc48a547238b2e032c10b864d04621c8c2d78b830b962e442cb82310c9a032c10b87230b6a0fc42d489030cce095c5b2914b87e62db4768c9f51be71284377856f029614226f3c61d0c32379a391c8290e9a219c3914de7874e27d45a181a107111c8e326861b0c32185c306849b0d9a151c36185ed0e2e1cb42ab8b990b331bec39140cb8b32032c3368b990cce2e443358b8b046220b636c86fb0b2e193439188670e9a20a42f2c5af0b73172c5c14599819619b45cc83678ac62d92065c9030f9e094c2de86ed0cd22d945cc80cb06ce155c2b4856b16f22db4250850886cf19a45cc8b650cc62e442de85b90b522b3c118836713ea187430c8599074e2d0c193926c8b331bec3268df724ba19345b686fb12020b8c16e830124e6179439488650e9620c430585950b31179621a847316f215bc8c345998b3237cc6f384130bca0fe43f9882c9bef187430c828f05122d0c53f832707220e021b3c66917321b6c37d864d04620d9c191832716860a3c1d392630e56032443289f50e961f541be81811bdf07fc0f743678dda0d544fa866917321b6c37d8b650cc62e44326926f0e5621943a587d5101a20c49388b43051e498c064927308d6182c34f837d030237dc1df81ee819719a45cc86fb16ca198c5c885bd0b722b3c199864d0462240447e813506920d3492f8b6d0db615ac76880cb13ea49bc395886510ce21a43a5874d0e9e1f544068831100e1eec9388b43051e0b7417e83011bde49cc30584732312452c271841f02d60d9a939c62d170537be34f8def06ee078c1c583c2a4e32d943348b990ad61bec30e8619071206840c08b79092610d4295526f8c3a18641d38b4324db063c1c4526b901649a643188529da3193430e861924c62d0c1c4838124ca27d40f481e71da20edc77f5267907a1eea932c2ff072229fa931c6fb051e0e9c171872b24c31eec41e8868a4bf052c4fa525d8f761d3c43487288f9f0944335825486cf0d9c03787cf24b720d43ad525986561b0c08f8354a4af0f5c20152558086027c22880c6a4a70104138820f045549463bd924f90a21e6a0c4c4a10a65061e0c4800b030d493607681fc80c301940308093015d492e0a686ef029d473637691cca4931ad436084fea48f139427686c2a48b4914827826f20b54916135826d20d1490e01f8175011949062dd8425244548fe2cd85bd0c5148d602a9234a47b014c148829304a548ee1398271059148e620e8415211d42262078415211148de2078d5ea46b0f6c20052338e0e0a54314523182fa10ac9164001801e00041f1502ba056412c12e903aa057098c134902aa45f097c136904aa447014c911502d84da09a4816522d80a609d4046522b84d60d8a914c1af036a3c9a913c4390c51486e132800d00020a9c110921b0605489642887bea44709540188404a4430154212808ca43f19cc853521d87760efc893521b8f7e486642887a2a42b014c90a521784e2014c1078254a42b095400e808ca427014c13982568fe7213c3f952118cda1cca907c4a10e0a14e421e8402a41b218c3e9520b8df60c9436e837d23e61c92904c74b10c9481e3608538a40b0a7c15091cfa39e14e2901c70724030a541c88384a3db1c048f651ff87060e1435686150e3d47f63c488450ee147ee37786c2a3f3126c29b51f78df6197421a87230d3214928fac64523a947ce43291f190ae1f528f7c5530e2d47b62a9871ea3d71c1c8f4c3930701479e37d880b101a1d4c3a5885310ca1c342fb8722a3cb0a541c251e18df61c9c432874b101a10cc31e91e10d3a14928f1c4a10a71478637d865f05121c948efc60b10ca477642b8830a3b71b1c31c870ea3b30c941bd51d790c621828eac6cd0e3d474e29b86c1070d474629b91cf894e12a401951cd8b3619ac12785c6a3970f6c20451c98dd21ce22f6c5470a6117ae2f5808b0bd9) (ReplayFast.packedGroup 6 0x1b9c2ab87070e72186c5b291df0ab62de28efc70703421c8a8a5c6ef02960d6a0d1c1a313e9141e0cd8b7883471c1c0d1926c8a03141c3598500a27f197c37d86dd07521c920d1c32d0556068c88fc2af16f10aae3838b65055627d2887c84d10cd16d62cb85b4834710f421f86270e0e240c47f81a300660cbc1c450db8b36167c1294df7a3be1662413c753105e182a120c60b10a6218c41740bf96f246245c88707017e240c6fb8393048229fc14a86432476494c31482c90b36167c187825284830e4c2b484350cba46245c886fb0e0e02fc88790db172e18fc314859b0d521afc5c58241070e1b640c08826a21f0e4c8c48b910e0e185486d8b970e821b3438c48138ea2204a86dc63b217b14fc6db4df796f2189c6fb821723d53b363838380848314ec38382409bef184c3838df716aa42c45cb86cd1d9a14ec1204ecd9bee2d548588b970df615a421a86271d9a14a40c086270e0e0e641c250b18c7215046db4ecd8ad2197437d8707101620343a9874b10a621942cc86dd16620c9c1c0838b07220e5453f8b970c7a15043894df78c4e240c47f8437065e1c1c0c983889b6f15a437d88fd0e1a214c3a9880b10c247da47ec569086a197437d868d0d2216643fe85249073215c4064831887e20b20d1c0a9034620b621e8032886f10ec21b8032904f14a42cc87fda41220323eac5cb0b5d1f2e93f88668f730c9c1c447b7831e27d23dac6990b311e8e2ce859f006516e63228b970b722e0a3a3c39307091c8e250856f0a711a5636d856b0b31179641e87fc8b731b2c38745b18cea11ce42a885710710d9e193838086cb09bc13490bc85c710cc37d823e84830e5438f423f90ca1d2c40688610ea6214c2a0870d0d221492106c6fb0e49032e377814b06a902fe30c861d017e2e6411f82411686032c56783a916620c9c8f440cb84822d0c06580bf17320d9c326861b0c3208c4122866717162d945c889f505561664433874d10520832155c5570ad215ac5bc8b6d0342478a120c23f017e2e6406583a5074e090211fc60d019609c411f8b9704e61874155863b0c7229fc5aa80c505950b7e9348860855718340658271047e2e5c93780bf17320d9c37c82730c9a187430d86190e4a21843a988530e1e1c341c5853b059229fc1c68b4305561b0429f8b79033614da155c60d0c3218740658271047e2e5c37c926f0c9a02fc5cc83670e4a21843a988530e1e0e2c13982c914fe0e3493e4227886a2d92106c64d0b2e179205fc23f172e032c138827704ea09cc12d808b0106193430e86190c1a08c448186650cda19a45b28b91159e2e2c31780bf166209640148031042e0374201820d044e2d0c3328b910cda2b3c5b2861d0c320e049328ecd223e11d4893872f2245089e37086f9051e0c94113837707160e348a542278b2e1f543eb874b0e9e1edc413883305c611cc2da420d874647a45a140bf841a27d43368acf1bee19945c8862f0cd22e2c5b286f90c9a02fc2dc85970556089a05fc6691716165c3328b910c5e19b45678b650df2193430e860d12060bfc16c8a7f059616e411388270e9620c4305843508622de45aa8571017e03742348efc844f1ba42cb85af0b621b7c1f88b6d029615cc1aa86c10a11083619986691716165c3328b910c5e19b45678b650df2193447e8df708ce2d0c11382ff24f60e2c16f82e30b72453c86683650f961d1c3d18221041a0ddc3ea87d70e961d3c41388330b6211ce239860a85bf18bc37c82de844f1be4892910f21620b742e583650f6e1f2c3a587470faa1e8c1138225071a08341bb4467864e0e4c93a42df8f6a1edc3a9874b10a61f54387869306ed08fe306861d01961c8c065823f05be2e641b3c6d90dba2e2c1238b3085bf08fc34a8b830c6e165432682310cca19b43348b6517222b3c5c5828905fe16e436f8b6d05be1edc3dc874b0e9a20c4414860b08ce16c216fc0cb0cca2e443348b8b0b7219b45678b6504ee09cc326823105be27d42b98471227d08fe0658277170618dc2ca82730c9a08c411f8b990cca19b43348b6517222b3c5c5828905fe16e46db85af0557209c414874b0e9a20c43dc860b08d60b7a11fc367047d09065678243166108fe37d80cb170618dc2ca864d046208fc5988243048e2b3c5c5828904822d0c1d392630e562194433874b0e9a20c4414860b0b6a11cc5b24241864e49e211fc0cb04e209dc13a82730c3a1864199823f07520e9456789f5168609143338395070a2e2c5c883c30b72077c8bf913f054e436a11fc6fb01962e0c2ca864d04621cac43388690e9a1d3c41487bb047e2b3c1228667171617945c8423f847e240c16982ab04b2198c5c8423f819609dc139823f172218343a0868a847f085c065823d159e08fc598882d04822e2c3708b830b2a193411885b9055616bc3dc927f909a20a2416c3a324fd0aae065864d0c3a183411882ab0e4729fc1ce923a85570a2417f82dc819708c4065872316f20aac567824b0cce19b45b28b990ad220b293fd279168520b65c8882d171549e630e8619072a0e028eed1dd0c1519be1f985b485570aac5cc8b650cca120c5c842ab8e462de415582af8ad22d92155cb65019649e439082d30e462de437e8217041e18743068231086a0abc93f8b8b0cde165c155927314fd49fe3918b79086a032c93c82af0dfa)) (q (ReplayFast.packedGroup 6 0x214c42087530d4612442dc474b8346184430687368c5720f441545b98c26184429d85410a622de2113c22710c6214c1c686ff0c561d4c2dc854316a9089e4fa838d0fa6089c5bc874b17322184406856f250647645b6480d844e2de40c886130c22126c29c47d58dfe0e94768474b851627d42b8880d05c22cc2113c9f510161bfc0d186110c1a089c5cc87370c1715cc5b68b650a7e10d43a3422785161bfc941882f0c562e0c2ca82270c150b8e118824f0faa2e2a0d1c1a317321d2c5bc82e31722190431f8b550e9e2e5a171c1a317320b8c3a5911e85c7068c5cc8651017e2d0c37d86150c1a0b8c2cc8729254e1b3c36e86db074e2e2c5988b6d159e27d4127814b05e60ef41ac42e383462e6405f8b430df618ac430886310a60b8c5aa86490c8a16e453f838d172d0b8e434883d1066068c5cc86510e962de405f8b430df618ac21982e3172e191c5c18a7f0b2a0a2c305474b8e96479631f864508fb2d545c8847d16c91d2e0d18b970e9629fc32187428e97068c5cc80bf16861d2c3a9885310c61f4c37d86130c22183c1c6828b093648248f28b6d24fa0e9459889f50dde15bc391814b0a620604281837b096a0c8c361527d90c21f4c937c6fb0e4a1a6c1bb520983464a0c5cc51e590a6218c43081a31732476634a8b648e97126c308853b0c2614dc0c889f48347068c5bc874b13e90de637f86130c2214c429c853b03021d4c1bc91d1a41a214a3a5c5710c26184430681910e95203637f86130c2218348ec81810e9714e4359873885c3184430691c88347068c5a182e10e7a2e5c3a9885310c6202c113874a8ea71bfc31587528e971bfc308860d13ea1d1c5b685730dce1ce23a3c4930ab21492170c53f0a7a2e5c3228b5483471d2c1708b9716f214fc1708b7916ca10d43a58b970df2068c31587470a52202c43188530ea749bc38647478c2a18440c087468e9702fc5cc873d2411151e1c9819b25090b8605f8b9905c2141e2b889f4817f4a0c2a38acf03464794406874b10ca4a9c5c5866b0b3602fc405875310a649f45cb829b05c21c1c95185990a5e1a34314850723a119be2cb866e817f2d9432e80bf23ca20343a588650a8e2b3c14d82e10346240c95392a3171619ac17d82f301fa07ac05080daa5530e4c94252a78db2195c2cc4507a4fa141c5cb51e587264792952c61f0d7a14da951c547159e0a6c0d185990dba1ee459852a187e616b23dac81b0f6947968f2818124fa2e5c37d81a303362de4113853f0a5149f61cc87b723c947fe07e80daa3cb151c9428acea3c318fc3a087188f731c1c3dc51d18df618ac38650e5885202322a3c9f524fa197c37d81a3120623fc94f8b310dba1cac430875310a643948f08b79034247445cb83990a8e20c28e8c1a10df61c1c8e8838b0e2618e45aa91d38872126c2a28536a3a3068448188ff0a9220c638391d1070e474c196832f106147860d1927d0cbe1bec94f8b310dba1cac432874b101a4394430875310a61c1c950869116ca10d4294818123c22e5c388870d071618ec8f28a7ea3c3068c93e865f0df64a7c59886dd0e5621943a5880d21ca2d9421a852903020e6490191ff14fe153c8f052a1834649f432f86fb253e2cc436e872b10ca1d2c40690e5044e14923c8c84f0f21496e3cf91f9a4b601ba872c53b0e0e47d45bc81a123f214ec383861321ca2e5c1cc91d4a3a31c1c313829f054247428fac53b0e0e14fc29e8b9716aa0e648fa47cd8f3a21143e6529f872649ea94ec27d0be54a6e1939274a5330e4c3db9284a4fb0e4c93e47d1902a1f4294bc49309bd4a562dd85f087031ad41c052938ca21662948c6670d0d4a3e419860aa51b1994398528b8cce0bca416c7070d820cb4197882d0a7121563a58854a5130c9c065423f8dfa10cc31c823ea50f1d4c429870ea50b1c1c14d8384a50719745b25281853618a293fc4370c510e26383829b0cda1ce435a8388a4cb1bf440d92650f6949f61d489f5166249ee0c791e2a21f443c40352798e0e0a6c33683810d6a1ce2936c649018a0b32932c80b0b321d4c34688530e19498e431880a8f6b1bf429485270c061ed291dc6fb0e5148261cc8707240f1b342a9871aa40b197439451ff8e0e47fa8f5c6650e6d0b8617089f4a3c347845aa51e98dba1c9a40dc6f910c221943a9874b10a620348f447518ea2206a283c53f0a0d47a629485270bf61a4438650e58a7e150c5bc843916a9379e08d81548f772d543a7d0b116c91d3631d8a7e85c30b84313874c85c30b843a6c18f0e0e1d1a1b3c70706cd0b860c7829b159e379c5bc86fd034643945cc865f0726478c59886dd07521cac43388690e9a1d3c3e387bb05362b3c8728b9923c62cc41d486dd0cbe0a1c3838383064607fc0f981f5026a03241a082e106ba0bf41e151e38e0e0c9c1c150e585362b3c14a8a7f053e18740d187071206477c8e487370d6a1b94598838317160964119873f076e2e4417f90e4893b127424f8032a3bf1c1c39c4de78e0e240c47f81a10a721b0490282ab8e0e0e220d1c1a31bce2e6431382aa9bcf068c30e87071bce2de42ab87390dce15645b64de783460a8414f86270aae1c1c48188ff1bce473a0d1d1df03462e642ab870713ea1ce435a926ca3bf477c5b685570e0e186c5b2856516f227d40d092070711477e4fa81a31732) (q (ReplayFast.packedGroup 6 0x1eb642287ac8f1321143c4477d908a1df23d9c7e50f65202640e88088ff720f494747f1907a20ea3f4c84d10951f8e3f187f08fbf1f8c3fd47dd902a1f723e2c8150f891ebe40a87ae8f5320543d447ab90a21fa23c9c8510f251d1642787448ebf213c3ef475d909e1eaa351c8430d4501be3af806e8eaf1d7403747558eae01ba3a4c75500dd005e3a48016a5eb08742d347db8fb61f94436872aa40b1bec90243778dfe0dda1bec6ff06f90dee37f837a8e1b1be438647158df21c52389c6f90e25476e37c91da8e571bec39545298dfa14a2295c6fd0a55149637e85248a4f1bf429345a58b2a16922d3c5950b4d4bae02a92eaa5d3013c97452af80a24aba960c703258147fe02791fea587166c96147298e0e1ca28f5c70323d5478638091e0a51b1c0c946524b80a2492a3e7c0530f9d475638091d4a40f1c04903525780aa495a6f3c0511bcd1a5632e86948e471c1439141898e0a0622920c27724814846381921084a3014c128425380a6094a12ac05304a909660298258880b0154202440980aa1022201c0550805100602a8400880f015420351cb80aa472a39ac7030e691cce38187328e6f1c0c39b47318e061cc239cc7030e71472638191c884af014c12b45358e0a14d2299c7050a6514e638285388a631c1429845378e0a14da283c7050a0d1c6e380871a8437167c10d43df8b3a0f7a06ec04f01b9038602780e08b8f166c2e3414f80a2053a0a8c05102a10556028815482a701440a940df809e037a06cc04f01b1036e02780da818f00f4063414d80a205322e2c59b0b89170e2cd85c28b83166c2e04229808208a2117c041045d08ae020822a845b010411643ef80860fba1c1c70707050e163838384870f1c1c1c3471f8e021c7a38ec7010e391c6638087188e2f1c0438b52e58df24b928e9c70523a53dee0208f7aa58f190c96352a58e0a4a9286dc05321b539ae15682a71cd51d163a28016a5e7029431444a58d86049497744a38946129401952f1a0f216448bc52ef8c42187c05587a2a5db07640e9809b018d4bae1ed8402a5d3029406d42f5809e014c17a52e78aba290a972c6fd0df63222971c0550a0131d636c86db18e931362b1856118994b8632f8657162d40de84585a1206d4b7e24c84cca5bb158c2ae8c58a30f4b6c016811b04a60d6a796ce9108de3cb27bdc075004608aa749ce9308de3daa74bce9708de3dea771cee308de461a96dc05100a60d6a3e9c6f90fa54b668eb881ea5af0a3c968c3a725a14b560ff83caa5a70c6c16852d18cbe49a637c9268a59f1b2c319870f8df21c3a3d8c83d0f614b363c881828e231be4388527d8926159c29352698e1e49a493e4801907a2002943c5670b311f4e94387d289cf139c36152cb86621b0a964c6ff051e0e8c1bb52c7807a010418782910595499e93387d6908321342488840a58b09746d152b9a57201ba875c06f257202da854c041008642a487785a121d54b0e33185c2a583199439948298cce0c5434147ff905221343ff52bf864e0d4a411c83d10451db6023884f0eda033a3acc8450eb201ba402c80500dd20ae037882b04412086410884d10b14af60b8808ca44b13ac27981f68f0b213c3c251e58c56204242bc7050e0648920bcc17923c920fe42b883f0d454aee1c688a68eb71d6c03752a3a5461e223bdc8510ef548962ba92ba8ec71d8c9128308a5774acc70852b9a4021d5a95bc10902714ad671892b38e064acc627c5590ab6157462752b38e0a1c0c639d2b118b731cc2af8c5aa56315842b18c44a55f05cc0a6524f83fa3b46927876297a70ea45754ba7974e3b445e947c7909a1f1a956c84d1083210435152ab909e1db2951c8450f3948261d18bd2a40321443b151ef82f64796081808ca3b30e94768c3a715c121861c688a490670304166482f8ec621443c3482ba4321d5a3adc75b025220d43bf48058eb22114402480d809e0bea3d2c8450f49202e0be808c900f0c541e54753863e0c74046474b8cce0bda268c7010aa64752264c4c90d561342394c18f2401182e197832d086d17b638186e50cd21cca113c6ff074a47a20d1c7010d9a47ba05fc0bf044e49da05fc227168602fc5cc81a30c2a1844306838187021cca2dcc84d100d141e24d85ec844f089c8f28b9686f319442b386db1bed0b8e3f287da844f0b8c1138a7f0c922d5437f83791732150c3a9885310c6202c2838b790c1627d21bcc2e30aae089c53f864916aa190c5c8865106f216e42cc4379844e29fc3218b910ca20b8c2ab864916aa1bfc1bc87290b73218443188530a861d4a1bcc6d917161b7459886150c1a3b42171c22714fe19245aa86150c1a1d2c5cc85b90ea6216c429883d10c620ac430882f10662de4171869b0dba1b644068b3117160de4768c3a7159e093c392c30d05e50b8e3218b910ca22e0c2ca86ff0c2a183439283a5074e2cc4567830d05c60bca419c6490f7520be1138a7f0e962e643248b5509361d3c5bc45b98a8216e424d8b78901b068c1138a7f0e962e641c58833120620bc5b6880d0dba2cc44fa814b03fe0f24186831903e607dc0c680dc901b089c53f864317221d2c5cc86510dfe20343924833874e2b3c4fa830d03fe0f22417c22714fe190c5c8874b1732194436d91d9101b089c53f8b830d9616543248b550dfe21844338863109a) (ReplayFast.packedGroup 6 0xc12a1cc591237d50de1f187e30ed527662f980870a2d275e4eb855f13b150d60408516a86704dc0088234a863126c2a481910a654d7e2a5935ea85f1094203454588721512a16c6a50d66132aa15c60d0c3611823c1c7e30f0550a60bd8516a38f19cc8e3476d812a1db22d8c62f0b61509e2098758a84b1bb4335824f0b85508e309862705910d661338039009205748fc435186b21ad41a8539985064e62a10c4ad09721b0a9f3c0f927cd507e1528228a83b0484361541b821204a23b4c213045501ae035806700da08843d487810ed25066094800b015d50360358067001a0044a06541789e64ceaa0ac34b068e1b0aa09c34d0d8550463d48768a81f1e943b280aea81b02bca05d3af025150260858128a80f002c0585405821204a43bc878510751e863ae87a0a8071ea43c042398676082c11c53fd81224ff2a00d2010edd4ff606793fd0edd4ffe088818502721e243ca53fda40202c29fdc18527f31e443b053f7813203e406d526fa3ae483493753f58d7e1ac41ab53f38dfe4fcc3fd87d710d249ba9f9c6970d3e4fc610693efa3e60dda9f6c279045516c62d8870ca7d709ec114537d8a7e15749be53e981ea03ac66850e580864392678c037007233c29f3c099018d4f963f486f4a6ab159c9aa4b038aba2c0a9f1c6d50a1a156426e53e1a2ee162483853df8bee08329eec8210b451a6e34d8376a7b7044409b53d9812a033a757c0f501d63aba894c41b082a44a279ec037007600e479e4d9d9c1636742d58e1ca0af415c2c89134a7af4c9438844a38946140a9eac6b527a71b0428151878842461a9e8c7e910cd4f3e1058220a79b0af411453cb8aa2132a9e4c043007a117a9e3c63b0e2547ee383832723f54f1616f8712a78705bc0a953c181f6037a9dfc1290ef61e1a9dec65f0e554eee1938354a77309a48fc53b7872a478a9dac6c70e214ece1c993b187060e1435a861d0e654ebe3b3877e85370a6c15553ad8da21c9a9d5c24f06b54ea631c8712a74f046c0a753a58d32180c29253a390d6217491d87270bee1a343864bd997c611ec5ec53a18dd21cca9cfc61d05554e7619386c2a7371b449c648518cbe21429ccc42b0be94d6632f923a87230e449ac53978dd248429cac32904a54e4e14882f6a70318e49c0539196a611ec5b1538f8ffa14a29c6c70d05be1c9a93ac7350e6e1ad493a46078c0e14929c5c09900654e263368738993318ec38646e18dc21b5c64c5387861a0f229c2d1e70f694e0e0b6814ca70318ec54e537f8dd6170a9bec81b0e4d47a633091e8a69b4c4c9a6537b85420e129bcc7e90ded379e062864905220c34166415582aa379c08e8382a6ef03d492dd25b03f94dd636392fea6e7189c166537182e6054a9b7c27504ad0e06336829b07014db621083eea6d712642655369a4d614a29b3cff509b246b29b2c3eb098d4c7698e8738a6c705bc0a653618ef61d529afc43926914d7632383a10e3d4d6e267817b084e145a9acc2951d994d5e21c854b0a6d201620e826f100a123a9aac6d10d8e4d1a9a9c86510aa1c329a8c6330d961c329a7c5550e3d4d361c280a301c14d2e14f82a109391cc637286690e614d2632480c508c14d1e8f385250bf6180c38682df0b31443e88784dea68b206440b885523ae4d0e38685f70b314d0624d84c6a67f0b7c387533d842608a2418c19b072620c299dc3d708014ce62ca91dca66f19a437284230856170299ac6690dca171c2e082770be94cce24c84c6a127424c2378ebea66309dc128532f8236492a996c8390a494cae1f187e300dd212e42586f326531fdc423532781420362992c85510914c8e0b8814ca6430a0c2f9531f8a3215da98ec61d07094c6e2a881d4a6330bdc17c829904a94c5e3e28756a62b0a6c766531381420382988d0a721361bc4835530f8eae1f1418351cfa39e471a986c5490a614c2e1cf9206a613028406d530786260c4404653058a7a10cc3a345458a8a4c0e24d8530a5a714f496953018cda1cda97fc54325fb18e438652fb8dce484297cd26b0e1920064008810a5ef13ac28b47178c8a155438b52d38866149295bc279045d4a8621a8524a51f0c6418b808ca4fb046c0a643098eae1f141845261873e1c6292fc50d0de548a6147837ca41f0a042f9520b8b7213728fbc0fd01bd47a614487faa39f458437891bea30f0f5c20250eb8b9a1bca431c03521d50de637d837890a31bec930484f8656461a426c705239d212e36f92a087031c0c1c0484580aa483a421c56923ed20f61d2920a9077012495b48358c864b4a0bcc27f02f1209637d927c8e8f1bf43a3481d8c92497a20bc6fb23d1000620b8000902b06a491445b38b2e16ca2d1c5950b4516b62cb85ac844700e4111422580720892110c03904410f9601d83e487c700ec1f140b3806a02ca05ac035016902be01a80ae816300d405840b7806a02da09dc049027504e60248138827f012409f413d809204f209bc049026d033602380cc819f011c06740d1808e034211bc04b046d08e60258238846b012c11a412b806e04aa1f3c03b07cd08ee025823a825300dc09443f7809a0fda1fcc04d07f10fd602683f48e4f1bec39345af8b2e16ba3fbc8631049005e41a80168fdb20d43f647a7906a1e9a3b3c8350ecd1f0e41a87c28ee720d43b947eb906a1fda3f2c8450fd5)))) (q (q (ReplayFast.packedGroup 6 0x4e5c33685ed297e0bcaad2c0f1089202c2ad1c0930161568620783f4ab3f1524acec49b0a6d566e0ac9515a77e5452accc0e5089211c49fe559783b64e9aacac09101ca033aac9d45d029d5646084958f825256363bd879b03f9562e2118400ab13111c1f15587852a0d9aac2c1e72aad560e13e9220ab031ba439a557f893614ca450c8a311420232abed41502a1509e0269426aaf7006c010808caad3006400f808ca8a307a4ab4522b82c648aca28812aaaf3004c005844d286e02c2abbc44d016155d6024925aaae75174aa25571809a0f44995556f850617c2ab6c161281155ae04e809f0c5155a62779556aacf03d40758eb0aacb0b6c06654bd84e252f2ab1c79d03f9558623780ceaabf021c04585168eb700dc3ad555d806e059420d875aaab70f442d583f68167024422480b2aab31b3438d555782e64e9aaaac4990a11554e01e80ff011955469ff818500c61e5c3b380b08feb10341e883f507c61eac3fa554f85ce0bac314554d82161e0aaa5c1e9274d504605a9411279d55262dd85f2aa8f10942dd92eaaa8b05cc277814eaa871d5caa0c7d106c554fe01c815f0092107c9dc553d89ee047c0a7553b82364abaa9cc4070812021401580dcaa6f09741058224aa6b0564a0255338c82118aa98c0a305ce037299dc421267554be174825300520372a96c095019954ae26c8d24aa53164465f55279c3a161c715552581421e8aa91c5911a69547e310951ea7eb014402993f4aa43014408d87a3031a0532a8fc2cf2a0a0b32a8ec1651ac547b632386a9074247b2a8dc44901e202daa8cc1630251545e0ac9515821204da61cc5cb1871544e2cd8b7f96fe2e0c2e88b80a58b107420a8e069aef35dc9628d8caa2319fc2f5550f82d20584680550d81f2026406c550b808200f4167550981da541e04980aeaa0b167c9f6454f8a9e0fbaa79c59b0de253caa81d4f1171554062c88dd49aef09a41318d769057082c41554ffa9fe1d52a0cc7590eaa1d943bd9418a9ff1dec09554fd806e00ec67e54fb8b223872a7cc09901b950ee339943a9b2336446da825f1b45364613682631b21536621194d8a9ef38646b185851ad538662c885891c3153d62c88d00a9af535c3cd47d78ff61f5c1bd54f397162e0ca78c5cb172153be2e68b88a9db03948fc54eba5560332a24d4490f3153a62cf94caa9cf16846ad54e582b604e2a71c04d0092346aa70c5910b1e385aa6fc59f29bb09f411554db8ab2124c29354d98b3616742758404a8770b5ca1d54d7a40202baa6ace1f0b2235caa69c6b10d7e0d523f1c06f0fc60f9aa68d3170605533e92982f2a99b0bd43d154cb84f608aaa64ce0f1c32136469054c584e6094aa61c199032a00caa60c6510da208325f5c56117d54a562129294920301244808eaa99d7183430a82f69203012c765944b1dae013477994c30b763c0467589011ded33ae0258ecb24a63b046748ceb009a3bcca6185bf298a51742dd8f01298e0d34a6054c5809a3bcc0258ecb298616ec78085bf19d633a4356944b24a63b5c76089011dee5306a1094c11dd5530e0258ecb009a3bcca6283491dae532c2798ef72992530aa65c04b1d96013477991871dd6494c76094c929823c02a64c277299153160268ef300963b2ca628255005a531c77b944b1dae240478094c9884a17c2a63c17309e60542a62c04d1de6022c04394c51dee13cc202802f02a153160258ecb04ea3b5c13b94c39e0224063788900a52b09dc94a54c18b4223baa5fc27504a9504e9259413029952f610782288e2f1b3438b53e389264f8aa5dc3270dda0d52a5cc6cb159152de196829f1d994cc62e393310b812bbe244848315dd52d632482cea8df1b24a3750c79cee431c1549118a96703ec99354b180a2013c0fc54af8e7e47aa416c6c1105952b6313829f05422132a55c4930a5552a636e820ca8cf519c42354a7887214c2a52c27b045d528e2668455099552863b987968d171b6c249868aa93b4cfc2cc534789265272345c53f268d1a26345860d0d11527e0b7814ea93b14fc935c70d24d64a82a4dc6d50a7e1434a4cc70d264a1bcaa4bc5ad0de60fc428584fe909715b439c46538ca6165c2e8884aa92b1fdc429549381020532416c539087e20b2943c6db250d524642a870ea91f175c379548d8a9e4752a45c39506cd4e76383939ca90f0b8c436820c860b02bca438304a91303bc18180af290f48043df54858de64ca42d65483841a18141bb54818dd61702351c7fb0d4551fe13e822ea8fb10a41f74341826a0d02a3dc53f2542204c42e8712a8f349ac29354778dda1b0aa3ac20f04a151ce21c843d07dd1fc63f88868a8e34f94433546f8bae168aa36d1d7041951ae062946983fe07523f8c7f10ce9519e8eb8598a5eb0f8497a54658336474aa31c2db0469518607381fca8bf0544a2ec11f023a1b0a3bbc7df0eed516e14c824b28b319ac1794465a8921d2222ec60d0c36117a22cc4650c261172229c45908a618a2a2bc32d053e0e1aa2ac12928a70d8ca28c7d10f011e0e20683d102521e0c1f147a98f521fbaa27c5ab046d513601883eea89705c413a834906dd51263c28136a88f00d40788748a88b03b401a804902121d6aa21c6150c4e1182000c0010161510621585f08f1f1f7c3c7543f809a01247f6543d8cd21ce2a1dc7570f8a) (ReplayFast.packedGroup 6 0x4f2b7fc6ed2ba1482e9058866adfb03d4b7dc26f24b55be630e82cca94f152ca5356f78cbe574ab7ac6c1065610f429c56f38c76574a9efd3df0e19590ea7c81f4ac7f58fcb218530ade3066421f8538904f165c4135655872659522dac6570b694b461c6828b0c764b4297ac46325ea20d2b77d5dd296e094ab76c19b2dd70e4c8f156e98c5a1feab73c10b28a95b960e981d901360692a97c2732a5d5b8e9fb81ceadc3040cb6fc27306415b7637495c8adb71bbc250814b0ade140ab6cc2130d850cae194832aadaf0644b6856d58c4e10f421f950b00655b4e37386c2ada315bc0c456cf8a6206e429c56cd8cda212e373884aac9305b4b2456cba55a20e430356c9873249eab63c65f04194b0e37692c2a8db51b442956c5884e13fab61c7fd25415b060fb81f32d7f028406e56bd837206d423056378cce58dab5dc597086a209ab5cc1c51bc55a3e381866d25015a0e14591f12d05477e2b987348a6b1b9c2b991de895315c40c88534894f10e42a59357254a129c254968f0c515ade2b991c8ad6b599499856b3826a137ab58c6690b815abe373866d2d5b15cc39c56ab8dce13fab54c14b0ae607dab53c43908c15a962cb8659086a1feab51c6ed06a55a869f381cead3f10743ac569d8cc21feab4dc05300aa171ab4cc08b04a55a5e3c98182ad2b083c12956938c9e174436985aead23174436986f4a73f0c9c9cf91c8ad03165cb40424986520922965c02f00624b2ab47c29d053200cab46c14102fd041606a8104ad170314b44d44324d95a1e2cb86590ff55a1625086c2904f1964413432b865600cab41c18106f55a0636f92acacff19a437285c2acfb184c31382ceacf7010401e82c6acf319b48e45677805e0692b3ac1230349489e3209226ace71bac96156718202031ab37c63d0ff552b61ec8440a65308cc994482da95a20b41c34c9b8bae326ab36c45108ae18a2b35c60d0c36116ab34c6550ce9599e0ec810125d9599602a83ff006520de13a82528fef1fdc41b566382e6053aa2cc24f28b14eae37693aaacc31744648565f8cd6092c10d947f0b855976054809b08c1596e028804f03ed596617991ff05f5595e0c78384acab063c1c1565386ce18748e453298da6193c2e885af26521bd2b28c45908c2010c21b532da50e124c2b3932d10c9593e18d86430d0d593686782b11cfd592e0b8814eac9304540a742498532092410d56478c0a0832b22c6330d961692b21c43f00655906126821aac7f129c21e8530a6d310cc2a0936926a158f62eb947129811f5e37f87d68fe3194431694c10bae1fc2b1dd29b274158e63338291061e190c1799253059158de14886430c514fb68e695ab2849217e32494b527da0b3238dc71d0e36183435287328f671ecc42f533fa67e0832b1ac35d07895836140960ca6a718bc9a9536d89324db2b19c2672a8155c62069570a8230974a08547b8ab651eaa2ac16328a9194e36f8652a90f1b74a4355f781ca57da11dc263047551de86d9476aba71b44ae955b581d656d25f5c55d17d551160ad9444ac63059ca30562f850651024ecc42b13b152a619294a8ac1305c4b04562d82c604aab15c163281156ee07595baaac303acab0555b8832556a059c0eb01654f3e12e93ceaa5f03f4a97562982c204a29fec0e527f9513e131944eac4f099c11056198dca5862b07c1732c1d589614195aea8df18b4a37551f8c1e547a9e6c27927993abe07b8eaea70318bc9c04de78736379a41dc159107553ae07483070f7b53ac3de547584e251d2a98c0fd2a6124060238900a9f303e4a7c543d8dca50f2a46c6452919495e2109256a90f0e94a4387d4a9530a2c1d28376a6a74d4ca5445358872152c29a56238ad214a2b10c5290ffa1caab0fc39f23c14fc62fb85fd27e158760c79284ac371bb42e356198ae650f2b0bcbcb18220e8c58d480b84fe202ab0ac3ef0056031ab09c2790451584614085f4ac1f13d40a8560d8ea617cab05c4290be158261a5836e896312c426286c2ac0f079c984560581160224128802d02a1088e13185a10416088a979c0fd01ba54c49795603853a0bbc979560183d64c22affc10b02ca04a2afec6430d0957ee01d87e50eb200241f155f981fa4c9aa06d40d00d557de22693fcabeb4cd42f555f38c1a187416447c38f861e7aaf8c0a9014e18a2af7c211045557b61eb83eea6db50b4264936d0a0957ae37392c0abd3065c0c987a2abcf28f451a8565148956ce9ec81112b6557969558785019e50d6005813685f30214a1a42f185f2187417855e390da48eaaf0c5350a6e12842be55df864e0e422d3c85b1046169aaeec3272629576e07d9308abb312842b68530abaf1ab41aa55d587821a12ae9c6c7293946a6147883c9deb3bd423791a8aba3198c2e055cf8f221de2acdc1092b35506e0ac941aab9b492ca9e86c2ab9713ec0a755c98e7e4b02a0ed2012b45048e091941cab8f112cae2c0912b8908ee16d823aab8b039405855c387a25682ae0c20b046956fe01d841523f156f6211808cab770254ab055b9806a03d4adbc15b2ae956d622593fcab6307949fb423b8b5608ea168c42b2b610b1e163861505a156ce8fe8136ab6305ecaa95477805a0944129832b28ed56be0be836e8f9f09543e785c0ab5b109420155ab884a1002a24d44903f956a607d80daab4f)) (q (ReplayFast.packedGroup 6 0x20fc29085070a3e17f458d886d074a1c8419288670f8e0cfc5214b1b8a42141c43683a50e421b5c19286ff0aba089cb8e886910ce21943e391f12c42148c4fb8ac9067f0c3436b81ff067e2c463a183c895932e14568976116ad20fe96e82268bfb141c28f85210dae17f463e8c2b107e20f458488692ec22a662188c58907f148428386d7074a31f4a608c8310da58e22fec5070a3e148429e8b568a3f154428f86d70a0e14846f3883d10ca47c4062886d074a1c842fe8b09235206040ea81ff25ce15ec8ca45fd864a1b5c1d285210a0e21b42ae96210bf306040ea81ff13ed147e29d86d70a0e14846f3883d10ca47c443380c510da0e9419286ff0a3e17f42fc837d255a060428e81d503fe290a28fc53b0dae141c2908de7107a21a441188650c92031443683a50a3e31f4584859529825ca4641842f25e920f6113972b0aba2c2228fc53b018a379c290850710da1bfc54c831b24da4fc4143883d0a3e4ce441f4a998a761484283886d074a1b5c41f85952982481c58d483f96222934a3491a88a4314842a48ac88e571b5c379937d0ded1486290872b0d8e0e9436b883f14e618e42a1938d0ac629d2453c53f0a862a6241fc521159210e4382872b0d8e0e9436b8325114a229c53d8633107e530453e849b23a65c640cc8195050e0a3c3d192270cce2982564c5210e561b1c1d286d714f62b2453c483f907e12449c6870d0aae214c29c91d7241a4d4a9bec6f10b2603d420e963c959318cc56447c38f8607f29a9c20d03025c5a5b9c5631831271e0c081d4867f0c6c187833f078514869a986c710da1b5c1d283250a4216543198ac9138e150c97f938d10a6155c2b191d7241a0834302837d03022d74566c5492afd271e4e385510a922d324e3cacd16a62d3424d963915825cac4e38868959b031456691a90302474c0ea81ff13d92b366f38acd158e0c6c24d843924da0a1cb8c4ac98aba14fc9c64521874a0c942908b730a922b2431c8543271a155cabf819113dd14869be852103022d3c4f7855128d54d4e36b83a50d8e4d4ca6085430a7e2b265648181169e474c5b94ac9a3522b22a60d4c110ce1fa42c5948e95932d3c6f38ac88687012c0248342aecf0bfc58857658c820fb4342842b0991481e19286ff2e5646a4434920710cd5d8e0ff819103a5537610794dcaec3165431a9728aea315440e95647874a4fc41065207a55a148cb944a9b87de133a290c6390a824e3497e883f0a42214c8eb920d2c8d271e1479729108310bcb8c472b871a5d42283c86d074a1b5c19286ff0a0e1caca60886910ce208ca4686cd0aa613443238841138e122454d49c78aba530443291f1107221a4328828b06fa271c9698b4e90831fa4420472b90da481ca46874116a6141c43684d10c8e481c3a083a50dae14f453e872b16c55ca637f865f051e1fea283c507074a1b5c19286ff2e525304434886710461fa4366855316e621062ca86c910825d82b94c50710da481c3a08b76ac7b0d841af925a938f1a7429186ff051618c43fd43d3874a5304434882310ce1b5c19286ff0b2a1b243f8963d28de4ab407b836106be122c1e9932a8a0f5ca42a6886d0dae1b34268849b0c26191c28385372e32155c0c8828b044e21a443388230fd25d8cbb089c6aec71b5c24d9719051629f2bb0d46f291e0f8428584c6a91f1b24a47575f8906122460d575d89122d22badc56324095c6e079925aad87109c267472b8cba1cacb61971b10d15b0e39585692d8558861be86050c125882b8dc69d2e355d661f084ceaea71b348f0548785220b22436c86d07165d441cf975290db0e2cba8839f051652a4a4382e30cba21b4113855d18b231366268a332eaf1524b6b5755883e1d62ba9c39b15010c3e1488667061e0bcaba8c6d70d8e1f52ba7c55d25a55d2632e8b66ae7719745b1472b8cba15a4395456b8cba15ac39553f18cbe5d223eac325074a4fc438787d52e755d36375866b0b855d2e041808106dd5d2632e8afeac8f591c1be57478cc61712ba2c5e70dd6198c1fe85c0867f0d7419f51a98cbe46a2ba1c18d01ae07d2ba0c18b028e07cab9fc0bd031a075221dc0bd08761182b92c0812e495cf60b68150ae774fc499f47d590a6181490687d4a90319aca4057398c820e6c18d97390d0557ceb8d8868a8db09ecaf9483f907e17e42ff946d0e190cfe118833eae730c6c062926d106a5cde14994dca79319049e44535870a187429a57358c5e1c32b99c5970cb64312b98c1e902a94d3e322934eae5f0204190572d80a2013c0f7572b87525b1ab8cc3a5064a14c429b855703025c6439357298a9a5c8ab93c28b290d5c960a182012d815c8e1cf970c8c0f216442992ad24c6181ab90c2f104ee4c62b8fd3f708c14d4e328935286830d741a0571d844e5b2c43385ff2559595e1cc9656ae371bfc145966f886259bab8cd1f306f95c5e302837ca7bf08ccb49483f8df220fc956886510b24f7a2d6c5d10b595c5632e8598904b1b4494947fd904a1ff494356cb8dfa166443396cb10c95c4e2cd85eb1c655c461ae83caa5230c5494845278ffa149aa34c18128d15c3e956880f0a495c3631f87410e395c2e425861b2bb15c2614e82fa894f199c3828641094d5a7621a969cae0f1ba42bb8734ae0b0e6c18d83c8ae070c541785701864e0e4c98a52a3a546) (q (ReplayFast.packedGroup 6 0x5da62ab850b126250cc3a0892e8e2f1c5c23d891ead3719a4372969aab070104ac1574980a20154284496592d22594019557d82ee045427784af097a55f29c1c115270556f602a95bcae7303ecb95d74b0785479621a874723ca19bab94c6fd28f61a74b4e484183fe2102b8ec55103b1499631d926485bb196c16e5719871a0a2c1d397178cbe1a4ab74c3932c395aee13f83209003150497e4477886a475440084768dbf0364993937a8cdf1b7c33756b1a54a1c142998537087a10fc2be832b0dd21b0ab0dc24d2c35521e2ca96e88fa702f423142418b2a18cc12092ce86f71f4c1bd53ef8b3617c2934d48710a51a4e93496b10d264fbab58c20d0d1a49a2b49c5ed04a55a1639e930aab5718bc38754838dba520a933c5c70b860f6cad542dd87460ddc119926705b91c961488724acdf0a0c1b7564784fa08a2196c32d053e0aaa337c6590cdd588e21a96228e4b19b43925641813600ca62dc7052d091f6e3508699074e1f6c91447ff8b6a1ffc23b478f989e316a19ac4dd252e0fdc19a878f026d1f0613283030f821e943ac800704415886025882aaa83173492f45df8daa0fcc32c85dea4bf1b5492f53318cc64cc28f4c59523d15336a66845aa92f1b4ca4b54cd839a117aa65c62708b537ce89785a121712116b6d8df308462112a60ca17074e277aa42cbaf032a2f725e1cbfb032a2f0a2efc5cd29090d8e2ef8362973b44fc5ce54958aba2f72a43d1d7227d4de61ae93788bbf177c1339644a8e303dc07882b48f1b55043c6546b97ce06545db5469832a2ec28f4c63723d11f363e68362a8671b4441293d1291d1f561c687d4a7af0e9c91d4ae995be0e94574469ba4761c9c302869aa79315c49c453bf851e5a729d1c10902b24efa2d8c5cb0b614e362e58a52a70f194491d537d82160584ac752cda59a1de29a9c667062a1a12996c48318b94be6369862f0ba25262973c62f2d26525438652d382ba550a5d0c4351741494636894711049303e2e885cb1925303621184049817184c2684c098d9a1914a4684cf038e118a5ffc39b2c712fde987826b04da1bd25f6c4c7037e13325f0c6390a7a1a6434692f925a52f5e29e823f27461c9c40986992e9d284608d80a1034912a62548a109743197499644a997c211ec2544a8f8ac21b6c94944a989522f5c5478c0f0e7a1c5a547d37d17ae12a49288bed108e1c5c39e87411816303c60486d10a1a523c5ff44a9981a12a42a1853f17ae2fdc495c19123a512a660684a910a64d4a494c16724b512a6254937d181d12a660684a90c5e18ec6048a8f0e57199439f964e8953302c363925117da12a4386872b0abe2f82395cc0b24a22fb4363850d10b21fa442e875125ce2e84254892b12521caa973d6dd25cd12a62a1853f17ae12a45fb537da3ae49445f6869517c14ce63688598a4a349446068be108f62f5c946c39f291949465f0933917ae4a34607925126a6214c93191d710862fdc964c4a10ade529a928d2c90a7e49429a9d35117fd4ce699c8c0f251b15cc37392e70e7e4a3299ccbe121625d5c5fb53218a7e4d420d1c63f0e82068a97ac21906614b9e5f0848318114b2629d853f2da22fda928c19117ed489e139821505ca0942415c25d1055481e3c487ad286547c604880cca3d7109c021804f01fa202a227c44f07c213228efc77f0251005e00b879703054756249856525412086b22882126a14746928812a99070e34290870e98fb04243ad4c5988661fea626c6fd2d7530f638292268d171574345483d8e7e20f22b5c6db0ad516d636c85b498570ca4b204b1b88564c82564c21329951196025846495330c34a43494f83fe0f0a1d0c5530742191c8ea48c5ad8203f40fb484187364e1a41fc151004e037241ec57123d517f637296b08a470c6c29145f990721d1a270c04d009213822a6c3a313b5148e936861d2e7114868e883768a0f0e8c56944918e061b9c3618509249205cca2e814c87a71b9c8ef437da7ae1bda1bbc32525910d0e1478376867f1534b6b422790421c320cac5070a42065441f8325074a089c1458867032a148428386d70dfe253c2ca86c90c6e4ab443291f106fa21a437f8b7b0a465d243fd4227867e14842838a80832b17f42908507074a1b5c0ca820d044e197462641958dfe0c94433894f0b2a1b5c36492ad09220e943e3834310d21c141e98667062a17e42a5843926ae5c649e48199032a0a1ca6692268bf30cfc29085070bf20a2c54045f98dfe0c94433894f0b2a1b5c36492ad10d220f431b85f8907b1bfc19285950dae1b24956833f0a42141c55086350bf3148428386d70a925d242fc43d389220cfc29085070dae20f4221854b08725c6414588c507a62aea41ec33f0a42141c37f883d15760a2c420494f8a42141c5c2486d81da496a2fcc6ff09221a742fc87fa90831a7455d8c3d18d21974b37483d8a42141c244894f07a518262418c3c8a3f1b245c2433f867e147c2fec6d70a0e14842a4849b0bfa10e4b8c828f15a117f636b8549093617e428385212c8e2b2443445f98c12210228fcde70a42141c4368b57091258e45c9433f8a42141c436833f0d222dec2ae822710ca20e4969851f15a22d5c8d480c50aa217e228fcde716ad0cfe2fe851f0a42141c36b8b1b18fa30ac2ca8635067e20f4584886915325ca219fc5210a0e) (ReplayFast.packedGroup 6 0x166c5c78b692f22372c709833907e634940a38b708ceb19d4310860f061a49c26f4c6170c42013c02982fa8ceb185c310859b242e541417944738cea11ccad549cd8d52183c4e692609b57185c310859b2c3e0bcc18a85ea992b372c19b8da2939b167c8f6822d16262ae446e83630b361d042f58c951b960cdc6d18bc5073e273255ccab916270d8c59a4ab996262ae41db8df8978b166c2cf827304a920365e280530c2e18844068bc58d7e5eaa55ccab9162623741b1859b0b3e16745e28dbf1b565ee412a92170f9220a40458d7f08060ee401c8de91aae013420981672e355eee01f859f0b3a028408b8032af73185c31082f32c3e37d2414c60f0b9220a464a4ab995722b4abdbc59f0459587e2cd859f04ee0952589cb131b9d57a66cb80ccaa43039ca968d97a55632763cc81fc96272ae41b186210c1e166c5898c0715a60c3416492171789301e31086bf2f464c54af483869627183c2cd86a916261c625e2c6170c420bca589c741192a17ac6fa4ab98b36167c1b182d304b2365c2cd8233171d23761b194bf178a301c46e83a31572365a46ec8dd0c2e5edc1de862106c652fc179859b16322c4c2e68b1e980f237435f97b707661884766859b180e12a42e68c1495732f1435f97b7076618847668617077a0d8ca5f82f30b363274a908dcf11ba3254bdb859b0c2e0ef43108363297e0bcc35f83b31d9a32745e295211b560b5c66e823315da183c35491e1193e0e3455c94f905992f1646e83630b362f145e485cd17a154861d18aec993b237430b97b7077a18841b194bf05e6166c58c8b130b9a3272576c4a904662bb246ec6bf2f6e0ecc3108ecd0c2e0ef41b194bf05e6587c6d18ddf1b6a37d416a8aed15c623741b9833d1a7a34940b89520af6f587cbdc97b6993b32745e88233163d5ee6b0f860f0c2e1a02bdbcc951c655ecebd98d5eaf6b107420d8e1caf67351c2d58d6e9b4b369471945a78c661b2c2d39350a97f166c2cf94beaf63166c2ce84029c2b0ab41588d789b4b36942d58e14af575eac14d49b1923a26c411988deaf5f38cc70485a11b1d5eb6a738d6eaf5706740cf87a2af1f188435f978eaf03141c5a3561f8b360d8c14185f101120dba1b1d78106c61aa4b0f454f8aa6389430784d10d7a1aa42c7858b1ade38740de977f099e109c2a757a988565e9e14093eeaf4b167cb0957a1889632ea2a7c61f0c1e16742a7846107dd1a0e6a582a71aa50d8e1b1868305065e0430b86210c1e166c2f894e908565e94939836717365e846ea97a70d0e0eec2c88d52af4f5e941df9500af4b185c30783af07661a1a341cb9b06c65e44bc086212f4a1a0c6ef83672f415e961b197810c42183c18d868329d20b22341c6170c1e0ebc1d98682af472e6cbd0d7a1150549ce310860f24e55e861c68b46ac17166c141960aaf3f528c1f7579d996e11246e855e991ba237caf457999956352c1548d42af2b09dc129579388564fbabc4c27321b52736307862105925e646da45af810a020c9f74363af025e545cd83632f124fd4bc897810d621af431086bf0b361aa4102820703fe0d4c2d783b906ce27345a3838d1bbe09dc2f890e508562fb24e6c60f0c420b244e645af8c2e183c3434363973616bcbc9979106c5361e6d88d87055233023e4c26704d635e22d9c59b0b3e5e721b1c6bf0d620d4c1188b870d96166c5c7863b07160ccc9678363173116bebc9839b15050d8e42d88590da6208c31587e90de61bd42d185b30b5e497c287816b06c60f4432c87c90fe60fd2bcec31d062a094abcdc1cb098d5e4ebc086b10d7e5e4c1e157999b1a377c1538a82af2f166c2ce84f308095e5635886bf2f270c7418a90db06a55e2635886bf2f115e462cd93e4af1f57a41c354e7a9ce350abc6c1bb034e4bbaa80d5011aa55e1629e8c88af035e141cf9780af0b5e145cd978b8c1e1342bc4d25306a55e1e2a4857aaf0b1c24bc0cc952f0130b629f854318591f4e30f860f0fa5325664a8b94aef3167c2ce9778af0707b4aa24227844e168abc0c7432e255dfe30786a90382070c38f577d80fe01dc35886bd0d7e1adc35481bf035a1292bbdc1c308b536e66c78db905523322ad6c59b0b3a56b264ac59b19295de6a6192a4acc306c409881c725dd325664a85d70b96327264ac59b2cc23252bbbc6b10d7e0ba41a942bb8b3e0aecb0957759ade19cc6a557739b0e168470057718d7a1aa4bb7c427099558a60059628aa4b046ca92576d99ce37d416d8da2a7cb2e645c385cd171d4d5607692f982c207f23dcc2a1033e1ee23e5d3e510b116d695387cb0b694a268508589238546d6850859123790936018824d080500660c79289064e052c14d8383076201e400c80dd03dd080e1018104a35b124c9aa4ef99df211bc8d649278d8e4be2490d1b508de3bfa48fc921126e4a3448f4921924e248c38b8545123f247c23d89209b6f1b9c2509748924f248429f87172ed224e46db8633124d5da603980770a2e24c637384992e911c5e38b89208e770d441984717924e155c03980770a161c5c49b86cb1262145c39d885910a61fa48eb933912725a6c25490eb8da643aa99cc65d26711cee49393510a7e248c2b788808e2f1c5c49c873b2d3601d403b85f1090624bc31f86650d011cee39d8483125d1c5e49397690e2d5dae03980770a2d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5cb248d190f7200fc6d59779254a06c40d78dd1197602dca8f887c9b572ad438b85769b03263429f89ae919f1af435484c68f73001467e81b30f711f360028cfd007e167c2ce977929861ee60df8d31249e356a38bcab5000a33f401f861f0d7a18842cd859f0d521c5c028816d022a078caa5815103da1e8c6ad8d3106661ee46f28cdf015607240e380bb1ba20dcc25484c7045a53646c08dfd119e0d246e081672c62099c3e648cf8d621afc2cd8d9906a616ac6d547179a32203438b8d30901b001467e803f0d621afc08b8c07031a1e8c66f8de500a64b6c6f48d99101a0cf44674717956a001467e803f0d7a188435f86a903024b140dd81bd03ca37441c38de506e604c45f6871725dd4e2e027938aa877056c0889448993b1e1464e52c59ab6493c2c78e00a49f056c0028cfd039607246e88cbb01da02dc92795089c130b64a754e03822a1e8a6d6c1152f05349635886bd0af615d4589c1ed0a092ad67018b131c02001467e860f0d522ad4692871e956b187c3078b131c12118c65d8e031c0236b4698851b0d7a14c40028cfd0b3e4b141168d810b06356c0de8dd10562229c55a52c59626001467e8e011c12380ca8f8d25837a3492704ce03162638040028cfd037634926d6c00519fa2c4c7008e03034e34962c18d5a9627001467e84b71c06001467e8dff0b0e2c4a603c04f2f752c4e0df8d5a816f0a94008c2b1055a3604bd28dac800b001405b8dc104d6099c6d695051b01001605b8dc102c6001468c810902521dfc00887a701ee34946d68d9929a62f12008c109009202dc6e08163006e166c2ce87790efe1e148fc840b258a103c6fe840509a604ec199833b2c3e3662002c0b71b82058c01b8051162638243bf8c07000a337c023875524024864a1d8d812c5604a4698810700220884a778cbb2b8a0ac4bd0978d1ba153be2cf859d007a5902a1dcc071626001466f80b72a0a36b40238dc102c600dc2cf925329be08b46cc8e07054a50ea002ce090efe014405b8dc102c600146c080412a4a502469840059c121dfca778dad180e2c4c02880b71b82058c01b962b025234c400280112a4a1d5401e921919760aa411054ef80a202dc6e081632c5604a469881072a4a079c03d95f92eee0532603c0f701ea36b46038d5a9c131e9c70480f701d634946d68cdf1b3249c613982e921b5382658980b71b82058c01b86170c1e47e4026804b008e37f46cc8cdf1c12022c211842521b637fc70382e90de236b434286731721382601b8b13016e37040b191f9009a5ec46fe4b138816106c2078b131bfd36562778516939b175ca7747bf812603bc05741278f3603463bd962c816f1efc90c80371c1203446cc8d25139a36b405b8d5b02c2379412f804b05aa49c498740b7939a36b43df921901a236646929201024e1af435480b719762ae60e184ce816f02b455c9507016e34c4bd081ad1c012ae62cf82a505524fac6c049cd8f7e48640688d991a4a480455c8cdf2b5a32ec04889cd1ab602bc15297a51b2a36024e6cab919be56b465d80910f7e48640688d991a4a012c7049201006e05844e68d812b8a09743ac877108f6033aad6c59f279a36040688d990f7e48643bd93cf054a56b404d8d31021604a40b09660ab5b187c307967108b606dc0e18d312ada356a55cc7bf0ef6013ca748ab91ab60584ad6803d01321e8c0838128ab5b03446cc87bf243253a46c08cbb2b5a0ebc6e8578d8372380255cc7bf243203446cc8d81157232ec6cacd951ba256b615893ce9b2b32ec3df921901a236646929201035607146988e012f42568a55ccc95157134962cf80f701d603c407a8dad19be32ec6ad93cd1572360464ac2a5279d0346704827521b6034407b80eb1b5a0ba466f40d181a252fc1a48d1902b23254199803723f21e2ca8b40d184ea436c169859f1a4a1e2c3b98d951b5a0ba466f91f101a232ec23793cd1bfa3604ad682691c0d36561328d94aef70ccca8b47bf8f0e1efc692cd25297d5c6e07d9600acc30eec6ad4015a89e16ac00a83f8a9e3134c28b4e098816166c704526181ca47c23dfc7bf1bc93826ab792c48f7f36649308d990f7e38246d6825f01ee0c1c938c59b0ce219cc2f58e069c130ef470452619c120b541de8dac9b5758bc7034d95a9d23602692c3490666545c68c4c95809601246cc83491a31301e1e08e0896275e5c6fe4aed88165e9c9624ab98c3e183cbbd93e68bdf0a0433f85ee939b5e9415280ae91bb098419d8234905306343d1480d8b36167c16982db04b236623e1c16701e61f0c1814675807e5e322d9c6170c1e16cc3434507807e59821b1c5cd29e10aae2cd859f06c627e42838829055619d4576825500fa20345a346758a0e0b4c33a89cd0716301a155c8290a0e27e45898ab911ba185c31086bf04620cf419b82fb168e34540f382aa9053141c33a89cd16262ae446e83630c2e18841b897a31a4a08c419b82f31b7a0edc6d588291929349633a89cd06e25e8c2838de913f20d8c30b86210b36167c2ce8aed04aa587c5e2808b00fa0bdc06b803308063492576c50706c6185c31082f31b2a0edc6d588291b45141e5898ab90a0e2bb45898ab907265e02576c59b0b3e0d8c12c8675139a2c4c31086bf1d9a5e8c5768d948ceb2c4c55c86bf07225e041b186749a4b27e45898ab911ba) (ReplayFast.packedGroup 6 0x358c21384b31ace160428b84ef1ad52f7e027859d0b3e010c04c8033020e33b46b782bb1a8609a435e86a917be03dc6a592711a8e082ca7c82d3183604a43bc877f0eba1e9ca2782211abe0a94210979729464f9a60dcd5724e2351c0838ced1a1e0cf4a8a4bdf9ade0aec6a18269083a2f7c027859d0b3e010c04c8033020e1d6c6764c078d7a1aa42654bdf8d7a1674354804d0092357c68784212f2e5e7a15dcd6f009e010c30b861f0c1e166c2cf859d083a53a46a7826f18360aec67695051006058c6a597750d0a118407b80990066041c3ad89a906c6268215dcc1b29d2353c6b7859f0976301c6b186f117be4f3415d81d4983735bca748d4f0966358c378950517bf185c30797750d0a2e4221dc011087635ca552c28324852a8e2cf82a52c8e5e62550c59f0b3a013c04c8aa08877001421d84b30976200c021861f0c1e2a8c2304aa1954200ca551c0ff0b3e1674674804f013200cc06d8aa18d7a1afc0f081dd0249233e0de83c4914f10a40a4443b800a33a421d88a6891f166ca8195128293187c35e860f0b3a1aa40a483ee8877079407d80df2612166c92b86b1087648446924149a79615440a4443b8a924a920a4c1bb08c100460028011091e001406487750b36495c23888cf01921af42ce86a90876132c2a881ad038a15240e183ef2efa022c0f185770af627140758148938b1ac430b83c10e6505262cf860f0c420b34114859b24ae1af43588505016e032402192ef029209542378047197a382c67f8d9b1b06374c01a841b02ca0ac4415443b8b36495c23888cf0086187c307859d084e12cc1f78461035210ea414c46f1c2510ee35e86bf0c3e14dc41481250c1e167c2ce843b006607fc43f482983c62a82247c59b24ae11bc6af4011800a166c008848f24ae357a33ac18b1051123e002859b24ae001424780c90c3e167421483ef0c421afc67e93490cea06a40e0977f1ba60e1c53a448f81921dd431086bf0b3627147098c1b0386200c22181a9018a0704bbf8d331ba60e1c3b6848f18ce12a41c68aa48edb3184551838d17bd123e20e80eb0b961db42474c1b8192271467f80eb008e010c2ce8cbd0122306c1f7880300ee022c2138e0b02ca06b40e292ef1a665e3c0838553281232ec3bf82a5188f1d9c0574775837606fc33a45cf82b231f22d3c7af0ee9153e28d84db27fd043e1e08cc8821b0d24a5f401187e2011c00286b10d7a166c075840f0022153c6b384b31ac633f46b784c1021a33b4687850502ca136463e8c470b9e3122086c54f000a00446b383f119fa35bc2598d630b36167c2ce855107de022c0868c5d2f6609541a48d4f0de2317a086c0050022153c6b384c119da154c2598cfd1ade358c65180eb008e166c0868c670b9a31aa086c165006e103c36593510b4e2164134955d00de004c087810d0fbe0fdcb4095a099fb1674214855107dd153e008854f0009337e70b84d91a3d1c561c687148a9f187c06480eb008e010c31086bf0b3e16742a78675096606b40e281bf01560e1c60d83ef0aa601dc04584290066041ca8f8cbb8b3e08a465d8cdf14ea35f266fca751baa377c134955c997729d467b4c1b8192154433a454f8c3e188435f81a903865dfc0e081bb070e306c6eb40118c3e0fc406480050c421afc29d80110a9e19d40d4977f038206ec1c38d2b1837200c9a48a7596722d9c1c68a74956b09a43ad48038d7a1674354976f07dd19d630f860f0b3a11841f780772ee204c433a454f9a4e153c29d861f0c1e167423083ef084e162c6b1454f8a76010c30786a9036a1c7c2a7897129de062c519454f8b3e167440194c30a7e153a401c59b00ee01d402989630be25eca2a7c95d29de062c51540118a76187c02186bd0c1e167c2ce8181012a14dc2a785430a7e30644ae843b0066041c00895608a9f14ec35e861f030214dc5ae858b0b0214ec30f840f01d6183c29e8803091e153c2308b67012a183c354871f2efe071c6b18d6b19da109cab0810b0ee21df4a0d81291a1e055c6ca454f8b3616741f78c1d1836308421485cb0a9d2a8627785769007200c95595ba938b166c92b476d8eda200a467c46f1c1d089e3658633044d229e71785851c3d1356a6488a709aa135c68d48a79c16136c68e487382de565a406c051023653ba3e6c6bd0b3a1aa4214979e8e2f50040574011a9420612002c00519fa00446ff8717037e16446ad47178022233a05bc6b10d7a014402a8504802302dc2698ab50b3653642778dfd29c63464008804f00a6337c6cc87171ab6056c07387cd1c0e104c2d5826310e6224c3a4880d0f0a34c408881388f9b00443dcc07500ee4fba38bc01100a6366403a8077016e2ad42778d190f723804a6c8dfd000a33f430f86bd0c1e166c35481a7037a14dc38f8d810b564fbc7034011816e2ad42778d190f7238040028cfd007e183c35487cd02621e8c3e987171ab606ec0de8cbb2a3e374438f80112f4221f64538aa08e2f001467e803f02621e8c04780b7156a13bc68c87cd0f723804269815b0e2e34c408893ff02721e1c900887d197603b429e80b090fb02dc55a84ef1a32056c26987b90f9a001467e803f02621e8c38b8d31022204e43c5877329b237f404c95bb19bd1c5e700800519fa183c35481b1035e06346e8871f1976547c00889cb0a7e271205bc00519fa)) (q (ReplayFast.packedGroup 6 0x29400388d901c226d41d3929f12590a6e0238ea701b603f47e48fe101f23944041804b1f7650fc690861d0c4e08548e482530b763fec342800711b226d41d3892d246622fc110d4bd05523eca06dc0471d4e012c7dd943f1a46036c0514007800e19cc7e440a381ba00ac01480a3014a48fcb4c840281b7011c753804b1f7650fc6918d2105da0ba417796031f923f8431480db2a8e3fec3398685287e0f6c217804510ee259c11084a323964fb4125943d123200cc4da83a5125a0674197829a8947011c025804d07fa5abc4d489b50cb21ffa110c87707b6551c02292eb080216fc122824b284a50f404684a32cca24644da817b074a07cc0ce892c800f012c7dd80471d4e3484691943f197619c40258fbb008e3a9c174827301fa0c841608e51008e3a9c152800300b20174a07804b1f7650fc0038d231a4232ec15282bf04423eca65dc2e92a5e16f49794ca7806a011ca764c5dac4e500cb154ab985ae0c0a406c0eb2b7d200e13983508fd712bc25e86c287eb11c4237919c821f03dc0758cd680c7018c07a810f037603ac667813100cd043e031800507c21af4354810f036e133a087c06301ea1af435f812500ce043c0758cce857700141f086bd0d52133a087c6bd00c600141f086a91571034600283e10d7a1aa42664067807a167c2ce938a80c703c407b8cb301ea043c655401180c6019c09c878b0fd60fd2002c2bb002203440b0800503f901be136826f04d231746d340058f36001403780d100221decab684b30976200c2218cbb2836329c65e880d0b1e347a65ec00500de12cc008858f1a6d329e002806f096600446608ca9194e160ca288cc2997748043bd96290161328e076956d18fb4ebcad14c07881e47e2415c41323f10aee07a801081a3001403784bb096600442c78d0280df20ac0028cfd01a201bc60394e90575317e2cf8d91279a35da62ed4e91af10aee70e82691b0901be603800510565ed4008859b1c32317465f806f230e13ec2608d1d288a53d2037c0d106ba317415d8c07197e004407a97b5021a382c0378443000a20ac00884c12a1e53d43aa92010162002c3ad406f802200144158e1901ea16741f784c10112543ca7a875500de511460d92010fbe1d6c68e95230016004caa580b109a611ecad04c5d8022001441580f501a25ed42ce84c108aa543ca7a83ef0842043460d81b72a453126a0e875497bf53e418693e6939b03f4b0042bb807200d44e6410d8f9a0434a7140d1905600142608bdf01a2004415d97b5189216446808cbf01ea06dc3ad810b1a693126002859d0d7a1aa441584c127960fbc2108011009a16447054c1b82161d6a5efc59f04b62f7c1378269045635ea5efc25b0b3e372c133822b1b19034600882bb000a5ed42cd8e1929f62f7ca7a8c071b8609bc0688e0b230e13eca228d1c81a309bc00880ed006a01340688754980f16440084bdf800a13044154aa384da09941358d8d29d2372a550c00d0469273665794e9196923d60288e02914f05a40ad8d1c9057538400847cd809a012c6cd448f99be383221dc59f04550aee0b4814982ce370a097c25b21b635da050ce1d2a56384a008c0050b3610ec09782bb002205241df92570782028424781bd0376185c30797b50d0a119470e8e251b96377c7098db5198e05ac135804d01ee0ab42258862891f301c050c0fb0976123c1dc80db013202840eb448f808612ec401861f0c1e2a84230422784b20a120a4c12f08760014259853b0576185c307859f038607140a4808b07821a14115978b08ca36d46638ddf1b1a0ab411344658b36544c4e6848e80230aec097843b0022001423284b319c6339c30b860f07820efc34294f319b11dd619c959a88cb1dd4673846510063394310860f0b3e1aa41dc83c119b61c7c66b926d045a334c1538a810bdf14fc53c44658086166c2cf859d254a530c029805519aa33842d588f4857704bc00282bb0eea0014008843b05761194214859d07de1af435493ca88cb10a42328cd72c1633642cd84bb199a17c413b8cd519ba0cdc91542bb8876001421484650b3a0fbc09780430c2e187c310860f009e03ec15d85ef096605ec23090e51542026413b82f301b117be00288a7025d0aee21484bb029104be21d8011000a333c15d842908ca582c09744658b3617ba097c0050022333c09782bb085211949f742278c42183c10e82cb1502089c53d44659a9e352c13580f719da058c01b859d08520fbc02780430c3e183c2cf827704fa351c6a1804b08ca358c2598461013200cc08381290efe1e048fc9633246e0cecbcb8d0e88cb012c6a580f719da00dc285841b0f9a2a8c415412f8b3a0aec21483ef009e010c30f860f0b3e12ec2608d6308c2106c07c80990066041c08a812f1a1e4394a6f815f04b60a0c13b82811a86353c6a38d4b00720cec07b846485770aec25d8d630982162c6b342bb9ade10746768bdf195603c460d82bb02c605946a791eb1ac50aee15d8d4324e2351c0258d6f04d200e402187550ef63124a048d26989349c46a3804f0b3e167405095250066343c0838465067a355a60dcbdf195603c46768d6f083a0aec6a182690072013c02186170c42183cbba86852f320b2c45f8c1b2a4a173c6874c1b917e32ac6768d272a0e1d940e88759096654725efcced17be055c0ac81651a1e) (q (ReplayFast.packedGroup 6 0x1e619c90fc8083447473982b1217100fe14782dc807b0fd4774846d1dcd006647f8019007a23b401f892d008223e417f88a4808300fc49683a90fe223e201ec019032a24b41d484a30c8e0e74b3d950b05fa0a543e087f11249006625181a3072a006432388d88033006425181a3072a01f401f807f0bea044c03c8321034200f448a96c9111d00f601e80410bae42dc738824d2235068601f81a08033068c01f80190343245c44a96c90945006625182fd1002068c496865f05fe22dc45485950c5a522c9db8287030221ec00c81a1116622d43fe8379086614ec44141a3894624b43e081a305fa0bfc4528801873a59ea3e0c03f11f1068e49688ed0fe20e9c471403f807e068c48244a3807e2412218c39b0641010e1d388b8807f00fc021855111c900fe244803e808700fc2448043007e120c49d4043807a010c22c403f91f222c447d84a302262184218803f11aa42c4468403f807e00f42a4819b0726075a218c8fb116221842518431116e1f04432885510ed1f063e0913f1152006443d443191f622c443088ed0512197c25186390df6165421891dd0ff6219442d913f100222aa218c43111cd22ae47596ed11c121862518639125a21844a388aa90c3218496b4947a5a2238a496c1131199246636886f691f700f4020839b1069128e47c88e5094618cc47644a391ce42f425188ea91b30a54a8548b9851e5c5a349c38d0d2522c636588ec915f0e4c1b348ada526227616f9734912f3ccc2c88f809113052c1a847d58dba1f52441c03d0086116445645cf8092173a43bc6cb25fd1f0645986951161128e01e80430872152ca9943d58ca218bca4e4113894623941ea87c10226239c48287ff8e2e0b7c9ba47c18946252c23d896a87ab1b341ea47178ac64ce233dc5c90d0916fe2b1865d2939128e01e80430aa211621eac07b007e010c03f83d509321c5a1eac03f00861f02089c1131215088615690b4822701ec01f804300fe128c33d87ff0442126428b84c90a76044c4c0896b13264754409885d26a22692089c4a30cf61ffc1108499007e010c03d807f0a2e132429d86c70d66044a19ac50d0daa1bda110c22100f600fc021807f099a133c28b96af111211ec2a8888284431ffc251867b00f600fc021807f0d4a1b1443b96af2712145c2ab84c90a76044c4c0896b134a264c3199346822721dc9c485572d5e044c4c5895f12ee4d1c2418221258e267a089c6f90b2a4d4442c885310ba16e43f492630ea216fc4aa895b0a1a1b54249925f27c61d1c26f85930dee4ab42ee85cd07aa056c08983348b7f18cc24195c90b7e263a43bc8890906572444a47ff807e010c3ff854909911ffe03d807f2d9a145a3e0c553099d1c5e28b8553099119ee03d803f008601fc44e896f13725abc28b8985099214ec24189b30cf6265c8ea880f0b724f8c1f989ad0dca572233dc03f0086126c9e486a5099916fe9a3897c8b7b124ca3d45b58c5e1c4a251c07b007e010c03f86cd0e7a484435986e70a2e1332182c6c1099d0bbe35286b3099d0b1636084cc858740dc84f429b82ce3d6a126c2b111490886319863b116d0386363949a81b70244072871723e1017e02980510d821acc1ad405b80a6013c313861b05f5015e44585691119001e0258047287e3eec75380db00ae017c72880e1000e1904a5e805b1f663fec02c824d1f91016607e96de800f50fc14d804b1f76038406d8007297a3ecc02f8e51089222bc4a082a90b423f2433d8ffa800f038402f8e5100963eeca1f94bd00b63ecc7fd80071342251c2d080592bda3f9a070c05f1ca2036c0258fbb287e1924321805b1ff6038402c8007128d038606d8649287e57b47f3943f00963eec06d864300b63fec324805f1ca2001c224894680bf015c02394f91d4d016e13b84252a91015e02d80571ca1016e02d82a5008e3a9c0258fbb05d208847e44057860a015a02dc05701b6011c753805b1ca203e404c82c501c2031a02dc0471d4e012c7dd82e91f920b4c001805d2911016621084491fcd015e0258fbb008e3a9c1748fc905a6000c02e8fdb05de015ca448e5080af012c7dd80471d4e0ba47e482ef05a6036c02b805900b6017c07093e705861f047d940e180963eec070824f2cf2036c0268649119616d445d42ef80963eec15282a7297a3eca070c0471d4e012c7dd82e91f920b4c02b805900b6017c07092171f660bbc15287c085df012c7dd80e1242e3ecc0238ea705d23f2417782a9054e39447ed8305839a07047fa858f1f510bbe17780e100963eec06d860d287e22ec45f830511961ce437388c3248217447fd4305809601342da42ef80963eec07092171f66011c75382e91f920b4c06d86130006016402e8d231a4219c4b1b864127ce3944154830481c3012c7dd80471d4e0ba47e480db0c2650fc6918d210b763fec07096370c8252f49f38fb31ca20aa445c85a105373f9c10ac4212bd90386a1f804b1f7616ec7fd80471d4e0ba47e4867311f5036e0238ea700963eeca1f8d231a42036c07e80e105da0bbc06a86292a8e3fec3428007112d03860238ea701b603e472880fd1f92020c0258fbb287e0384128825728ea08542de85bb1f660b2c7fd8685049b0aa400388be81c30a6c7f080471d4e036c07e8083010a012c7dd943f1a46093412985bd0b7648fca1e8ffb0d0a) (ReplayFast.packedGroup 6 0x39a608d964a9ccf5174a4f4dff810e5cba532c0291bfd298e5318a649c3f16248024e1d82c6059c7824e199ffa0cf48854e179ffa0ce48b04aaf864a2cd2556caaf0aba15845564aaf956e15645574a9585522382532ca6515292fce5f9855917f90806100817e9c1f03f40464e0ba0d616448ac4e078ca25cea701c0fb01fa0f2a700c05100a60d426ffc027066137f60298277011937960a588609ba7084c1164dd18aba4ac2110d0c704420a9c1588e6e844308847344dc3856237062d08a7a9b6f0214045832097b32f646d5c48909062f52542d00f0ce640a251bd5e70ac2157451b4a6d93c60ea44e74a6594ca0ea45424a6394c629b26cdc03b007200d473349e1874a27826ccc3a7074628326cac2ad13853606a5e822f06220bca6adc617092128f66ab8a350abe28f26abc5630ac228a2639cc4f18e534ce84285a120f52a262b1855d145529b654483a314d9298e1d383a514c534c6219853d0a511c2e21997608a4b17ec348870b0a49349e1cc88132e9d3496a7c81ee9a4315c4a184d1d8d86131c1f08004833b0cbc0ce83829a375cac0634d1988923952547ca79071a2cf244ec89d151d340e0ad81fc9a035b0c2654303854e0c0a67ed781074a1ef61d48abe860703a413282d90606486c3de4ce981da50ea671c27f04f60b1a46cc8d92ac5239e0849518900b03c4ad146f38da215742cc460381ea1bdc37988e7100917fe30185ff2e1d337ead28449286d21ae08881848fb315741cc87272476204c9d2471d89de1a6e0f196488d1b0e9c9de40d381a607ba1ccc55d10d64eb49c38399172118fe275857487330e642ae886b275a18fc91d865d18d518fe2ae886b275a217429f868c87331d042ae886b0fb24eb466f863f0e3a0e2c34d920507322f9266fc5530aba21ac9d6853b10ba1a36902872724761a342fb870d18d53376b4b876e84e309c4b4a466b827a47f4aca45a7aad6031a123c2470bd24b0a127c14b239a093c33593ab07fe0cac06b9708846b251c2d3823499b70bfcb344c598dfa316266cc0c52cfa4d2266bc33b2875335631793c5151d334e86f90d50b5642b265ec03b197a45b265fc101064132f601a803b006e3a040e38f76997704440c14c818676566a3dfc0ef04be4ae43df4675a79e1e9c3bf941a8033006433a48f5803223d262ec0192f1d312600c977898130064ade4c0780325ac25ebc0192d6920b600c882c865700641954ba5803258fa574c0192de9129e00c84a695730064b324a578032599a405c0191015291600c960c906300644184a2d8032530a4dcc019269526d600c93069367006497644a5803212924d6c019251d26a600c91ee82f300640bc475380321d4a21bc019086d127600c849c8f4700643d1484d803221324d2c0192459268600c9230933f00649104033803200ca046c0190119265e73c82a92191264e57483a9074e2e92054c0a90881263e35e97590009262e38196d28a6b063c29a49858cda19a41294981a72e5a4a4bec15d026d25de2ac934692df03f4b9c48f9809a23e246cc33d11b111de2b2847684831be4120496b807258822efc6c90bbd257e2ae8bd68aab1554604495b8dfa4efa1bcc04d06f12036023880c8e2b18ec38a450780a2141a189c61b24cd080e18982028fb7197c3ed48458ade21124aac6c725cd044e211811280b30ba402c494b84ba57024a3c0e72a59001e024800692770774a59492d8ada36da492c1eb2e3d181e37e8606922f0a64b2f49158c265b52485c6fd2d39241601d957080ff0064215828123dd000e22495fb0eca02c4001800f00fd23fea9e941291f70d2499148f981ea301a451c4490fe1226e93492fc91230c344a74645904a4b64a3740579146222c02b847b1109015e4458057090622622d1c57d0a89015e4488645113e18cc36580570872222c2b1805500a6190422d83e111364ce443488230b4617242e6974711251e0e08481590f0523ce12f9317157123ae224908a8c8b015c21c86452bc25a9c0da948c91cf05a40b386f680af15ec02b88e691cb11bc7f6405791d6015c44588e511db223429f889e91d7015c44588e5111a14f4946888491cf15ec4cd89750ab6239429e853f12a64a344df48e580aa013c77c48e38236524c99348e18416317246cc2d504be481a46ac4ef26e123460b8953d282a05340a984fd28b9233600c832b229522e600c925924fd22de15687be916b158c2ad8a4486f3104c1bc48b3884e505a458c0351891049e0b18127249922ae73a8e8f0de23a1a454c275042e0cc49548250914b105401d80f502ce1d5244ac1e32b99223e1e89588910700d4072874890f75c1c2bc48778dde13fc282814b0af521861a8939506a9200636886d919011ff67b58f451d263dc42d58a2c8fe303b4ad147c1882a10748cf4647806e00d471d460b8daa1434a4744a385b20b5c87d44059d9e3b2416a8ee087eb006435d860b25010e760ad81671d410e561d38a5686f300e49dc42dd83b6576a126c2c72bde0b320d1c1bd036207ba0d0c01900a24af2089c4f3298e00bc202407f8076112420a932a80fb183430e82ce80f70a24b94401d8d6a595200cc01911f2120c473401b8dd24afa00cc07d00f6006448596dd06de23fc4708113003a094439f88cd003617b4af588f302a208cc476807d00fe17342f88fbd2152)))) (q (q (ReplayFast.packedGroup 6 0x3c425f4cf8d0c323ffa573c16123a24d52415c04d10552a6e26b95349353392c72e89738832173a4acc11b02a1215e0b08833ab1a04aa3fcc16328a604aa3e2cf350b9e3eaa183c1612ada306c3bf80090fda0f8a0bcc1790b120c1c0bc8d070b22163c70d84b71c451c067dd8764860f05e42c48179060e164470d80f502c2563c08483571a4505e6183817921521c143818d6d1aca16046b4870101e203dc6568d4d036e07241de8d2919de3544b1587790f0a31cc26984f310763442380cd6d0e02344427992b28e031c043e2841512e51f162e784b719dd1c0621187030e0212dc67783571a2218640be8d5104d609bc6a689a91ae1186628b84d32a690d5e21184f3061705cc28b430782f220cc18385890b0235a2183c3570d5e1ae43828703106631cc28481732e92134c42b817921521c1c2c48d6108da25641858ae715360c1c6a8816319de072c0d98d591aaa34a41b9949517d10c1e38186190c221c041de87431a9a1a1433884b3050635646ae808d2b861fd422487f9195a1f1407c830705b23342573c1730e061c0412d808d0e861d4c2598d4d1aba097c13287f5089235246a28cad018252f254dc46d0b122a6a185c7070e02038c9f480f101ee02346568d4d039a53e46aa830b14e92a6e207804d0e921fccae18973896635724acc7050e0625642ae89729067215c1ab817921521c0c3808d6d1c22163c07a804d081e388c41983bd1b92059c4d48e2d04de496c01b80351a0e072466249a98cfe1d0a419ce11081e013438186b90d5e189430c86110e0236cc54d8dc9076605f43a184b70a2e1a1468397490506058404689a904be09946d08d8b106652f254dce11081e01341358167135303d425b84b31a0e381460d80031a7606dc662485786ae18640bc90a90e061844380842b13520d5c289817921520d5c1de842b084e215c9598d6d1c0a38b42c7803b1c4637240b3826f11f21dfc25b812b1a0d0d5e0bc86b90d5e13fc9598d6d0b22386a0bcc17906ae0f041df83b91536386c6ee858b1c4606b40e181bf1a2d05e61ab817928521c0c30c86110e0210acaea8742953705e4382870303fe28da1abd2b502f305e41ab8e28951311b43fa435782f20ee46ee870503fe42b20bcc35702f2076c0d68dfb0c221c14383811b034a597401581a70d721a9c1e08ae715350d5e381870106ae1d0c35d8cf907160d5c35c86af2e92431c0bc83c115ce0efc38186250c32184438387010d0a2a2407f95531bfa096c13e835305925e8c7498dc91a76341c6f890b32dcd3a4e38287071bb315742b18d2c95130e2c38287030c4a18443838701059a5e8c68b8a890aba158c0a58d2da90a315a68bccc51b66372469d8d071be20ab40b1838e99f30d5c0bc83c1218e2b9c0ff9383077e1aec35783530e06186430887011352081c6fe4ae78e061864308870115ce26a6342874286af37ec0df8cf9218e1ae43579749135207fc6fd81c319f2431c35c86af2e921c1438187070e020d5c08189ad011a5e8c13c8273151243746628dc91a76341c6d082b111c126a66fd81c307161c0c31286190c221c1c38083bb059a081c04689a506d626a267cc6b90d5e33e421096c499f31a9c7494ae78d721abc215842509fd05e668b8dfb19f2070c0bc835693530bcc57397a286af0e2c3128611059a1c1438187070e025e8c0ff8a891c6105e668b8dfb038633e41c586af0d7214242818423218e5d2438186bb0c4a1844383870102f226a413c8273059e0d5cbd189b515cd345e1e08d2d19f2070c35c86af0a06142486387030d761c040ff83bf1a2d34b669686b90d5e140c28490c70e06186430886a70e020f041038c09099e1d0c92b85e90d0934b667c86b90d5e140c28490c70e061aec38081bb03fe0efc1e08d17840e0d543a1838b0c4a184416684230e0a1c0c30c87070e021a14ac18dfd05e65e8c5448df10442298a67cce2919f20ee46ee85811bb133e626981bf038a06b467c8d171a5a056408481390f0e1deca044e29ad7237ee85a8e2895cf37ec5738e30a18f1ae4357816f02f6140a85ac5811c6142ce19c83371a4636840b78dfc95cf1c14383855d15b22e7c1d48ae695b30e941d38ad8a15b1c0c45aca89116a28d2854cd750b1238c283dce8b234a409404983d119bd117e307861f08bd35966b685851ac91dde23795bb0eee570a822c04d0096411281bc26704d642ca7f6cfed206e09b412f90eea06f3fb4870826322253fb6130826f04d6439a7f3c26304de40fa7e4d04b04c241a27ddc26f2d3d3ece0f484fe9f030ba4128c27304a11f7659d8b71074e2b121c7d40906e61e043ee838e93fb4dec01949d593fa0ea44ea4f778dd614127b5c55d271e1bca70fce1f204d3d6e0b1875a9d0b3d6c74584471d093d6e224844b234939ae769846f22652486490847108da3bca4cbc415000501060208e6b132d1a461f580328cc318ec14486f9086a19847ad87fb1022216c950869119313d6e34e868f24d53ba60a182009dcf1c5c16f8c989dc3013c9f38099086e0f7c0194ecf82025aea1fac6bf07e91a4e14586929d9348348eb8325074a520a0cbc19726f53a8631d97189d27126428984cc85730ae4740c21104511f7e0b2816902d63c921fbc037283100563ae87f3002902ce20683d108de02cc1fb876b8fbe1daa737c2e925e5) (ReplayFast.packedGroup 6 0x3eea05cc4bb084e02e4338839b017603041ec808702fa0f0c8ae830d289a085499a825301ba3d24415c0f510ad048e3cd80f503f902e61f08005097212b425987031e320bf48b680b905f21b9c41581b502465c2c1e185092e9615cc9ce81a4905712b48b682f909a60f6478c93e70ce2109c25984bb03a607bc1d9850909d657d443c8f4706033aa407981fd0f361dec781882b060257a2781c00b012a04a478145098dce50f42844f479e8e042408886731e353d1e43c80f3193a539243cc1611e8d20ae07981fd2bd21e6c3cf82ff05b21dec43c882b2ada3c327a7c15b254607f2754c6731d51142692b85089e334f9c1ec83e1000a12e425684b309761c0c7c7810101720be43738f1903a6048cb8583c32e964e74b5481a49e330f647c7810101c6020421384b3097606d41d98fb70c323c647a783391e993e3e9f383e1000a12e421384ad096612ec06389b324aa5134013809b2b3a0ecc1db83931d5e46ac28a898b1c8a0cc412d83331e323f0478496e71f1d3c6630c943b1e3146ae0f785771e210f661ec82fd0ce25a148d591b7073603041e1817d050643528dbc67123565a141f08005084e1c0c32591b70b4e020c2fa4f299e523cb4792833913fd46de33485eaa3570f6417e8427235609b4132922f248a40ec0be94bd018226928d5c3d9097608547a851a58c1a1ce28b6c4272c2940b617e867321de40bc7d59003210a0ce4b734f5181ee390633991a487b319c41ec916c930b096c2f98e4087b3096c21384bb07b217d4032825b207a4914816805302fa030404643d984b60f8400284b9084e12b425984bb0e0604041db83bd22ba3904a2681d314ae3d44039809b061a0adc160898528ee18a41ec8032a05b019482d903d297a40b2790c2810be53c7e2e78f249c3b3c7c7828e1d22353c7e0ae85cf1e3e25ac790516d891a12ec8b68f231f36122c2e7516d8ce212ec8ae82151c5246928aec4272c214306136826504d645b48604d499a92506a829d245000605748174fc39cb2414c7cd92390bb539368ae8e3f0b9e3f0c72649739e46414c7cd897320b542de8b690b69f87173c0018fc2a34b1f142079090a33f03c4725519d9ba608b4869c59f0d853fa68698fe9007256da8b6d2531fd9457620a841d225942de133826f216d454e3d186c2a27700ec92d511184ca4302877cf230ce63cd285fc7c50ce6392a819c58f22212ad68598fc9205e03d48198fc1215e444c0248ab4a1673d343398f5ca06719cc2c7915ca01703d47e090af2226402c0248269083a306a817d04f0ce641a280ec58f22753ebe339841d04de3ce42e78fae9f8f03d4339841d1c463ede2c78fc69c47099c2e78e228fc700e42d084190fc51cee38186c32d1e18a410c873a9f4301340258fb69d3f012c0238e9e935326a479dcf3120d209a481749a9891a48e43e2901d1f9226a42e78f3a9f2f163c8a94f7da17e09a48ae4f3f82ce4dda79dc0031f41089691c8fa7044a3eaa798c26704de40ea758d50504f25b641154e91809243ba699cd3320651ea60298273011908967cb8f991f42082c2d08447044a1ea41f34d51882a10742078d509c7738ec7ae82691e7538ee133826f1e7d191e72d8f310c8e3a447828e3b1e4a3df479a4e5b81d603d474847019c6a1c04a0d877f0ece45b485990651cb6571c758516da13e3af4ae38e628e0338d43808e9c9c83096c7208f50a2b34aacaca51398912120c49e51358b1250e27d9cfb30a09446e2e790e121df011c74e50e782c605948ac4f499c522bbc7b88e9905b63d22870c03729fd0a6e3ef829aa07b3c8c81e905b04c6392a392c72529f1356e6ad8738a1ab10ac2f98742a18f03c407a8e649c5319c471450ad84c2550a7f3c41519bd3f260b1816102b23e727a8cfe71f91176e0ae80028bab178c2ed85d51919383e0278e0e9147403c73988a3225d3916ab480c69c7f3d5471f8f4d215a3d42720c053011938e67a38e411c8a38e4723826f00761064aba48dd84162372856c16704de1064001501da4723c947828e3b1e6a3cac0ae90aca02f0cf4acd482ba03a20ac80b4ae393c22b8a85ac41d081e46da859c41d04de173a856c26f000542a607a80f11cb138d607a8e349f7712242418a1a9c6b03c40758e349f0f127426781250d21005620980149c97416c7cd841d0b9d1c0602380371c963eac7d38f9d2b8e058c3804f7dab8e1074024815d04de4ae27a9c58f1f0d3c4e2c78f12956b042420e8ab49e8f059c0ad8f0a9e23163c2c491389d4b16ac57c4e93809e03e40464e718e06054c0a786e924b139769c494f89c5311f42eb975e9c473d4c2c78f2286f303ac1bc4e1b8b22163c89a437982560de43bf4ae7a0b63d545738e709c2310ac28b44738c5e1b1c2394dfb8a7e470a6e4c6110c4611826e0d2cf0d964f726d0c48909062a5a6cbc04f01aa0232668c16119a117ce2f9969b011935c632585a69acb103c8d54d6180aa108404643dd89d60f726aec37317b135467be933b1ef135362c78591237535260b0958c9a8b05c41a4815091b3056c46c4d2981e63c5479f8f791efa056c13289049a2f011c7524d1185523702677ce6301de33ba683c109027533e67898f6d11b23d1a677d03b1f56398c13282a9281a173a1eed33b08020f742674cd182ca05647d240cf9b2e033a656c15b02d2)) (q (ReplayFast.packedGroup 6 0x163c1f19037225619cc7f4423d8916261207cc00f109e0f0c1cd86710e06005439781c7039a335c9f380f9060a5a1405c8d8105e6263c3558125047a3024749840b21aa26161e1839b27ce110c0e381cd130908f6045823d0a2e13ac770498f909e003c3978015078607341cd8703038e335c9f380b905e6360422180f90132013c182898f1f0e491c11e85171c2230242058985891a2ad44c281670b1e40dc70e86731a52173c7fb4e1d9e3e387266bc30505e233ac17b80530c42189c04e8299093a049401983df09d60be422d85a6909f003cb428015109e072425e84af02ee04c45ef94f90e061cb403386c3020219c4186831105d2435499e967f1e520d44241848d19ae2c9c7a6858f19f23bc27a6cf8f149a089266bcd330b1e335a794c48316bd3bc67f28ff70b423ec267cc339067a43b266bd14d203243ec66b8fde949b0ce419e903e947f29345258a3f148e14fc4934bdf83de3c0a521c1ef1f75237619c943a909f0edc0e9855117be0edc0f781d3099f15447dd449b8bae4e32007c015001e06bc0db81b501360bbc9c48305099e05f41de943d0e72183430e861b29f23b3422d81f7093614c40d288dd06d6213a46ed74b06de51b44d944cf802a003c0d781b705de4e240da83c30e720404306861b2d82116c7dd43058d5a0c12151c2a3093f00b40d2449b893e126cb72400f802a003c1d984cf0aa23d3201ec4ab096a00f2267c1d31e9a02e41c283012cd64722180c4af097a00f6a1e817d0e060dbc04585170dce00f215cc2f104ea3aa2007c301001e0f0a009c53d0a86290a007c4cf02ee12bc25e81c9060200540f98f4d018a02f49fb844303e650f408086710572004c05c8385001e056c0b38fd30b023f42007d43d0e0619c40078db70a2e1ea43738351007b555479c8402801f19c42f582d32cf20c446048f29001e17542c480070079003e07a81fd0f361eac46e83e3001e0f44af48ef091bb16248d3403d81ea07f43cf925b2b7e00f444340b98c2a532a009c0b91d22004c67c42b9820209e4a5e82b9064219b4b2c4013882a00ec22186710bd612347c78f9302ba23743aa932b0f161eac009813707ce0ce46994f93a0ce16048324f8f8ce217ac79885d520d13d360f98fba9e831ba44304f2988162bb42488516819f02540674dab824a1e8a267d43d099e0c040e992030aa23ca443c80f503fa1e6c3bd812b0ce217ac7148dab1ece3c6c1b98f70899f0c040e986712d0a15442674f398b3a4b2a794c30103a61544b428f29287a480c33885eb1c5236ac83b900306e64212794c671099f0f0cb38943d0056133c28986e708065552267c1010c96133c791cdb71bfe145a267c7030cda4e2435885a6860300540e381cd05de50f439c93890c1a186c0f993f7039a071c17783b7073619c4a668f231d5e21e40fe879d060212642899555099e100c356803106aa17ac11682591e7a1ff47f6848b0eb10c060e681f327ee071c43c839b0ce20be44ec80c7005610241804f238ce23abc2f5873a9e3f40cc7e38fae9e1321e47848e1c9e271ba472e4f099a523a7e97c879b0ef6506cab68f929c3b44b48988f552a9a40326e9c42b1d5e1cea67ccfa70b023ea2008c4db02220042492cf9b0ce63eaa46ec15d2b7e0d6481a480d901a3a6239dc73b21dd1ff60248e9e8e7748e492290be843301247d04121835e387478f40b9a11a160484540158e060f8425d84b3095a109c25c80050172031406180bd08a2115c3fe872d0e5e1b0cb36821906fe0a8c00a817d134a0ef41d982f1124a074a00ac0b9018a02f41f080050e061ff4397966d097212b439686c3043212ec259837f05460b4c6e9801507d6115c228887902420f0c0da91d30e76013c1768033020e21e407a81fd0f321e6c3ae877b025223742c78cf891bb3d047a68f3911ba3c2239dc2f11d5e014c0f7803303fa041c3cc879b0f0a1dec0948f130272134c2bb41218e061b0c1db82e50e7604840e94f198b1e19cc47c91ae8ffb109c25687fd02fa142428b47fd8976005405c845708a20f840028427095a12cc38186710a12145c04385f50ffa030c06293f703e606d41e1954f06411ff6a1e918710f2151422b8451018603141f080050e0619c40fb830107860c8433696792d1e59b4b729227020e03d40fe87990f361e143bd81291e261ff409b8339067a3d0a180c1f7036a0edc78880f303fa1e6c3bd8301283619cc7a94ea9a87a19b4b3c9318802b02e405e83e1000a12e421384ad096612ec3818f190e5a1cbc361966d06fe00540be83b30a2e074cb8585732ce9005605c80c5017a1c0c1f08005097212b478c872d0d861cbcb368219097612cc1bf82a307d6115c22880c3084e005410c8427096612ec338808700e617d4019812103a60edc725c48d130b4914791437f87260dfc0e940158ce2145c4c2857309d64fdcafa80151d5e3904725401585a61ea439d8351020e00547948f04802b145c2698fc90c3204a47d58fa31f3200543bc48159d5e3aa21bcc81520ee3acc818906f1f920de278cc4ad0a1202e421384bb0ce2145c043817d0bea3c627a3c3371f313c66062808708ae114406183e11e320f0c92281b503e64fdc7578f23a05a392e7258f229e33001438186710642553c0fb8f03890627a2754ce41207902e621384ad0172145c28483d98ae6) (q (ReplayFast.packedGroup 6 0x421482d82d5209520562459239217e43ba406c4bb09661ff61d981d88f8b19c42f587c48e0349e49c481b105dd191e38086468f8b43042ea9113218242da3e0c15b02ce3f043398fd48e7719c42cd85eb2ee9178e07990a8891703dc854400f801e19cc24540818baa02043ac4379801219c4a1e85eb06f2154425b84b3135221e471480f503fa1e6c3bd812b1c763de44cb8e468bb321e471a81fd0f361e7c3bd812b1c7620347bc452f806e00e401a8e3c8917416c6778f34890f121c339852e86f3126c338943d0bd600242ec83c303620de42f1830505de0d549c496c10106038c12b873b1fda122a2f1d43d095a14248c385e30ce217ac20086731e21178e33885eb248a3d44007437980120de422c8fba86f300242ec8671287a17ac24d83c303620e4c25684270a120de417c91870a2e021c2f183ef285647249848ea904ae3fb42e988148bc700acb3b45d98ce250f42f58009076e076425d84590bb2178671484008b97172c2eb8bc68bb319c4a1e85eb1f1e38a491c8d9b210a3eac834848d00920ce4969449b8012176425b84b3039e0edc0f98671287a17ac24d86710bd6120407a8e9f1ee23c6c7ae88dd1e2917660f9943d0012074425d81d50ce217ac1db849b0ba719c42f585cf89021002245c5890b1e122c7c285cf1fe914be92290a91f86413a24dc481090f48e482d908f1cc63eac07b9052880316242c791c086f351ccb67423d800a0b1c6598da91b6a370c6bc40158ce64212007d24521de467c72c4009801e1cb4004817d002a09ec1b781219592494c1ad4015801e00240be83e70ce20ecc1de872d2d0a005438181210886154406280bd273217f41bc805304ea0dbc1a296ef047a12f4257813122a508f619981d3090e08f42008eaf10ae34a47aa448783a608f42fe85d5090e19cc241858f14ea445a243ceaf1c8225ca240c49b1496174452343798012048400780150aa202e41de872f0e5a5a1417994f906f206bc5ef43e788464bda1bcc7fd0ce24e64b3f817d0a160c141ad836f0116096c28b884b0ae613ac40a8eaf06f23d4c0b083ce86f3126c51f4121801e00240be83b3077a1cb4b4280150e06142c09080c10176508c1bc805304ea26844d2836f1812144c99b8333068a48f4164860f07ce53e4124849d07be1b0c25a84bd03a628b40f58a3f0936100407a88571ea51006877959b1f550f9ea11872f27260f640d784011d5e38a442b8e991eaa3dc416c8aee87b307bcacf857686f300241d983bd0242508c05d800f02fa1cb400a837907b2145a1bcc17d00ee022c211836f06b61b041ef832a824319c4007800902fa0ef439796850e06142c1bc827506de0ccc9cc864b07ce021407182f909a6212c2759335024215cc0d781b7080228fc7a7849b0b1e3fda200d0ef2b3624921f3d3e7018e169c04e82f721b50de600483b3001e1cb400a8121035e06dc4d9830506b65d2a090d3e7148501960be8b1b1c2213ac2e34009801e002411e806481f3103c3e0406581f214540ab8073010e0224007872d002a00240d781b7060a0d540da83c305761cbc381867100ca0a9415e82b705820c34314923502424cd412b4121835e3cf433887fd0b8e483c09080f503fa08943cd877b02563542090d239024102062ec85e10ba63232032c1b5035e06dc33883c302020c8452b84432d0a02e417d94bd1e7a17d403280f503fa1e6c3bd812b1c76020420e84151ef1062e7be826704de435a040c1fd0f3a496cafd80471d29019633894bd0bea06bc79e81b7017206d4182931508860d543818e9124723c0c0c580650102245c99a8437247e0de405f40818ce217d4a5e922301010de61bc8f310bc641a21bcc75521c21f143d58f2b0bae0f9a032c0651cb6559c07587f91d6a0ce474e40f9801e002407c823d83d64fda112c879044903e6338800f001206d41e181010e5a00540d781b7060a0d5415d872f2d0a1c0c07c823d054a0af415b82c1062e0e4479e86291812435429785fd24261ff41bc840b024221e407a8225a4b607f48e88e3a824306dc7c78225091a04821bcc5172af615ccb72423d8ce204040d781b7060a06d452b8db706423c8c05c87a91e42096c13c857309d64cd476687fd1e7a08f443c80f513d2120492d423da472020207cc671001e00240da83c302021cb400a81af036e0c141aa872f2d0a0c3498a831114ae302486a8443017217f46c082fb1e7a4854205808110f203d40fe879b0f3a1e7c3bd812b1c7657ec47c8f74810306d40d78f8f06f229d47968fc9090e446a004c00f0e5e5a1400a8703109e03e4a7c823d0786071c0e682bb02ae02040438089073619c411785f51c963abc6b8844303fa1e6c3d58f3d156a122c2c78985206e002492d423d801e03e43968015109e0f0c0e381cd060a0d541cd823d0116102c21593371ba608bc12b8eaf10f23cf43fe8fed24b508f600a800f109e0f0c0e381cd0ce207bc07c872d060a0d5428b84eb2bea4cd47dd8443018608f412d92151fd908f61e181ef038e08f4a3a87fd102a3abc43c83cf8916120c443925a847b0f0c0e681c71c963abc43c8e1d0ce63c2207cc00f109e0f0c1cd81cd038e1cbc00a870319ae03e4044808702ae14541e1839b27ce110c0e381cd0e5e19c405c82f3297a17d411e8401079e392c07a81fd0f361eac4c2cab50916) (ReplayFast.packedGroup 6 0x1ba48e48f130c2e1fac0e7405da89605cc0f3818d0572017413d836f04560b84108822f24da0b340db884e80bb046ca258357050a583c39c860d0c3601742e9428580a20d1c8e4861d0c36086c10940158102000ca25967f02e60ef438183e1097612cc25684b9000a50541d9836f03a609ec0f38014844f00dc10bc16124b500568c484870802416c81d801520ee0c0c75e4213806612741ef4081800602042778213000605cc04084ef050a0f0c1cd82f928a2085cb2495452a7a15dc013854926ae031c0e842178102000c0b984ef1c220a141e1851708160f9c2fe872d08061c0c0f68217097a12bc25b8131038e141c3e286c32e7a366c71a8459069a0bc4004884b24b6059c7148aef229e444c16c8ed4842f020400181ed02e613bc70882850a2e102c1f385fd28a21cbc2018f3d0ba6154405c82f7042e0ccc0a89605020e00247f6848d2312121c1c4925b2c7a058485942178bfa12348c48487042e1244113858f1ea64df48114491a48a38ec135826526fa401a113d0ef044e40ba10bd01d042d121e2eb85d126590a16001808109de0edca28828508c359242bb854903a50a160018173010213bc1db851728a21cb439784030e0619c40f68285096e04c40ea973d0ba6031405c973f1b6e23d417d834d0fd50f6629f854318510a160408003076e514400781d2844f5b9c8014217890e416a040c2850006085c10984f52712144c24c817300a21c0c338943d044e1ce404094bd0c1a186c02e919d045e12d413c884e850b000c10b821309ea144c24c817300a21c0c25c82272339084e0b985170116494c115802d042605443748352842f19c4a1e85eb042e000c0b98285096e0d5c1ec84f50e72183430d805d026211840a68491035e39740fa44919c52134c2f0908f1cc6428c84f9091089a2a22230c14b1f750f660018357050a04c425b84af097a085c0b980510e06053c0a886e92cf24724170861b0c2e116c1ef86c306560d340c681f51e2607541db884e871343bc8228f5b20d10a16007821705de1ce430d860d08b6174a113c39b135a0f0a10bd6850ce250f42f583d9000650f421384b3097605cc10b818f03a2074c0fa939f065a0e241db82271d25085e1ec800307c2001425c8427095a12cc25d817300a21c0c23084f50296262c0a387391e720cc48d2861d0c36085c1f78285103a12442418a748923121c83b882b1ecd121e2418b5f0bae2d921cec5890b1e45ea142c3b7050a0e7404644618006100e213830a87b319c400183e1000a12e421384ad096612ec0b980510e0639c427984f513165c2c248945d0e720d348d291fb0c3657d4b7283b7050a02347dd839d81861182180d76714f504866078c9b191d01762a8845a807b058460d4009809a012c0238ec68007000c004817d04f60dbc37481208013000c381805d0e5a002425e84af007a0e72004c703000601743968009096a12ac180839d9d620f0a180c05d001212ac25a870300061cb401ec39b23390026004800300ba07640e88393073600f411685730ada03e6014849e80bb03e424d81b1078603e425b84af097a017400180090e0609e4758822f0dce0be418684592d823eea07cd43d0006002424d80f90a261b9caaa8403006208ac1168317044b0e6c1e140f9807a03e41e1403d873600f4045822e81f309e41db822b045e0764014802d296e0c342a488c503490206215929c80db08ac3b490d280bb000c00484bb096612b421381d90a1200f628b8087073608ba001c003001f15442e940038012000c2ed84bb0ff9000e007803d0012000c25d84b702ee07541ec805d07860f9c338837901f227346cd806d0b1e062a036c06d02b6059c1ce8f971fa23f34727846f2bed01b6aba82ed24b50176004803d000612ec25b817707ce1164338908906f217f47c783008007003c01e80090ce20de40e781d90aa212cc1ec84870aa614bc03684eb05f2580402e8879106638e40fe85d90f3e10740018ca71d2901b643c83c30e0619c42fe806d03d603f4afc92e9061a0ba432582192a9e2bb46bb846521c23422036c52f0102017602e806d0449020643c852f03fa17643cd879d0ef6509c040812b00923c3a243c67106f226a21ecc0e32c0238d2176c04d1a2d003e01e867106f2003a051cfc91e0a0574792400f87360edcb42803d0e5e00243818671001e1c042a884b70372192c24385e30f82205457390c1101a108ca6c84eb246a0be431484072cfe1c0c1ec82ed014520563e086731c7e3934137900a901b366c07c8fe9000656dc72947018012003c2edc4590ba7120cbae400f876e00f400484bb09660f74007803d001212cc25d83dd076e174a1eec4b9084e12cc25d83dc801f003c3e0852f15ce176c13591108bb73c643bf8f530b1e506c7fb45d38ba609bc1368269215d174e00785e30a5e1f04339841d20663ebc92d8e23009a3f121bcc42b0bea57d404383e686031234714908f1cc63eac2ed9068807b00241bc880d07660ef41808551096e073c01e818f1f7500f625584b5096e19c4a1e8b1b0e0600f437491c90c2e1b0c1a285d3058e120c2c4848904422a5a2e9d02b10290c06338943d163607640ea8301031e1c04b29936f08b2174c4254301895e12f4338943d16361c0c18086e92cf24724306861b0c2e118c3618345109f1784425ce2915de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11647428c392c4a2a94199814b01aa306c17f90a11e9e3fe217fc87d05fe2bba61cce8508b202043974bdf93420ec44d08671273226841d9851302fa1cbc3808bdf13331e7430c855709de26647e54c258dde55524d0cc25038226824ccc79d159218642778998934326841e54c33809a011c77649a1984a2684338839f038230cc3a1866d185f53e46144c25985e06f46124bbda5122d7e5af8583177930ce6198742985f07fc6174c338dce5ab2617c9a103a130a60f784ef03e9309660683ca820b04146fe82f298431b1cad54c1b9f963d3c82e4c15a24e3f2c19c9114934330344d04c0f86723d3a606c67100060e7c3a14bdf8b062b22435c09510d52f4619c83371f712a1651f8a848eeb3cdc8358fad0eea421a5dec58121492d7e2c790a4950b3afc9fe8e648f8b1e7454287c512a250242258b1f81e231f2573d16123323e2c3ba8ffc9593471c8a04ab59dfe4ff4746480d901a3bea4c9ca891d1211248d1437993260de460a83a317a10de64c98b1e860b0c141bc4a97832a2ef2544c44b088e3a0a523c60d0c2a0bca521d4bd267a0d4a513c32b2d4523ae07a80f720b119ce88c867322fd18b64758e5e8bab18b43188a7a8b9f27e44e089f713ca3a844e74379987230ca0fcc6710006173c0fc8a4706f2290c0e380c5144e0f1a2e7c3790baa07e425b8a9686f3291c0dd81f9948e07e40018379151256049809371091a590a0fccab503f10b86215920e83f307e4544867100060de439885eb0b9e0b8255ac1f9099d2a5e338800306f21cc42f585cf0e012a26523837900061cd435286b303864d6a0fcca4700060de40fc930129f207da0fcc1f90352291a525c0eb01ee3b4a0fcc00306f2291c52581f894af03cc9be4a4ba60253e2523ca430aa2000c521837928561cda521c5d51f752766380848b26fa2a123cfcd191fd5175600183792b024c040ff85d5091a5b040fb808313b1175600183792b024c040f981f502e6054401382f901b9115e0b0815b1e2d0f660b081671ebd0de622b8379035e0f6422b8379036623721ecc45706f206bc1ec43798baa19c41bc45d588ae17540db879e944f09fcad793971d9d26663398ffe8f3f289c00189990bda1e7c2139429090247142c790a6944f3eec4ccc5d508ae000c0ef8a270f3e109c28b817d1331289e001845703be290c07a8e2910ae3e322eac4570baa07ac17c93088bab19c41bc83d90aa20f6422c84270a2e05f41f5800308ae289ca2885ed181a1752513d429035a191e213845884ab09549cb82528bab291c2ea8a270b1e191a523d19b1ffe3e343ba916293b356bc70145d9896a1b0a1eccfbb2d0a19c4001845703be557c17c870307b212ac25a81b9078e0f24ad7939727421ba41908eb100f90f662b8845703be19c400185ed13b20f64001850b0bda17621ecd0a1214e28fc1ec4a439c52429a51fce6508964282513ce8b21423fe47c490b52889287607380ed1c6d27f62a1853d161126a68938fcb21d2405c7ab49a1879606ac1e24999836a0f1a4c7c39b03b126168358fad067641324b9ced10fe125460ac81631fad24964fb891793820e344f2487990f2450a22bc5d323a6115c2bb48dd8976116245cc6a90d7e1af425244578ba61544aaf800308ae12ecb3584592742071c0dd95af078d115e2a8870305761e7c21394290a2e07440b9817d08a2115c0f794f92a9e0f2a3cfd66b0f3d221e0ad81671fad21e687485ab2265213e25d81c708b1212e19e833b22a120ae7f18fbf066e3f5a40ac26121e917861c684a887b304841ec853f0bc120369fe8e8a8ffb254429e89988faf41ec8d845d98b1e17623e2ce730ce63a3a3e0d3971e811e763ce8f568f3f0bbc399479d8ce63e32397d13d0ce6471224fcdf32285004e0098a270a7e2872202c03d1ead0b3e1678405093e4482380d21f20b90bde17b84b5095612cc22f86c285ef0aec17b409b8136031a2f1c5070392117a2f0c5d11849176ea2e939d02a11766338847d0912120c60e89271841141e307861f08b512e6307861f08c5100e2019076895b10dc3488212894752dc0ce89fc893f0b6c871449b8d7e1af46d54491822a5cf2176c04905d912360b98958890f001467f8cf502ce2412230c2811c1d0b3e25184048583183c31082ce856f0adc1608628880719cc82844018c264dca1c4c60d2df10c162eb85d1185d028e43c80a28607108c20342f7a8421162170c481213e160485140b3800a5ecc6678d5f016632aa16cc32911710ae614587d6850b16542cb8c9084230844116400380063c0a087c35506560fac182408196ae14fc5a640658a7a2dea02ec483176d0056b3c8f40800707fc338800301020ef4a25801528a21cb439784ef00ca0ecc230817309de145c045836f068e109c205945106ae512c38181ed05e2002402e84b72afa183c30f845b1c525db4577405d85e2074c2a884b509561b0ca7494fd0e7635dc087925b02c23d2200ac081000619c402e8015287a2c6a02ec35702e601741d9938302a654ec0e9849909ea12d46ad405d8e060d1c37491c90c3a186c30b87eb00ba0ecc0e984b50956505202ec347023639a424c898b096a57641d988af2dc90056040800302e60ef43818015076601740fa82852e960dbc045851709ea5abc29a87391cba037430b81cf14ca1faa142c703068e) (ReplayFast.packedGroup 6 0x83cb1c8c0d26821a94189881f17d22ba66508c79192e327c637850d0bbd207e352831317e2150c5a78ae92c8a207c8eb8b50981b51f43424bf1885e1a943628313181a31d49f8859910d2219c3f48bf0981b318423d8c3497e330345f884a92a82304a606cc0d18463104aa08c3a981b208c31a97610b4a2c742e68b1697d3150c5ac4b51a54e2d42574cb550b9a2d42564cac915d12f0e0f481d495eb064429b4ab5956a2f0a54aca9517d12bc657891b4950b2a1457a4be9a2ea41cc2c3917a978745d42c8907295d32ba42c48bc295d342542c2909c959316045744a9595922a5255ac58f15692f0e2c891b895eb42848de858723852bc62c7858b21352ba62c7858b212d2a165428ae8819f039c06748fd91fa1a2a574d0a50b1a46fa564c57f0b0641c255ac58b20e12a5683a858d22ed2a162bf8583213529062c4858f232928be309861b0d0d1f8e00287e3120a360a334cb212412305a00ac5732d6e052c334801490a31b444284a2b8bda1f041a882730795288e375933093fb0aa453949e1888e00124ecc00507c2031425c49cd93fa2bc429f8af4930b18ec4c2499988561a124c2c28b06f525ce5c9853f16ed23866428bc3191120ee2158688905f001420c840d1c2520360028cc31ad6341469c84491945090e0a5824306a11f5e1b583ca85c70b8caf147c594260e9c4ed4713a332162484345258e261494388479f8a7e1cc23bad42b0d091cc647e871110a6498c8eb88428e5f0c9459545d98c6629ea27ac55d148113b6511847b145d122e65a8ca9194a32bc4708cb0840f36944ce41a3840e068c1db867108731194b8941a3873e068a1e7c2eb23ed0cc619c8f5e85db11c42368eb68347081c1db83af05da380c0d191ff23ee0c440e8c5130a2a55a20d1c207075e0edc1da81a307260bb41cd93e70ce20164701804f03a213bc27589cd06a2144c28a89b51c1e03741e78a65039612f425d92470e5e163c6ba41d1840e0ebc1db83b503460e4c176839b27ce380c02797410a26126428a89b501ba2314014818d09ea052c19881d103962ef20e8c1d109161762176c1a31f76081c1da83b7075e134c61481b5037206c471a8bbd09de028c21c87748347144c0d18207009e0bb427691f685db081c1d783b7076a068c1c98e03009e4b2417689cd14225b04276c51513690bb610383af076e0ed40d183930ce20e6c02c804f05da13bc27585150aa226d470794f911ba0f3a21cc1fd0b1e31f21e7c0a30432096c1408279216a14bc3eb90c724b50bb6701804f03e613d40b9814b136a53e406e8a650aa237243f581d08347144c103843909da0edc0d1873324220f4c27584ef08860ed41d784d307361e7c17681cb038e50aa176c6711bfe0bb4051873102020c843d4825b0fae03d41e747319c6a20ec398479f8c361834b5e41a3887213ac27784e50886081c1da83b7075e134c0d1857b0a964d5c0da81b11c6a028c3cf41a3887213ac2778443040e0ed41db83af09a6068c0f780a3036a06e471a879f8f8a07f48498a848873081c1db87350f3e10e440647358dce1cd221cc4a108725b3a406c207076a0edc1d784d303ee22d485291991ffa458407a8c0e8f3f081c1db84e909ea13cca5387350f3e154449088b5145637ec519479f840e0edc27983b503ea06d40dc844312422a1455a85831019133e39c874288af27841d489d2840f081c0e28207037230341038457099d1e7655c95548917332c6a08d751a1a03b49be4457840e07343ce842b040e12dc4b9851508ae3cdc30c8fac88af081c25989730f3a12dc26983cb2c4a0ccc2458457105e3d3c3cf49738f3a052cb1283ca907707f43e2c7990f361e14900883b2b8a1f14755483b9c9220ec72a482f89161cc40fe87990f361e14900882f1e2e1f14724482f90763e544028e5487f31fcc1fc47319e6e399480287311f591f5e79b8fad130a566a3cec207039a303410384b70f3a06e40e289d88f8b1e643cd87852402501c09c4731907620bcad14701822253922e3d6f115d112064b9924c85ff27fc2b18a0c840f1c040d5867105fe12043808c0d08560e7c0bd81c107621f140c4839b037a081c6fe85c728fe004c89e8e8b1f12409486c915f152a44222e3c42b031217ac37585c709e61cc23e2c67105fe12042158701038213b427585c71f751cc628a842b0f8a1cc42f547018ce2303438084808f8b22d45f445c7a85617d42f582770b8d1cbe8d8840f0fad1c069cc83ca89031cbc0e08c0d090213bc38044818e5e145424c8513181a0bfc0da81c70f8a14cc24047c58e5e071c28a8513181a2662397c72f09de13d424c8c0d05fe1f140d587350a6622d456447c58e5e13bc60687008e5f303464683b10e5e06f40d587c48e032b2438085830e5d3236606872f0b1e1c02240cbe909021cc445a4be99f1618647fe448189022fa263ec7990f0a3e2441d8ff8932f03c44cb429b82c20a6a61cc6fd2d49306e3198dc0955f2abc5a349e187462782454c63119b5046608c88a891230e6c4484883808e220a447c40d111d200e1b588028473097411c4a1183ce28425efc1591a0d2f5e37493ba954b058465648e383ce238a479c04b11e522c607688b08a470e6c29149a18dd62f5a1cac39509510bfe26989a117be06c4b6881bd038e0ecc1cf839b18525cb428984bb0916)) (q (ReplayFast.packedGroup 6 0x3bc655415389f6054a6d3d51b000935eea948caa9ac703d407b8d4a9a1f07bc4924ce19aa605a46ea47c99b4e1f241328d7a914f229c68741499c5205246b14047809a011c6704e21882a001263dce210b12359a5e9cd431aa632ac6e18d6e974f2e9c63d8bd29c5305ac0b48d4e9b4f1f246d34d0f9ac6057c6874d13809601246894df78b5625ea644c1eb191136e6bd78db914f51d5e30b860f1bed08e66a38d0f00c6001401d94e30eae1ebcbd982389a2b34546a7815d1a1d34560ad81671a29333e7048cce9c4716448c9482b90560ce46524e1d86723fe270dc4fd0921284e137826104ce42aa2a6ca070a9a284a6fbc4ef1bed384e24e84ca9c07040c1904adf95be143456b4dfb94da27e26fbc999061510fe21f83549be70d44a5d82529ba7374c8304ca9995240826e9c33b2085212e87f884b1fc537068be858b22f12fa6044808b06dd0b3e5f482ce9acb17c43444c8f991e464a60bc41d08363592606c51502fd302e6068c0b182e418a6dac1a303f136ae2bb95eb0af53696aaf95ae91531a944544bc9858e5cdc16647f589121fd20cfc4a3033e00ca36bc6d7179133e6133826f21bd329619e90f095cb03d4adf4ad595aa2b92643cca51d0d0aa68659121055239ea636cc870ab631b2391ca2f0e452056137881484d309bc13490ba97a300ec01c90d0964316ecbca445188a252b2575ccf917a23f42100c51504012b865908ae115d52c4e36886dd1625360e7858f43067a3d62282c4990a091d6601b875897931b4c5e44cd18dde2182353c0d1099a1a9cab54ba382ea59ba2fcd3e10b0a17e2552caa5174532d635286ab0a052c4e36c8bc689e32c4c27f44e789e2139a5e6c46d08e23bb25d1ccd1196a057c78247df8836360a14dc29b0fbe3692337cba30cde2f32606c16918191e76375879c9aef1bbc6bb4da5a0c6366e0b181671e5d360e20a841d234135e602480471d4535de0a593d3019535d602580471d8535c67a38f9c9ad70efc6144b0d8ba2175c5864d5f8ab61982699ceb320da0b6c82048f381d223ca671c5d327211926671824d8c920932613cc2708f63152645d0851a6641f482185ab1915336e02e8bca97b71cc45ed48278aea336a2fdc28b0dfe209a2fcc59120e9038692f80e1109217ec2fc4d5b886a3daa1a1c5c9284a2eca171c3a705c60d0a304c47b0c1135462e4925e9a9b124c2ac86069a831bec32f82891bed180e2c987e90c051fde2e887f69a7318ec5584d298d8e5cd217dc5650dfa196417d4a9fa78e4ed49d48a9e9a3b1b1c5cc4bd5886a10cc5ea4d19851e0e9c9f94c7ba3b219a25f7c1f712b207d2454c6b3099905c60b8945e8cdf0e9c45444778da21b6c5f742fb87e6165c24992a108ee20dc40880c9050e18ac33782fa952f2a5c63d4b1d966606545cb4ae195c2065458e4d17a8d631aa580d33905bf0b7c9da4afd8da25b1a56acb0115fa065456a4c65a8d23192454c3a515b902a61ed80a88fef4f7c3fb88a886b707a41ad4837886a43148ea443f906e0d6a02dc43f087a016c0194d0da2f23f7426b918085471ac4151466f846219ba683c8551a0b4b3c387863b14f511ce2e8847288b7335c22d43e782ee0f9a677c49328f1100634691f30801336e639918099af184c30d868099970394ad949818dd20f141a98273130132d65528cd11e5d32ce01b93612c55117e00283e108bd32c601b80351c850a8e35486bf0d7a3472053c0a7054532b6430825699470cdc85644ed9f7613b2650cca3194132a62c89004994b164473242918522533a651d13518f9328689a909a993f03bc1358762916f024c04a8e368ec70ab43b188b69937184c30d8684992f01340238eee9923515c1c282a109591dd63208774991f162c8cb4c8da2323b6c16b90f285ab0b5412f94d099130c54afc4c85871257f263ec585214931e643594a127b10ade08082b70b4d25f619c897c98eb15d40fa4c6f893a4d94019472f8e5e2cf2630cbf1078531066ff83c298770f0c33e83c686270c4c56442bd857a4ada61ac2b1071d30360af816b1f39302e0b3815b1f9d2fce07a943a97d71abc35d835497d32fa42c7858b1d720b5c823491597d62fca348d4d703f9019648a806516ad0c4e1898574898f1acc2634401874e48a214bc649080249b4231829705261a4241ac31b0c8620d41668ce3052608aa5f4ce1b20ae162c82a431397d20c4c605959c86272bc418987428f8b1f1452d4b51981a162c5a84ae39a9a427c2c5909893a72b8c4e94c2394da33f459a4c1782ba3e92607c1af09910c4e41883128bb318ec2ec4c0d96a2163c83f4af98b324a9c32e865f15f12fc61b6836b01190c4e18985a39256168a189cbf106260c7c5f4959d03aa10fc0634bf186262fa4ace81d303aa184c30d843f087a04c406386850066021491a83c3010a5d2cb0d956e97d306442be8ac8922f245ca604b51a31a16448404ae98d8e4e6a48ac543166e207e1c68a728cf71b44a3386f486272b24189892b0af90c4e18d8ac90aae190cb86881f0afa0644bb1959d03aa04c430d843f087a2454a1180c1043a083cb1c8c0d01ba4d04352831316a22ba433d8b8696a31a9418986c50c362fc433d8b4f25fe214c8eb82cf08f64a9c57c467b8cf6208240fc5570636190cb86857d03225d8cace81310c3610f448a9423043a) (q (ReplayFast.packedGroup 6 0x24f2050c59b060a30c41b18c36808f1adc00c82a2807b389c00cc019008e1ac40d687b900ea185c31086bf0c1e167c06881c5070e070c1e081ff077e0bd416682cb27ea57241148c230079011e2a9860f0c2e00643dc80bd0142154425b80b3021a1a141de83b7008d04363a1800312d2040623d894881a30064059c0530f7201d421d8055040d028600c87b900ea00141f086170c1e167ca6a8e3901421a1406881c90366178c18d83bd045204ba050ce390032535405e87b900aa20bc0388053008a013c0288075014237a408083bd0642363c02382a5039202ca080c051114e1ee402a882f00c6014c02280050076364492d873a817b1ee402a805300a21ac435e859b2e925dac26a898312f225ec2e695272f65028605b87b900aa01442cd897f134626ac1b180a0807b00146fa8cb91afe370c6e74019803206fc05e8019096e53da00cc03d0032040408681c507820522086c03d003200141f086bd0d525ea45f6403d8aa600f400c86210c1e040416681272f6e08f40868d10824f00f4310860f02020b3400c859f2c8e27f4086cc5d196d04060e18018807b071400cc03d020202f411c810d0d62185c2cf859d039e28b4a8287390582368c00c8cc2820308e4080803d076e049a080c3af047100f611c81cd036e0aac35491e1017a08e42cf93cd039a04340db8217055600141f08aed05e6317408080d10aa24f9cb388027007a0c740e881f52cc6343a01ecd531afa33dc6958d931b7a03d413388ef00790bce11c81b70556043430b860f077a1a02155c10d08ca35bc6848d3d04cb03d49be421784720c6c05e91ed0d62185c26782168473099430b860f0d0a08e405e86b10c2e1ce42a9874284cb09941e1859b2c5e0342132c59b017a07340dc94df01a22034215962f27de09dc13285892f3109963e480050916099467a899684cb00146768d4f02c6265a11cc0bd042f38bc2c48d728293541415541279ae637346858127199102f605e86170c1e05240df81c5035a070c45c8c5d07760f044e284390d7e1ac42cd85eb0b660c541a98c231bf1052605e9505000a0f8405e821705e6011c2f181b30392099425b812f97a604bc6ef8269093504be0a486911af5011e132800507c22bb4a82812f039e2f4c07a80d129b2514402394d3178a363c6dc412faa0a00141f08aed0d621afc0db80d129b2011c17b846524e60c54bc4812f06a608e40b984ef0aa2054422fc0272ce108e60318db904710bde6b78dcb1b1a342469e80f519ea099c65942f3817a09941de86170c1e1a04a828e33000a0f842cd97af16fd09962cd97a92a22535210bc0bd0396185c307810d076e10e2086d7a901a102f62a980bd037e02f425b853b017a085c0e48c5d0366043400283e10bc60f0c30786170d0a188416694e905e608f46c48aa3195e099417b81691a6a35746f542658b36012c45f88c711762554461410d8786166c307862103920b342cf96470366187cab78425021a099417b88a719c223d405581ed124909962cf964708be352c1328d4288bf38a413285911b5d0bde7108dd5000a00ec3aa92012a0235ec70a8da685e7188430782c9000a0f8471d4217839602f62a980d129b21ac430b86bd0c421afc35b860f0b361aa405e817b042e31740d681c311720b2c4cc875700c6538c25280fb011a1a1c3428e212c5e096c13b873f29a60bcc6118cfb1a5e36fc0b18cb28597188430781c3059a166c2f597b7047a3444657845f1b4229f210bc1c5017b02f43078617090e1a1205ec2cb078653a406887cd0596121c310860f059202f40e7823d1b1232bc53d852d03021d0c2ab86b10d7e1adc17b800315762a749b48ab0817b188430782cb05920344a6c87cd078604343a18487105e001401d83e10b36358c05e84ef2896154400182f91b224f9c063808f1282085c6a58ccf191525066798cfb1c12333205ec1b7017a4f9c0f784ec8f9b0b2c1e4448781a25364002803b0b3610ac2f593ef2ade1d5c12d955f00c63454a7184d31c421d2487087f319da33fc243847b2b850b2e4a080d10596185c30786850e8615446da81cd000a11945a98449198d0b2e0e68dd50372536441782cb24a636443e68d3e92830344002803b0b3610ac2f593ef2ade1d5c12d827d04ee018c68a8d13039a06e47108755240236a492d979889372f4c00283e12f3a33846c98941093536a66d3848a88731a0421c4da39aa616246ed4d8988be00141f0859b2f3a364c6ef830518611ff63fe853f0a8624fa65bc1ff124927f6a8f845f000a0f846d48d7d196e5e744fe4cc3800a38ac6618dc31b1122e635886b703ca078c45c42d79b62367c16b8ce4816738f40594239905e363c68a8d4f0472350a6c9c0051afa16846ef4d8f9b1e09bc1318d929b1f372c1308da2893700146ef8cb71a56106445840bd817a06dc24d4207800a0f842cd97af040d0aae16080051bc238cc6648dc31b1d006615586b10d7a155c639855d2e9200644f64db9800a00ec6dc4caf854e0ab46574e3d81ea345471e4db9a4b633d60b0816719e90b2e310860f059600141f08db89a7f35cc685803d1a7d38f689d80048d2303d43484047808e49c43e64691aa4638a404982b10d2138ee6a197ad0d0629ea5e9c2c117a6001271cc1cb01a138a62c88d849a23001465b8d7d1a22377a6eac0f51a96) (ReplayFast.packedGroup 6 0x54fc3c5813d0c02135c807857f83d6450211bc15b224e39cc07682832286020c0458087134a43a413d825b046e56447ab4237a17200e402584bb225e10648fc87550f1648643008223201e06c402041139ce6024c07695092aee01040e5913c812303b4874804b2286024416d95650ee21eb4a31823706660cf42d488791f96044c89b81692ea90b060a68fcb0222042435f900e8357403c8a0851b030905361608f570356403c085814d076244540b181c1038a39cc89e844b2816201216ed5a91da505361608f570356403c88e810b224e0dcc0a681e103c63b4c5259141012a11c466e93d8829b0b7488e81ab201e05bc0a6811d0706449c1b989e485bb06ac807911d224e0dcc8f182c783fe27920d5c1ab058e58d488a42c785ba3b4c0b781db035239cc0d6913d2b8e1d84955809101e249f41a482c724390d2e88e81c522790b1eab290e885230b1c1c482908583233c08a816f03fe36ec0d3900f069644dc0df913d27060d1c2bf91412b9644cc0dd8e730126492c160912f07a23f9a37fd3f71da51bd607680e71ce64f9c76946db83f60f2236bc1c522391b0e0e0911c8d7f069c7ab46bda816571a35bc1a91ce51ac622593fb01611aa62c6913c8d472a6c7e546918d2244f220acd491ead0f7620d840f082a44dc89983dd225d13a66dd816902ce056c0b09137222a3f2c7ab834ba70659241a58347097a13a411c435982120d648ef46938506267a348c58d226d0f360e383cc8d0f3bec4478eea8d07239475343978da24e1214ac397296e0a52340c5911f05193e2c891568c530fb422c4295852a0e5c062885e8c431524418461f8aa226b414b4617a5561d7455080cc8c1f0dcc65d460182220cf409b45ff85ae06922fdc3f903a917ae0998c0c8bc73b2c19d8eaa8bb70e3453045b38a922ef22cbca8f16f50ace31d85070f660aca28ec05125c5119e23393a0857319642cb84350dfe18ec14582b90bf61a8c429851d0e2916beaf9933888e7193c23945ad8d9a154c1cf80bf0e3d16ae05f84d08b4f126411c459f90261d4440494db0b262fcc94b459d8c5e25da2cdc34f1c35159e61385558912120c60c45078c761c3a273c6db250e159c249920a89ab0c9455e44cf82be501225cc6c7293112c6ac59172894b39dc8098fdb19d241d224dc9d31b322862247c6390c6630c2245c6ad06a5121e1d38ae888cb0e9c57b44638c6a18f453d445389325aaa228ca9717e9001600284e682e300140b842b7800a0ada223c0052b2510f6002945e887700142ed42d9800a0b6221cc0051ccd10c60028e6e87f300142d34395800a23fa1c3c00511a10d8e002966c868b0014a0a4309800a262a17bc00511290bd600287ea85e70014abe42e3800a316a16bc0052be10b2e0028c3c8583001425842bb800a4bca155c0052ae50a8e002939c84fb00142294263800a496211ec0050c5108e600286c2845b185430e8680842f00ac018843d1099084614782891385081e32b85cd292d067ea5b819e84031b2c5a741d18da6193c2d64149872a2c62097c6d10de9049e36887ca8233050c100410d8cbe3462079c65f05c5034629f88fc807b022c01e40bd81e6236205dc6d10dad027e04f8450816f05ac6cd40b3868a0462050c0350f7d01be03796ca810b08446c0406f8c0217fa033c26b0f85018e7008a26808f17b43e0403d810a10c201dc63b0d25006613396e6800b1aa4307861f000a0f8400c803b008e0aec01e81bd034e06ec38f92a508c61ff2023c03d13c2006400283e10c3e183c01d82bb0376118c0de86a90e3e3124040803d8076006402380671c4a01bc338803d017606f40d381bb00c634da037c01900ce389401d800507c2187c30780bb0376118c66084490141019e01d80190b3617acbd4842b0ce236c4ab782bb1b8a06f40d381bb1bae34dc64f8cc080c70f0400c8cc11bae36c403780ef0ec500ee00c800507c2166c2cf806700ea014c02a87b90076359cbd98d6f133a539c11491ed135e150c4ec89448077019c02880630f7201540298045009e01d400c800507c2187c35e859f016600ec2c680b7088612e44ec8c5f0452081c05e976b057615543f181af1a2a4a946b588ec817b1ee402a8053000a166c6c28d9d0b42267205bc03b00ce02cc4f080bc8077019c05b803b09a65daa059c0670f7200640598e2480771ee402a882f00a2018c02980450032001401d8d1f1b3e3834712815b04c60f442d583f90e91019e00c800507c2019c3e987a3026202ee00c82ba80cf019c05d85c90c2e183c06889e101421a0434295050b1e0edc5e940d18032019c15d8c49000a183c35481c70e3e111c04040bb808e006415d817700ce00142cf859d0b1e35bcbd485af08565e4c6fe844704fa351c6a18c49026200cc04780bb19565e64a0840bb8032183c35481c701761c7c341887c80cf001400c8047057605dc0688e2508320f84307859f0b3a1aa40988033011e31eca6c8e0d07a2337c66081c700ce02ec38f8dd718ba3394116846f2ee61db2068c0191ace03d4002803b0b365ea42f585af08565e4c6d886712ade37f412d827d1b8a367c0b3804b1c420c249878d8705a653e416b40b7816e1ee402a805300a200642cd8e251b3e38342478df6817b166c4a689450b9a250a059c04f00aa006400283e10a0e1ee467384471052)))) (q (q (ReplayFast.packedGroup 6 0x6143cb84bb0ece569489740698b1e44f4034900f03663d5c0088589228214b4089857680d300440348237019244dc25b937d1ead044e064913709a613bca9a8fca81931b6c06481cb0d5103267ab858d227a06e4807956d019239cc076801109d25632064c1cd0d5102ce2db942e80d303b407386ff1ce50046008913703fe164482e401183fe41740348fcb02b6048c0ff905d0b1e44f405981c9016648040088ed303fe41742c4914103d612ec45140b38ef6004476981ff20ba16248a081eb071e403a034c0111da607fc82e81ed0b124502008c011201e01a47e581e9228207fc82e83c9037204f2034c1ff20ba004480780e702260f22008c011030203240ff912703de0b6c874944b25a900460ff905d128e00447e5815b25561e64a30401180d200440ff905d128e4aac3cc818101ce03240fa81c10b3604540c081ff20ba36ec0598d4509de13dc89b82390b1a130c89e406983fe41744a392ab0f32039c111401183fe41744a392ab0f3207740ff905d01ce251c0348235066605d4008836e846b4aac3cc81ff20ba088e97c8f5683bb58c488a41c1a22a059c0fe4069a1d207fc82e894725561e6407381fd03fe41744a387710f5a252c85c801100d208d4104822a8123056c9ed4011844605347e58011201e02441ae81a70355044e0d8841480230704089801120ba05347e581dd037606fc46e40118382110c04881fb02ce00442408e728023044c048835d00223f2c1e681dd810e022c30c8f568023044c1ab801082270704221809104b644dc0b581131f96053482e834b1ce60c1c0ee434b829a120482e4307888611540e4912f1eae03d4894830683bb0534354905c8227024489b816b0382110c12d8049022641741a592010fe239cc1ee878b03ba1aa21eec40501210d2e04881110695044e088811306971e1c1f24113a4021dec3c9834b1ce6571476981e502250d2e0dd95ff1ead077622a8ae5225d07060e081dd069645021c7d56d1ead0d2e2c4905c83bb0d2c0ee8e730382417412d81ed1f960f74adc434b838241740ee8e7301da00d4048816704b6240492d8ed320ba4934067879b240211e43f841dd8382417404881dd038208dc82e41c1812205341608fcb03823b4c0f2912712fa1e1c3bd8793022639cc0dd962b1ead044e893814d1f960b040c080930226183c1a541c1812205347e5815d05820d7412d81c11ce6449c60a897d19961e1c3c59201194e11e4ae241c1829a3f2c1ae81bb03573d5c60a959a802302440d5900f002241740a68fcb02220e3c3c38793083239cc24f81e51da6449c04a81c10c1e447224fc1ab201e004482e8091029a3f2c088838f083239cc0e1913d0f0e1e4c8a0851b224e07040c38373223910660489133002241740d5900f029a3f2c0ae849f2282153c20c913c8a9f024c2a7449f812244cc008905d0356403c0a68fcb02220e3c3c5877303ca56ec76944198356403c0498091002241740a68fcb02220e3c3c38793224e183c36b438f829a0f947e5401184b6024489980111ce608dc026857f03bf03b401a8928802308dc04881ab201e00440eec167039a072488e8f5726fa1bd4152838f224d06ae20c809106ba44cc24f8fcb02ba06ac7e581a903ba077c7398ed3182a450423a84db0cd5106624f84188aff1044206913709af12cc89744199f9602441ae8c150366566c7ab401181220d7420c8010893f02441ae8419829a0f2a008c01104475c4404841aba0ba3f2c048835d010e022c34881ab228207ac7698c1501ce53c47a741aba0ba04f62c1913c802302447e5815d22660d740088ed30356403c0ef8c152282136c23a813d0f161dccaca86b6835700447698fcb088602440888095224e25f43c392010f26571430786c31ce50046008913d03ca16048a04113a01e024c0d54011a2660134048825b002239cc01a811320ba05347e5815d01e2103c8fc82230f16403c202c11107cb25f48934223812205347e5815d06ba096c0ee81df1da630548a080e5110611d4af24113802239cc221809104b6059c899804d081e22c4a23900f2556044caca85890afe3b4a089d1331cd611b42bf4011888644cc0488455225e0044111905c802344cc1e88091029a3f2c0ae83e50226292c0f281dd2282004480743e5a26639ac23681e52281088e0b380f50227096c4824091810e020c0459115134a09ec14190e92172450c10581ff20ba0244089822322661014221823708aa44bc24f83d107ca1fbc3f387af0fe6513caad82d329f239aa202c283022609ec85c80830116021c4d290e9046e096c0db900f080a05840e48f56880b03d401c804b0eaa1d2490c92ab2b763b4c64a93e6844744540ff905d01ea0a0c048811304f642e401c80830116021c4d290e90096096c1118755243208dc0db900f083213042024419a172127ca9b42378b1e44f2111c15b02d23f2c1ab9136822710748a14091a22a07fc82e8e7301da09ec85c80390106022c04389a521d2082c141914304b6449c0488ed3046e3f2c0f681e72282403c0498587226e106426b81611eae12ec89781130eca1d843d28791044601040e5913d2af206aa20cc419082644bc459913289af03b4874804b24b508de12d80830116021c4d2828304f642e4874820b007207fc82e8e73224e024476980ed2286056c19e8237226e) (ReplayFast.packedGroup 6 0x1b1c36a850d24be137c2c986f701ea11fc0ad96fa829b29bc1c68b32827b02fc2d68b96817f49740ba8b79029a2d0c05f890303822e644fa8191027a2d5429184a702bd070641e89f483570c9436e840082eb07245b681c116aa150431c8175173202fc0d58acf0bda19b45c582fb16c907260ba8b99017e06ac97d8ace838305d45cc81ab159e02fc2f68b8b25f62db43368b651bce14fc3a682fa835705345a1828f02ea2e6405f853f13ea0f4c5b685ed1716196c0d58b31046647945b241ab82ea2e6405f83d316da14fcb6e8b6503562e420bac14d1686157429f89f503fe1d3c5aa8175159e3a841d38a7f0fb20e6c062881b0aa2271a0bac74f16aa379c0e48a7e829b053494c8ace829b240c0a6862116f1053605f814d17321edc9d9414d8726197c0e085ab172e157491d886510aa14fc9a88b82817f02fc53f817516861ca44fa40bf817e2e440a68b790e821cfc5cb8b99039318ec85e8b64817f19c405f874303ba16aa05fc1dd02ea2d0c05f8903039219b498a83f50ba507260ee81c902ea2d0c0a68b79159e27d40c7853507062db4356855909122d945aa8661269e2e5a0eec17524ed07260ba8b43029a47d45bc41c193ea0e4c94f961d16620ea45674175829a2de40e081750a7a2d520bac175251a2e5a0e0c175172e070453f828b029a2de437e873d0e822e645c8865117062d9421a9487022507060ba83a1172d05d60ba814d0a7e2de20bac9f502ea2e6439f925c835718bc37e88370d1e16720bac17503fe0e3453f838b029a2de494181c1159e0e9c157814d16f206ac91d8181103507060a68b791bce1eea0d5c14d16f248ec11f8b55030f031498d417593ea061c0a68b790e7e2e443178175159e5abc5b685bd16c905d60a68b790a7e16d442d862f02e9061e0a68b7917321e7c5b2417596ca0a3cb94414d93ea24ac0a6415f959e3a8453f414d96aa04f623d8b64827703b40738e772a1a3b6a09cd48d07dd048e711908681ef464487e9125229e43348b480f702d60a9c4b54113902221a442140bd8aa231ba05ac11b26c502c635284c68143028476e80b1017a3b5a050c1231d7e02840dd8e9b00a63b2c0288eab016a19d408940b582463afc0588ed700460a949f58ec1054e04f2050c1231d7e015477980531d960144755802300ea240471b80350272069c0df8ead1df622dc08880a11dd610341e8844d07c61f9c3f287450eca082c05a941f1d8102860288eab02463afc09c81a71d5a38dc0588ed700aa3bcc0298ecb120204ec25d8ef702be0eec00882ad014104e674d81391c6d04f61dd80108273014475580531d96044c15886748247044c0288eab02b6015477980531d9600e412e81231dd604f409c8e9b283623e43bf4139839204e209ec1231dd6014c76580511d5638dc15886751d36130409cc4bb1df6163477b412380a63b2c12e803900a23aac0ad80551de6240420681231c6e287415888630eaa19d422692011d363beca8481b31d59048e0918e9b035e01cc038807500ee04e472281fb1d5a3b94b96920306e6220209cc0511d5a015477983d1081a3aac0ad80531d96110c1f187e70f0a1804772412380a63b2c0288eab00aa3bcc039807100ea01dc33a82a51c8a110c3c140bd87623afc0588ed700a63b2c0288eab075e3b9405e80108163014c0288eab0bc6048c09c80b11d3504e6091805300a2178c76582611d56057409c81bb035e3afc756878d0e0104ee20684111dd612ec77b41398246014c02885e31d56057409c8ebf037a069c76e8ead116e044409d87870f26183c77241398246014c02885e31d5628747a74123824604e43bf80511d5604f4a0d8e9a827b014475580551de6136477b80531d9609840ae8901097612dc77586870f56265c4528e3703763afa09cc0551de6103c02980510bc621bc7558ecb04c2057448091f9090a2442091c05100a60d741a841139ef63b02058d3a317bd01a60ea84c3039d0046034905d029a3f2c058913702be0b040898f570246450409e913d0022403c0d4971b1ce61af4769401180d241740a68fcb016244dc0af82c102263d5c09487790f2204e42698123228200442bb8519030a21ac04782dc827b01a482e81c31ce606b48078093029a3f2c05891370272134c091914102263d5c160815f002215dc28c81852b9e04a209cc1131eae01a482e80b1226e05342678fca8247044c7ab80b1226e01a482e814d0d45044e034905d037e44f4058858b226d02c6058913d00d241740e18e73035a403c04981bf1eae044c88a962b0efe1d9cad284d6822702c489e806920ba05347e581ad038a070c807911d1ce6024c259912f243a56949fc860e8163044c058806907624172089d11d016201a482e817b029a3f2c16081131ce603fc0d481bb201e3d5c90e837302b204a44d48779134a1e442138423030e44bc899853d0f05044e2c091410896044c27581231da639ac9fe41238b024504272853b00d2417400880fb25d24f0498492fb0a6e15ea089c44b00d241742c091410162004408993c12b5215f414e80292b4d044e0088ed327fa39ac2be80c98bda0c0a058c06920ba05347e581ab00d241741609115029a3f2c0ae80110376069c739900f0126032428d853d22824c7c26981390f0e480407880b0819301a482e81bb1ce6069c80780930582)) (q (ReplayFast.packedGroup 6 0x25da1cbc19110890ace1c6828b05650e3e2b0925f27a24a9a122c6630bd209149bf437b8cbe4f5a0e0c6d50381038629f86c701c1007e00f8620817b007c05e424f803e093a1a5c01f0c3d0cfe00f85c6842f007c10b419f803e067a195c01f1c250c4e00f8c90860f007c6374305803e0c4a17dc01f17e10b7600f8c60852f007c14b42d9803e5942168c01f0945043e00f810e859f007c16c4213803e084a160c01f09590abe00f88cc80ff007c03f42ad803e301a12ec01f105908de00f832a83bb007c5d241ab803e202a0bac01f1489057e00f82d08203007c41840f7803e26e2063c01f21c9028600f89b4811b007c4d64079803e1d4a03bc01f086d01d600f849c80e7007c4264071803e490a019c01f0065017e00f808c80af015c5268dd280af35c47cf40558b12193a029c5890b22463a028ca412101013e29f8d5e808b3fcc2c88fac804b14fc0ee401f91d221fc00f8051004a013c050805503fe424c07a815b03fa1e649558785008a0cf4a1a956480a3013c050805500a211bc7f7404588de462a012c04f01420154029846f2205008ea9b87a1129500862379154803f04f411b8709018e01cc03880450042007c011802500ea01dc02b87432d3617cc02f85710ae607fc03c887512ca26440af897e80f301cc03b851700f214ec29f8ae30ba2263203cc0790906255a03cc50d0906249c4b1405f8042007c011802500be01e4080896480f344e402fc55100be15dc26987090e865a6c03c850b000626ac15686d30a7e05d44d1407980e601c403a80770e121d0c2f988992d3603dc241807881ef2b8c2e8889280bf01cc03b87090e8615b428b935f0a96519403880750be65a6c029804f00be0bc41e083b715c62ad407b85d1113103de2f088bc80bf01cc03b87090e8615b428b935f0a96519403880750be65a6c02a805300460c8411481ab00be0efc1dc80790906305c4d589a30a9a173407b41ab80ea01c4190807300ee1d0c2f9969b00a23d041df805f80a6013c1678ae3161a236a02bc237018e1cfc160805f055e015a02fc2c1060a1cfc36387090aae0154029804f00a207fc0f781810322063c2ba81ab1c02017c8a58877077a0c8c48f8551027209742ec837b0c0a0a3cae988de83571b1c02a8023144602ec17d81ab0a7e0b7217dc05500a6013c49c88df123a26c44ba83a31d8a11bc87c42dd9246244c8d488d68357479c9c282dd124606ac48942c1860a1cfc0278051058207fc0f7818f05f50c16029804f2e050bee36387090aae013c02881ff03de06040c887fd060a0bec49c839712450c163638953072e24fa17dc70900a2013c0ff81ef03221ff40c086c70aae18e497e885324c60b74243890e85bb237c3da88d685831cfcbc38056855f152c2bd4237846e241c3a0928d018e44e439e8557251a25242a9839f136e008400f8023004a015c4d185950d9a4d7438f88c10c2a595c4b2892f0cba16ba11bc2371722120c4b642378e8226ea09cc39b2d15031e11b80c7111501e6b4d896300e601c4029804f00ea01dc1df83c10e7e3804178896d0be625a448888d30d8e01e2063c237018e25c409c893112ae0abc1608d2112b90b0602a80510a7e0b040c094db24c6205cb2d81fb035a4d9c2c942c1809e01446f742af809e01442ac895d032237ba11bc139046e0abc16084831a422642160c73f02710abe446847b0a8a221211bc55b0272015402782372ed23bd211bc0c702720abc027805500a2142c28089870a7e08dc2a8847b16950abe02a804f055e5da42c58ef4855f0154027823700aa013cbb48ef50a1a154423d894c8273031c0278051055e04e421a82c105ba159417d86951742219429d883900ae52ac0c081ff03e10bee027805505f50b76063813905820abc02a804f05ba0bee29f823708f615444a942dd818e04e416082af05ba42c402a804f169614fc2a8823685bb04e406382af05ba1474027805500a215a4341807300ee12dc30c8e9685bb013c02a80c7055e04e4160853f046d0b0602a8051055e26fc16089872aaa1ad437789bb1236065449b9655113d0b064df8569086a1a545d0849310ca14ec41c80570a560604a584139818e0b04157805500a2555409c86b50dde26544cd8913032a11ec491893f2caa154402b42c1818e0abc02a804f058208dc157813918e6162c027805500e601dc28b8ef4858304e42a8847b127d0abe02a887112e225d40228021003e008c02887430ce204e44ae853f055e15744ab879d0a3a55544b689630a161b3c36392a7268a219c11f8602855f14fc8d6896c82731524abf819100ad031e3a0873d018e25d409c805512da25a4028807500ee25842fa85d71ff650cc32291b309b21fd209cc55d0ac225744ab833f1115031e157839f00e20154029801f004a013c03a80770ac6154c94683a109a204e411b80c70bea183454482c10b8a0c144a442af80ea01dc4de89b7055e17d44d385d70583015402791b308de3bf2157c07300e201d403b855f0ab626244cd833f11410ab64bf892d13210a9e32e8d5a80f31744029805104664ca403c8fbc84bb4aec48342398c6627ba11bcbcd1df108d68a3858920bd088e98286fd08660a24b99420b8b3e21720eec5210e21072637181c18a7e35320bac6330b9a12e20afc53f086a1d1c9318817101e1fa42dc85650926) (q (ReplayFast.packedGroup 6 0x1047b4810902b204a40649179005e3f7403584d922e6134c20d80411ed2056401b80491bc61dfc8fc80cf22920d64130826b04de432487b911d2306083c2dd8b2101660afc8e582e50479033e0178fdd009201047b4803702b203248bc841b0efe47e43bc878500d613648b984d325e20eec008826d04be460c87b977b248103260178fdd019246040208f690b1241e40bd953509a6136c8b984230a2d03260178fdd00823da4084815901de036c064893b03523b7473c86bd019d036e0208f69202a036c132907881d354340e740db81de142c80a802f1fba01047b4810902b204a4acd877925561e4407481e51dba45ac04a80db074632ea074c02f1fba01047b4810902b204a43bc87912a6a134c80a855701d2075ca868edd263e21aa077c0c905a600bc7ee80411ed204240ac81290ef24aac07781a91cf24984b8d8edc81df00bc7ee80411ed204240ac81290ef24aac06482d30aae142c80a80db1dba03a4ad881d681d300bc7ee80411ed204240ac81290ef21e44a9a81fb0a76070c2c98e7910320d340498839088a1d1c0c240db81d654b2064c02f1fba01047b4907901ea3522035c0411ed200bca9a8fdc8083036c0df806b1dba03ac0839015005e3f748be80412302146c2388c78808345f40358edd01d6041c80a809501de00bc7ee84bb22de01040748e792aee4fe4435404181b601ac76e8519019256d402040c981de01ac76e80ff08de15d4064917280d703bc0178fdd020e405408880db037e45f403581e5037612ec73c916f08b2024cad287610f22061428c9559002501ae8be802f1fba041c80a811101b6460428d81bb00d639e207fc0ef022a45bc06d84b722fa03fc2759173034e06ec80a8e790126113407882f52aed03fe06d80ff230212dc8be811522de134c06d802f1fba06ec73c844d0126044428d9550822b12ec0774107834e036a07fc1a7202903be07780da81d306ec06dc0db096e4bc206dd0790b1e45f2066c0f520f100be0179079019a16248c0402f819a4604017858522f101060dd8e78805f010405a9015005e13cc8b984d3019a460406d81e11dba1ddc8b7858101d1036e066802f09e6010405a92af023a46048b9846d22d61cd41c182ff146a0e945074041805e03348c0814b008206a4ac081c3031222d2020c0db202a39e4049802f09e645cc26980cd230211b4020916f2b861dacad24041808203a6259917c81b70104067c1ad22f901060668581230100be0b780cd230221cc017814f02a2078476e80411ed212ec8b780cf2b3239e2067c02f019a21cc0b7814f02a2078402081bb1ed1010676e901502160104ac09015104e085cac59173012a460407487970ee656ea020d01502163b7404a9581230239e46278827030a085c3cb958b0ee62484aca402f90e640540669181004e04547b480cf03fe56a473c802f1dba0104aca84750961010673c8edd01ca00b43b8876f01b648048a4950707760a949f58040819f047c066918103fe033a074c1850a36070c8be40db8efa041ca8c40cf90e64dc4ac081c30a6628da066c0cf03c6033406d84ef2a8a2354016811d130215f206dc0db01d203ee0788e7881d3033c0e18dc081b745e406780e91cf206ec06d90151ed2042c066914902d603ec8b9804d08221d6c1358267223a0af486440fb81b6405408580cf01fe03348a4816b02de56c420d89010eb6096c137899f230503a6066914922f205ac06d9015019e05bc0f180e922e613ec20d95cb0d36041c7b4834d089245bc1a783d10eb503a6066914922f205ac2088035009a03a48fc877f01b6405406794091ed203be0df8dc081d303341e840db819e51440d68dc0819b033c0b781e31bc6036c87b80cd22d5036e1c386a5069209d447d81532cde00b43e740cd81de3b7407d9015012a033c0f180e9120205bc16d82d5019a1dc406d833311aa4e0cb3791791ed2460c0b2841f0eb1036e0778edd01f6405404a82db019e03a406687710f5a0b5448080db1cf206ec7b4810b02be460c30b87792bfe08ec8bc835722e503a6074829082bf3da4141815f22f203acaae42d5819e097c148c3bb2239036e16d80db24c20a943b887ad1296529486440fb81de3b740678873016a51440d381a909f60d248bc8f6922e643dc0b284111cf2039465883bb06d60b5400888f3054a08ba077c0cf03c603bca4f80272b5103be06784ef09f645e48b983bb082203ec0df81c31ed232c40b280ee81f713bc6e040ef802239e407780cf01f6078c06f95a9052200a401393eb11f60b5487b40cfa5e251440678dad03da5b8a067d451202a41e476e835722e60bcc7b48161019d0bcea2890151bc636b476e82f320f245240b380cf88de033a1e8d14904ce0f4486442f58eca1f9417a43d1a292098413790f729ba460a1a7c04d267645ca15fc2bf2c8d0b5602583bb0022010416a916a869b2c7ca0442f587a210341f140c78502031a0edc34d069e0bd205ac1db016910661bd87db0a4d0fde99992570a0901ae04980f10d610036024826707ee506c035877f001a311a0cfc19d033d10560a382c0881f120c62842a386ce1bb407b82a2880b17342e88c00817f1b1c05f44018e7e201a1fac53f0a490f9637395c887bb1a94aeb43cd9482420a146c4410479015602a90630b0a419a00bc097051e0a3400b43b18d8e) (ReplayFast.packedGroup 6 0x1240ee81af06260fe20eec4270c8e264c4ea8baa82930ccc06d835128ee17fc492901320ea2fcc7ed411780a255fc9818545022e026c217862703ba52dc95b80fb185607846ab89d72f46052432d8a5f149e084412041e193262d2c5128a211436177c50f405180a216041e641c38a2a144c03c404980ae163c024405380a641fc2c29082837f2c2c2ac8b0483771d0c01b41858c7616f20bdd649274e073a0b7c65d07e6139a0b5c1a3150905661cd80aa82a71b2c44d414d872602aa081c3651426453a026c04d0096440a07fc0ab072603ee0af8a63093603bc4e88ea113f503be5d38668819f15444274047818a011a063c6c921d502d6317848e81570f1400683c680c3012c65140478aa20a5a020c707087500be4628013832215d2006c3c100260534ac081ff00c21c0c3748047055608141dd826305ee111c1da93972dba4e843068041079e186c30e963b005e00340dd81bf034e02ac999823707d20234492400d83fe0eec0098703029a1ba40308263040a0f04ac080472b960aaca9e839505ee0ed4b6e93a10aae0f3c30d861d2c7617b4017800d0206033c0d681c3015608dc1ef80c70aa20fa404692b7016a056423e4047829a004c1dd83c11006011a067c0610782004c0a695810dd207fc102870302060eec07f84cb1a020aac401805e80c30f041dd83b5029a004c9cb96dd274218742f680fb04e25b8440e8ce280830e84077871880270eec030814d07ba200c0ff8103040a017c07f8013034e06b46804013877607fc0a680ff07824c2c03088030206081402f83b501b60d441ee802f001a033c92989250082334491e881d00261524156401390f628dc0098153037e470a020c6ed020e0d542be833f146e3ff48b090dd204e46641338040819f0f0498583bb076a01840a6880301b607fc067802e829b07fc00689e2823b053459140dba96e57746f9406183fe01840bd40b5a33202d438e81bf191d02d680f91511ee605ac0859455297a098487f4061861a02d41e0811d01b600341dd806113ee150c29f89e726be27b2030c2a513f206148a89197203e06fc0e18f731cfe58acb73877f0ece018205ac16f07820ed406d83bb02f60c3418b831b011a05bc05a932f03c205bc0d681a9265e21cc0f18293041e03e4a5a967d094214c4a288c8f1f761f120f1c103035a06a40d3825307fa144c92984c900fa031c2e041e1835a069c07d83530d8234020c4c9f9030b27941d389ce82f70f041da802f023a249406dc16f076a040c1dd94b703fe036cb7595dd2b0e0c9c439932f06a609cc3d496e12e8a094a0b5cf7322a2433c00c901e82b322ac0ac8f5f218640448738c3482b3056481486f1204105661b984a9080a334c00c8f8c82a7409c7c5916100324372083c4990a260ff47bb40e59c2e4662006c0e5001a0ccc1da83bb078207fc0d39383020e52dc942825100fd041e1e0930b078207fc1da802f019e041a094d1971c3a457a083c33303fe0f041da802f077600349c1807f025209cc0dd81a7037e057c7019475020e465a094c31b1249039600683b5078217b40ff81bf034e1c6c9d980e4820f59f466c959d00250396199800d27060ed41dd83c1005e01fc90980cf861a249203fc82b109500360ff812906660ed41dd83c1019e01fca5b80db005e45444a88fe31096489c12882e902a60e1477290cf035239fcb2680e50019036e05a810680ff04f406d820501420c44067812902060eec1e0807f022a109c6049151230a462c0b1815880ff081406d8311019e04a408183bb078201fc063899f22a2439c8c2918b02b30d7c4cb812b1cfe1dfc0e187ed111e465a06dc0db023b0f0498540db819e0eec1e09151076a0f0401b89e50252058c4e780cf06660f0408e80db28ea0944867802d0412099c9b18fe311ce1dfc3c087a70fa2589c1b482a5032a5e8a06dc163066643fc06d8261016a407cb1587810fa20da40ca89f8823b0ccc2f6921321fe08cc4f840cf86660ed408183bb0782033c0ac816b006e05ec05a9363004e047406c838321e2404476b837305b62afa0bdc3c107760ed4067815902d632947eb415f8666057a0b5c33304a2484ca5b85ed02bf115c24d4159876a0f0401b80cf061a0ed41dd83c102b21c840af89c1296e4a14b0981a921860ac473a415987820ed418689f907025a1449240cf876a0f0419c8159061a033c0b5817b296e4a14b0981a913823ed41588e5482f70f040ac80cf061a4c2c492416b866602d49e1928525f6057e4f283a513f1056619b833906660ed41e08159296e29b412889f9276202d47df415993ca0e8c4e74129825205641dd83c1066e3d7a094c12907823d2a094c3c11ee60f041da802f066604a405a8f1d06e6489c1c282c682b30f047b94153a8ea0c34a5e412987823dcc1e08f1707760f04198411f9b06047c7a2833b1e19047e19c83371e0d0126575804881b7036c7f14115a2a2464c378919a82131ab4162410787060cbc9b140ff8d561ae436086b3093210e41aa40fb8d4a122a077c6a50d5a5b841a940db867643fa067c3b5078200da066c0c50695032636883a705be5b1a059d3530e8501ae17491f6809343ec5758fdf06764532020c111067205743c6897c806f00dc066802f819200bc0358d0d00923b740f28040809303ac01b4041a7ee03ec01bc02f1fba))))) (q (q (q (ReplayFast.packedGroup 6 0xdcb27841a817b0c941c682b8813302841e5401bae020c9c1c8846707265954b75929b239252dc0c98099077a37fc6db8bd70036572c139933504a5026645782a12dd6064c1c994b70066189c94d91c9064e5954b768703013206b41e1836d017a0e1ca9e95cb097e0f7a05ed4b7064e007421f82a3096a02f204cd6eb03260e4ca5b929b239222bc19396552dda007404c843f09da15dc1508ab90581026645782a12dd6064c1c994b725364724193965501320db4ae582c109d90266b758393115e0a840c994b700660f0c0d4809919c502f600e8327296e10fc15080332536472407b82630aed007600e86e9034e29bc0a684790dca1b9c35a86a503c214345e38393003e4c5476694b707062f0456f82a10326088c05e41e18dd229bc35a965508f21ba436786b507260e0c0cd83811412280c31d86c70ab207820d3c6b50721053637386e9034e36940a641c597222efc1d88bb2834f1b9c0fc801d0dd21ad439f9655140d007637386b5003a0e4c1c1819b0aee1ad41c983830d4a1acc37386e908f207141c89315003a0554a5b86e504b23b3415094af24ea069c29d819b030202fc2a893810e1a214c93194db0acd069e0d38da5077e2b220d3c393296e01240d3935b06550afe6db8dff0a2e2bc20e2c6b52caa0afc39684790dd21b9437386b507264ecc98a973101564dbc0e2850d1b4a464c7f9833d220d0afea5786e50d6a00741c98391262a0bdc0e28331057e1fdc1ca40bd817a2ea2111c63d044511e635a86e72caa27aa23ac6cb167d11c69678b3e88db19e415d445b90ca0fd641c885507e9115e2ae853f11591156a14800d10751136ba097430481112e1969285070a0e0c30e82a1065e0c9c4d041dd83ba0e12215c57d1599098e1ff8f7683e31c1c0c7826303e105f6215817d00bd042e08592cd2811111e6ac85911bd9111638283870ade05c2108c6790cfa0ada0ddc211037502ce10880b2823b084408e40ff842203fa221c2110a3d110610885968877084468b44398422238221bc2110c1110be1088ae08847084466d441f84222c7220dc211124903be10880ee882f084448b441184222c42206c21112e5101610885ce82430844090405d84220172040c21101010c06108830087fb084453a43f784225e8a1f5c21127e10f8e108961687bb084497043d184224b721e7c21125c90f361088742878f08445dd43c584222c221e0c211162d0eee1088ad0876b08445f343a1842228ca1cfc21116cd0e5610889de8703084450543698422324a1b2c21118d50d8e1088c1286b308445a24355842224d21a7c21112650d2e1088bfa86930844638433f84222e4a19dc211176d0ce61088a168663084452a430984222f3a17fc21118cd0bde1088a5885eb084457f42f384222f2a175c21118d10b9e1088c1085cb084459942e384222e6a170c21113ed0b7e1088b6e85af08445bd42d584222a02165c21117190b1e1088b56858b084453542c384222aaa15fc21113950af61088a928563084455d42ad8422192a155c21117090a7e1088c04852f3c9c2c88f628527084449285f885232ad429685f8849701a4125817a84fb0b8458d83c284ef19e433e82d684e3084452f426b8b925bfc9f24265a32646642c3908684c705cc21e414982923b8a11bc1912b3d06660cc823684bf0e94a5491f3082d09760a5824f07ed092e37785a683cb07945464241ae9a52041258ab883f715a40fd423b8d1210942dd82771ac907162d68a5c837b06f40e284ca83af03141cd81d503ae0034023c131008d084e37782e282ef0314b8e409987d61162011c23b11d60af410b823b0132038c06e8213214a085c475908305d2412417382eb05a640e411d8177214635b49f38363211a16841de9067066e008c81c423b81e239820bbc23b02ee084e18688ea82ef084c833821711d608ec17580f11cc235b417393e704fa0d8c1749049062a42940bb82110e8602c439c4177850210ac707817302ee3ea46408f32847703c473094f9042f03d40758eba842723ac1de80f5214905860b08c9d2a2d08461cf948d2ea6338a105c195165901be34e869f00dd08265c88205890628c20fdcc3910d24a9a0f2c195150d078e88f8c6c83c314fc105870c837f06fc2b08b0283bb189c150829f0425076e24c8308831721644339342829311c42368ede822f4e845f440fb83360972032c18f03a9014632084270856116a017c4b700a2003407d83b70e7e070c08b927b001a0c7c18d8315063a05dc60480790816109c215805101f60edc1de86790e7e19f40e18117256e00bc032864701720b2c0d78c7480cb019438281910bf50196b9181490316273403281db0aea0e720edcd5503b634ca0c5cc3317a2062c6e881dd1e7e35a416183f90c5a2d3a0eecdc722b60fe45e14149af46052465e8c330316451479f9072805f00bc0f74149985a5e14621411782ee12445f78013802607ba07dc17700f210ac66b805101f612bc57a40fb8386003407d8575177903ee0bb807900a20034b6e83d30922045c0f7405182ee01e421584b70386014466b80fb0afa15dcb6e959d022f06c45f480aa81f7014425b800d1779014618e8177063e302418a807903861cfc33e857d0cf20ef41db9649095e12f425b9723084e142c18d800d02f2014408b8a37029204c407d94b704a2) (ReplayFast.packedGroup 6 0x8609e83b707a6008400c85712dba00341d784010736155c1c5802514de0b945958b270a7e18ec2de866115ad00961db83d3004207842f6800d075e1004b6e92132b921b3c00c857107360bf41c5802700fe12440f6803306c200d4363803d09522dd40128aca807b00f455f8ac71586135415c8a60807b08cc01f8f4b20123b2c04a810a806b0e2c1ac82cb007e0eea019c5ed242601fc0f684911dae41ac878901122a20f6416d9520804f07a403f4021876e0f4c0198027073617b41d7800d007a0b4c18880350112102c01083330bda2bc470581230372072c0e6833703de32a414d815102ca548401682551d95008648081f906062e4402680f500b63b5c0108b6280b70d7c1b088f724b501368498b62806b0edc2f683d30736009c019803d05a600642b883af001a0264907840702ae42d401a81f9061607bc0dc840d025100d64808af11c1606e40e581cd1952321c0b29521006a21b41378f00807b0ccc1db8901075e00346ff8db724260afc0ba8517080e06e40e581cd182e382c65481230536321c19b8165006a21b4137910c80670edc0138901003215c41e9839b0bda0ebc00682fd071600cc5159397028207a46db81750a2e101c60b82bf1c1632a40e581cd02ca1a0407a822704b60e1c67c403394de04f4026805d08e6120c5d84027803215c41db83d3073617b439083af001a07b402c8a2b004e0b4c908866d01ae01fc0198a6f0132483c09e8157007a07e4026c2f3177218ec0e2403380b20e2c03f8a6f006607e45d982f3177206145df4033aa6200cc025c6b30d4a5e6c454403da62204541d6875f0f32493417c88aa80671c0c1f483ed055a0a32013c3b7075e003400c81ed07a60e6c02c80fd0bda53e46ff8db72a720c84230821904b6145c6058c17027a22ac1c7931080330edc006838b00321cd4a5793012b02009c1cd88c5072237fc07e883e804f17b439a872105fa08240d3814d147611cc51c4019801a0ebc1db80e7004e00640198315063628f48cc81a301fd00ce0d881b9150a555c51e8ae68033009c0738a3d0096009c073803d076e003400c9557006500661db96491f160ebc8b08333204e00641cd90dd04f2584c521802d0dda492c10496630112483c8e7404b804e039c01e83b7001a4dc4650403d804e039c1db83af001a0e2c01e8a3d01ca281c5af8381141a3354500403d876e003401380e7007a28f4852403d801a0edc5de800d075e0edc22a888706a20ccc1cd81cd00b228740fe87990f0a387c04885891ff9009e006802703e60edc21f4027876e003421f8026806706e45424027876e003401381731941009e00681f501ce00cc0a8802d004e3e0400681f501ce0edc1d7803d08162ef40e680732216012c02d403d81fa0edc1d7800d014100ce00681f504ce03f407383b7075e00cc0188029065200f402c806306a601dc3598539009a028604c80dc809b00340fa80e7007a01641db83af08162ef40e6840918e6013402d403d861a00f404640778c4e0ca4014803103ea0164031821b239609e40268e0f177a102c0e6805b00e72b34639405ba2c242948858e8d02ce09841c74033828a00340fa826701ce0edc1d780730c26188c30d8077014a10c415d803306220c34050805b19420f6c9f3840b18e638448b090a51d1a08a467c804d03bd01ce00680e7076e01cc28b8ca080e700340fa80e7076e0ebc205803d05d2035c0398c7322c242948858bbd02ce012c13081cd1d1a0e3e01a886c84cf03f4073831501ba009c0a881a3959a0c6c07392b7076e0ebc006833303460e3c1338bbd039631cc3fc8f8a871f31cc86e41a398e64582073c3f3076e0ebc00683b101ce11bc0d1838f233211e4289809907261f1223cc51508df0edc0068ca081cf0edc0068ca1063a0c7c18a83b107e6134c1db83af001a11bc0b991f7116a03947fe90a51dfe039c7a7446f981247dc49089e887630edc00683b1038632821d8c00d08de06e40f9814b02860e4c1db84790762028223ccca10e26068c67e866e88df00341db8bbc88cf00344624455876e003421fc1b917790fce00683b70b650ec62898ca08743581c5664395a13a215c7c2439187a652bcac08dff17dd0e3e27a8a5a870f1ba452140fb8aae03ec51b434d9f163864acd4271991a3b6c8b8846f15f5069e0d3827086931bb42e0433d871a26120d3c1bd034d0936062824c837b1994b6e81bc866319b40de43278a8602020a9ca73150629bc530815314f50c96b9f830685f3073457841659e6e399475f909b02ca50241a6877908f6456217bc04505ee3cdc7328ebf28361de43bf92ab0ece565423d95c485ef01145528e352b221a02151c3f7032a0472139c1332d19098e36485cd071d031e9679325018d09662ae85610691094e33883cc8173067c01594b7033a063cb2a806503a60e143569671017212ec1834223831e590c03241e1803a57220ebc28f074e197c93741bd81ee1cfc0c941ada6be279a0d4c55103ad064e78189f281ef17b439986e701ee08240c981a785ee120c1d04193829a28ec2418a28829b27a428686c7029a120c528414d8ca6177c52440f78e661b9c07b845505f217b418193712abe56bc20083cb04ae037c03f802f140a27fc50083f31fde566c7bf40f78e6e1ccc373857701ee152457840f78e66007435986a5037a)) (q (ReplayFast.packedGroup 6 0x246003831d00fe0c6c18a8a6f166a2c8c1728ea11579015e18e831f02fa19fc0554013800e0c7403f800b001a004c0fb400b863a001c03f831b062a003402b83330122024c00595f9005e15f420d8a3d0141002e006831b000e024c02b809106660c7403f8315085628dc2bc800b005e106c050d0751eca3f6c09d8160812705ccaab96492ea2024a048c31d00ee036caab91e280af0c74003807f062a0c7c00695af26e20244a5b801f01f61b7c1288579005e085c05189e300ae20cc08f4091862a0c7c06f800d063a56bc9b8807f06360c5401780a30836308c76c8fd91ec241b4075959080ff1cfcb6e95af0155001e18d831d063e003403f8551000e1cfc96094af012202ac35286b300e206842669615039e322417b400780fe152418d800d000e01e409980a1296e584c06480af0069032651b8579062a003400594b700f203641de867f02fe085c0aa83330191036618a800d063a0c7c055826503420bec128834d1ff9028603f8549014215e4006831b05250286003807900fe152400680a1015f0db413940a18aea0c6c18a800d012b17e40298073827a0fdc15187bd0239001e03f85510636003404480070126028404a895900e5025603f8089012a003418d8551000e024c050867f077a4adc2a48333015e38d42ba800d03ea06cc63980c980aa225c42b8f3b0ff102be057831f062a0372057c00d063601fc2a88089000e024c04a86790cfa028433f92b70a920c540c681cf098215d40fa8c7301320aea050c5490aa20c6c00681b727ce31d2049c14f08be05ea003c0950cfe0ef418d92b7081601fc2a48551062a003404980a1146e17e40058217000e302c02980af112e06cc20d91e313f227a423d89d4815f04ac3bd90e10f3607f479d409b981606cc04d81eb0a5e0a5c71a8d7902561dfc3bd91f90f364be479d40a5827a0fdc2208f6b0cae197c1ee85db0951028618a8466813338b47028d8b1bba370c6624095801a3284049c07f0a9215d203fc00d00fe04cc03c830501231cfc3328117015501fea1695c9060901de18e831f077a56bc0be822d06cd01462a8805080e712440e7406b86e20a8a031c671197d000607884490001016629f85b0809b02ac00c83ca80471544b50400baa1a002c38386110c4a1c0c3828cc51be235b46ee8c230046284469d8373009a36cc1668d94809b1aec357806b06a60ef471840238e0e37c43818ddd2a1a3314076815f0c4a1844691943b083634ecafc82cc80174d34005804d262654340118fe11cfa406c841916701da024c0888d030f321e6c3c89201030654241c682e08047308ca578f030a99002e026931306665434252800b0046420c73090011f52024c1b98cbb0f2e1d9c02c95068017543419984a5039e002c7c88e5101da0754031879b03fa05a425b8ff080c7480402c950880170ccca86800b1cae39f4048837302221e1ca1d879301c6060c04780d88017056c19980ed249a1e643cd8785240204dc00580af00b30a9420d404da6260134a8681cf02da092c1a391f7078501369c188e301d1010e0f3931280730adc68d4035831e0e4c1c282a10c4e0b44b2a86c10d6a1ab40f081ff0e525ba401281f503de00d427d814307be154426083e9039e585403c972a806b15d422284910a960f0cb3881ce804b25bc06e40218bb21c3200cc13d0726009418a831b0042101401a8039004a0c5418d80190aae0ebc17e838b00860b5414583bb0da20dec07983a7083e219c350832310a216e4065823105be0d4428696b28087013402c85d90085016636386d114ce17642df404d8d8e1b4431d85bf1d422b0a01cc393006a009400c838b0aae0c6c18a8abf0cbe013437d80390ade01641b182bd076a0d2c02ed339086a21a48f4829e80b3016431d8a8d0f3e2a2a02cd5d317f242f45f2404d93862854b79833880730d6418a8abf0cbe155c23b859910ca215418d84751a0900d61c9802506360084541838b05fa0084012831b062a00d468e8d0510b61ec45a38853241a2b4c1bb828f009a21643f485b90bb200642ab83b7001a0acc15a8039015a04f44fc890d170e2cd45b8821f0daa143492f86f70bba09ac1f893e309c62df40ae819123a615244368a3f16b10136010802506360c5401a8d1d00320e2c01fcb4715a6341442d828f0bb227e42b78b692e522df201ac02105c5009e3778de4804b0094013802109062da2019c6c716e207045be4025803200942ab83af001a0e2c01f8b91006a013401982eb253e052c065888907364ce4173832300b20ac4432968303dd01361c98b910d8e006401a856f0da2155c1c5839b00ba01343cf8be2809b065436386d1009a2e2402e853f0f3e03245d9824f15f5017662a8ab100b718ec2df404da54e195c432949d07ea34e201ac39b067e0e4c1c580190aae2e4401a8b890d8e1b44682885910a61fa48eb93390b32312c5f1865f24be06541a18afa806b2e4436386d1006900fe00c838b0ca2155c01e862f2ba604f201ec483073d00d632b85d9293900ce179838b07360e4c158825f05cd009e0108b94804b08241708021004a3c0c52d4025871600642ab86c70da20f544f94021876e0bf41c587210bda008401281a7037a27cc23989f0804b008401283150411009601083b70bda0bf41c580252dba07844ee8a0914a600fc50a40258412) (q (ReplayFast.packedGroup 6 0xef4462823500860d5c0a592131aea2054024803f873a03d42c481b31eca00fc8bf4049a0ee41bc8208d331d4901162fc943d04fa142c01183c306ba011483a84030b022e4463182eb0da61b1c1be4045873a03d42c481b30ce63d948bf911912ce09b401fc41d044d00be176907480571b9c39c861d0c1a008ca1e802b005e114c92b81b7181d00be01785150a260f0c164827b0182017a015c6e70e720e2403e802b00520c5c115402b8dce1ce41c483170e6a0ef403e866d0c36008ca1e8703005600fc24c850302360114a5b822a808b4c340d2403f8dce1ce41c4802f8a2a144c046402b871201f418b9725011a009c24c85131f66495c1fd845d033e01b43628ac90322060429d821d00a600ac5c883e3016a1c3442d803f1702208c2ca802f0b4900fe5838afb15e62c3c2ad9368805708740158bd907462bba015cb2d0b96208421140238056008c0fa96af03e6052c00994f900d2076c5328024805f173463f8c6312b612a2011c02b03ea00bc0e794f903e6073c0e980230e4a512c448402f805607d40f984911e260754a57855119c500aea5781928027007498e400ba53e00d2004cd2503a9001e368813c8003006418a831d000e070c000800b2e8a004c0158cd100124f541c1802e801300ac0558679000e003461d800900020f9424c831b063e15ec38293570a9217ea015c013000e070c0058009000212641de8be90dde140c28284251b56335cacf401380160024000831b00260ef45f491e300a1004e055867f0cf2003461d800b0012000400383e503860c6c18f80132706478c01581d5159213ec21692552b3e15ea015c5490af60a4a009c499039e074c2a885492ce20fe435386af0af6108427f400b8002001c0e1849906360c7418f800d00f2002c0d0816d015630ec33c81cf03a61544b38802b07de1a9a005c079063a0c7c00583bd00e20024000831b001a073c0e985512ce2027401b83850835002e003800d0bd50026000800703860c54004800b00f253e400981331dd1004e18e831f001a01c40e7400b80020c54003831f0012070c269800d007e0374047800b077a2fa41998ca925e2048c022860f02221e543c4813e801700040048007001a00fca988385062a07cc18d974507ca070c18e80ab1876334433c82bb001614ec0098446807f00240038315001a052c0f68be9015630ec33c802f0e0e0aea017c00d000e0f940e1831b062a0252004c001000e0f940e1831b062a0c7400681ef03ea050c0a584fb0ade01e45f4840b2e8a02ac95b82570cfe002421683ed07d2067c005853b0982073c14d809f042233c4009810326ee3562009c55701de298c1bc86c7193202ec42991d715f20fdc01f400b956a01cc5a84001862a0c7cb5f800d000e070c0098001077a328427d8af1036606dc17b4001800e070c18d800d00025d5c0cd841b052100060068013000e0f940e1831b062a0c7418f800109f213ec2bd807f00162ad4017813300f25d146568861009100be2648c0d1ac1002e055867f001a060400383e503860c6c18a831d063e14ec0d98551181a01e42059745256e21840174001815619fc33c800d1876004c00383e503860c6c18a831d159205e402a81b3036e154413b8e35015208f4740852f042a002c3ef8cb5023600040c78d770129000600680b700a60f9418d8315116a029c44b94b70256018455c877f298a1d9c3f691011cda00048824013800e0f940094051883600da009c00d000e070c24c831b062a0c74009805100ae0ef433f8091026606cc03c8b51156a5d1421683f7098a0fa420b807703d2095c024c04902390246009807f803e063c2bd407790ee0664109405783662bc2028c013000e070c24c831b062a00340288fb30af614b45788b51156a19e433f85c115c64f940cd841680a3004c00381c3001a1bbc37584fd285a14b40db857b2e3a14b40c7831f036e14ec006831d062a060418d82f7077a19fc1178c17005f026c09e844105462f540524013800e070c24c831b062a0c7400692490a0213fc35286ef0dd6582412b80ab001219fc60b801326d6152414d936b036e38d411780952caa22d444b805514264382009c00d000e070c0d98ac880174ccc0d992de800f0c6c18a831d063e0034003850b00fe002c02b801306ae0c2c2058427256e00cc03b9451091a0644ac28333005e3cf46398217192e02644d982ef00a257441de839501221f7405783f708820ff429f816f05950266a2883572b0a31cc64b82170616109c79e848d06660604205853b095612d40db8099068a04f405180af846a3d948bf826902c6550a051c3f70882024e15383fc812305241fe916680ef001c005831d00fe0c6c006807703a615240118c7480ef001c18a800d096e024c0174033831e06740ee4013800e002c18d831d001a004c03b80db006a02e2009c00700160c7403f8315001a004c048853b0aa215244628333062a0c6c2ab8cfd027a02840a985d90d8e2ba464c8aaf00650286171841f06b102460058315001a231418e800700260cccad780ab0cf2003461d800b00fe0c542ba87052ec60aec0174013800e0c540068013096e00bc0488c89012753e40ea4091801a0c54462800a8027001c005831b062a0c7c006801301220ef40d580511366008c0c680dc812302440098315001a02ac61d8beb08d9) (ReplayFast.packedGroup 6 0x1ca40cb83850c2a187431380350072075200fc01f01a2008c1638201007600cc394938710ca21541938020803f007c01dc0f7166e00ec011805900f2093c1cb82c7169a2d2429f879f06e60a9c09e40d18aba2dca03ccb3700760e9c5604059858e2d2c05f807906ba016443387e9066a04f203cc03b166e008c0ff8721009a094c0008225058e0e9c03c80bf00b20206683886480b32d2c2b08059169101e659b8079103d00ee068803b169604f406e853b01025b5c01140dd858e4eb4432885526a22d3a068c563169100ee5a482c701a2120c59b865d007615ac43387e909a61c845398b4d027a02fc2a4833524be0d742e480010736253c2be80dd260503de59b8b25032a04f205cc633165902de054800103fe253c16e80c1019102d6bab802280c7475c764913f157d016600397148067008c94f83930046042c01980f7070a0a84313861d0c2a0e0c19786ad240652dc08e80650e0e002c0ea810100720c94189863f044500ce0198065023a008c02882e307520b92019d4b700ca047408580f724060e0c011801f00a20e1430e86b50d5a1c1c09482fd04a202dc05a805908c20a0405c81ef03ea018c21e81cf09f6130401940598b8601641d48b2d0d962cac08d8b2e80b319545c386cb16fa01645c7412980ca042c063411fa53e008a08ed6e90045021604282a882371b6422b4117817e1c3a009c39b002504562a88044811f02fc388407f811e01fc02f409f813e008a088c0bf0e19042e0ff8022820750b4264850507ae4db207fd6e900a103f6394802281ef063c01140ed83e6008a03cc8911581008e01189e90086120c04840438046010c102806f00f203da021c02300ca010c20d82e10d8e278c4f289c10a0e214c90683770662273a021c0231e0603b2011c9f90046010c00f89ec8087008c02189cf0cbe03f41c582e10e4214fc2ae80ff1bf6577c8f189c10302499207fc2e10a7e1f644328855264227ba011c043139e0b8439089e5080a062407f89ed0a7e15744af84190046279a07fc2e100861c840c48405139e03fc2a181ac81ff0b8409e8afd10ca21549a889ee808703f407f841b1bce010c4f340ff81fa0e2c17095dd250a278c0c085470dba27b429f855d017e4e1207ec13d05c208e436882e10d8e16fc4f4406d800201b2017ce81297a03a2015c671005d006e338801a802719c4015400b8016004a01ac035002503ee1f280128003000400940f58476004a078c671037503b6395801281d7091400940e9a516004a073cd6500250396391801281c7574400940e1a95e004a06fcc850025037664d801281b71dd400940d9945e004a066c74b0025032641a8012818f19c420840bd9332004a05dc83b002502de3388dfe816b19c46db40af848e004a054d7450025029eae48012814b2ffc00940a3aeca004a04fc83d00250276b39801281374a440094099861e004a04ad70500250246b6e8012811f17a4009407f8bce004a03ec677002501ee333801280f3199400940778cc6004a039c643002501c6320801280df1cfc009406d8d0a004a034c689002501960f0801a80c3475c57c40578a7e1f6202ad4b90bb2527432e8ac280a3063c02887072caa0e4c90196eb03fe002c19686ad0d6a0cbc0cb838503a6019430a861d0c4e00e406183250626037461783e703e1014694f8393003e006c009805515a6063c1c282870896004c9018051058a0f141e0863103f60bd2028d4b90026014422b8ac680a31b7436c805080ab06fc5638ad3077652e429f88ad113a1b7456b4051a53e063c2258ada805f1ca40c7839301565bac0ff974b2d760f2200dc193005e006a027c69700dd01161cd8cd880831b1c221403f8d92081a012c6ad059d008e0c081a8802b0e4c1114013804a27cc0288573008a004c19f8b910d8e586402096af002a008c5538bb317c6320c57d4023867e2e4436396af007e008c5348add162a2afc37080bc8047010401f833f009e008c387885b10a648341bb807b1521008e011833e802b07fc19f80230029013e01f833f009e29ba022c9f300a200941cd804480a32e445ca803f00a2214c8eb8e070de5014601f833f26422e02024c39b019901062ec833e804b2e445b5833f0d8e00fc5b189770c662e0200ec6c70a7e124c36a80e10a1a4f8c19a84e10b26104c0b396fc8037007438181ff0036063c39496e92caa0e4c1c286ad0d820a8401281ef008205c4620404583fe00aa01fc03f16ee5d5c4f9403f96ee00fc4f9404388f627a201fcb91067e348401f8c771256312c3ff8b4a807f07fc19f86c71a420f34026835d12560cd419f884910aa00fc97f8c3e807f211c8eb884910aa0cfc34a92ff183d00be2b980138726063c009402396820e3453e4015ad5e15cc1e9814b2d82020c01183b3002900ae2b9802a804700ac37387390cda008ca1e8721008a00bc98981a70df20824363848314a2276c4e482890c76141c42d968708d211ac76d402f8e6a1b9c39c866d0bf20114011943d04fa010cb54922500920ef490982351aea205401f802e8093008c02285f9008601241e1404389062e4428586e70e7219b40218e5d08f6120c3738739287a1264284845d086e30dc0638c308093011424185f90dce1ce4336943d2d5248949b782710b120bb2022c9e90bf250f439a86e70e7219b413e8023008a)))) (q (q (ReplayFast.packedGroup 6 0x82004c08d071607fc04a886510aa00242ae853f12be206c00981810aa2075408880c50bb1002600c809510ca215443387c7011a0e2c0ff8001003a047c0059655031e2cac1e1832300121b741a0401d80320e2c00080b10026007422040b18a86026e31c8110812b015c04a408d8136023405880bb10a6475c031913f01fd02ee05f808f00623412058c09b011a1b7405d811d1bb21c9c4328855259e114204dc0bb017e026c127880101624cfc106863910ca004c42a8de71a0902ee2ae845b00ad026e05f809510ca21540478507006229e204ad75b18ae2bf457b408d811a214c8eb80572eb62eba046c0b9022d01d600c829d01ae0332034c3b50676097c16140378da21b1c017c53f2709004600c802f0002042c01b8011027a0f241e5838b06ba01a4363812f0cf621242fb949080d31724034401180320044085807480230e4c048839b011a00641c5802f027a1b1c0008011006e042c31d828b0a0e216c42c87b10fd2029c080811b00460f2c1ae833501ce5d5c063853f0cc249aca3886990dee143c2888bf6806f155c085809b014e156c0118037012a052c0f98191018d02560118557286204aa01bc019005e042c04a809b014e008c2ad8037017e0e4c1cd85570002050403c83cb017603b40fa974b074204aa03cc181032201e419e80d081770064000802301ca031a04dc5570ac61574011943116b9025600c800102160e2c1e4407580020f22017c023003200040ff83c90716025408c80bd01b20f4408a802f00a10176377814b0a0900be00c81ff0242025400083cb0fae0364017824900ba33ac52380d701aa01d417d80bb01ea328409c80e080bb006404d4051817a01441cf83bb05560b5421a86370219014605e86fb076a0d8c028805d0579048608a80a08233036416b4115803207fc00083930791036601180190002036411b41078d8e049c8ed40f997f22acc3ea8bc0805b00b45f287d5176903c66ec8d2d160219745fc8ab32e4e2f02058c65d0cae314a055c39b000203142a89688814b11ec009408b80320292043c133023100c62a18030809b11945ee40458a7a004a020c24f05fd00ae01980ee8033006409e401f8d1e013a00cc161004607fc00c815907360f2413f8319003e0bec24480130aa2045406283ed177a1da492981d50c8e02c41ad401f804607fc0b0839b0792056413f88410056007c07795af024500662e981610056011401181ff0aa224ac020804d01e20064008808701165c44928408b82c2011400f802303fe155c0b58258810f011400f85c90242175c14f8301032a5094596404d82c200ac022801f07161104055855d06ba49442eb82aa80930e9c5ce403d98ca12a200fc13d0d8e008c0ff8161008a01341ae803d010e246400f850b0091021e424884710aa475c69485811049012601e813d008a1b440b086c7004607fc0a7853b115a155c650403d804607fc09e8161008a01341ae86510d8e18bc1c58c212ba621642ab87e91232161c63e401f804607fc0b080ab01e2011409e86c70da2115c015812f12325a44285801f007a0dac1b6814b2db6110418c805f020e2dd200fc13d0bae011436386d108ae05840158023003e1142022c483014d00ae011811d005500c60068012805b2acc8588aa88053082c14f400d8a760034043808b00920314098810b131d0036006802d0a7608ac022400d852a03141cd853b049a000400681d903aa4d7c0998161008a01240ac9253006208ac323836f005203e4157814e806300c411540038006168a078c00301e1058600182528143000c050406b800601aa0afc00314790576001891482b7000c0f140b3800602ca0abc0031a390556001843882a7000c217415180062b52077c00301dd053e0018304829b000c1bc414980060a120a2c0030fb9050e0018a628283000c557413f800631ca09dc003155904e60018876826f000c1fb412b80061e3a094c003079d046e001890c8203000c48440fb8006232207bc0031669039e0018b7081c3000c2ba40dd80062b4a068c00317f9031e0018b7c817b000c17140a780062da204fc003171d02460018b46811b000c541407980062ada037c0031195011e0018b86807b000c0634035802600760238176801f00042a482372ec6186c09980bd0a2d000e0018091013e03ec070800f0aed006e0988124801f000c000806f014e07fc37283cb17d2000c03780010069000e04680030046003c2b8813d0aae006c01e862f017e045c42c885d0b721fa43a8925f0ba223c400e80788007008c0078571027a0234001839b00361754020803d022e21642dc87e90c16497c2e485fd07e24f8c207408d8046003c2b9848316b5003e0018db50216003c56440038216000c00d800f1569000e001801b006d01e62418c5280370e2c00d802303fe122400980c52e3a01e42a881330c52023203cc5510271006e00d848307f9019616f8a77071a2cea02cc25d0d5a032a01dc03b060d01460288abe807704c419540398322008a00fc1ff0ade3282009c2c7003e008c0ff8013014e000403780910dca0f2c5f4803581ce0a0c03440138046007c690855500262d2c05f859d1691004e00f802300ca2cdc0ff85732c320f4c07d8013027a207c0018c2108a6216c1f8862b03a2120c60e401f96b2008c00f803b0e0e063c08f839303fe) (q (ReplayFast.packedGroup 6 0x2b3400d80050922007c014801d828203dc05e8157000a031c29f801d0392039a014c00700520e9405080bf005a2f7402d8a8c805b001429f868b17b500a60028007005201a40aa83c7061200b4249850d221d00a60028007017e02e42df8d2d0d162eb200fc0190002420c80d912314ae3dba00dc005027d005e00c8001002e042c1e14017800a369400883bf000a053c29d85f9027a028403580bf001b2ce40488ee714e1001605a80050045002600c8001018a2f2406f4005800a002400d80fd0066022c07781530052005c0068044802f02f42ae935910d20e64409839b01fa07fc00f80172c4610ea00bc0bd0302061c0098d27092a02f4693870b092e0d5400b4029817a00a41b44017817a197c31a870b18b20d3c00b403380320e6c000894f0042032400c808b02960e6c0ff8001018253e416e81ef0a2606dc0d781028037006405e855d0022000400d811f0dde052c01a80330026154401d805100ea00dc1d9810f019e016201bc0190002253c01b80c3040500ee00c855100e200d405e8001071604f44a7844306ba00dc33d80c30b9250ac0364033817a157429e801f006500d605e865d0cae01041f540338a7a00cc05e886902261bcc1b24033823e00cc2318c5905160d62019c47b0585006e00d80a0805b02f432e93390b321b74184401b803207fc0008393001659540c783c3070a0dfc30a861d174601b2004c2d7000b002400280a68013001400d8009005a14fc00e80bf01ba14fc2ad885324c64a8435086990cc203ec037843510b6214c30392630d3a125c24a8529002e1764485402d803207fc000839b08f600d200dc005018e022c08e8005025214fc2ad843500661f843c980a5026e00ec05f801b011e17640a4865924d6216c42984970ff6498c294802d06ea025c0c1403b8036027a019c0050066006e00c800128b603ac05484350ab614fc03a811d03fe04dc047885324c614a40c0847b0026006c28a8d971851006e2a8849900761ab401e8ab9028e006a01ec499082a3dda019c005014a10d42ad853f023a00cc294881310ba04dc04740338a7e04741698137011e00b41d5837510a61764626809e805b00642a881ff00f60b4c0008011224242048b28a5707663db48a681c7010a019a012c47b014d008600c80aa8013031c002c01903fe002401080050026150c31c80250106044442991d70066052c1b58243015e5b042ab802d15f242c44004033803218e42a18033007e03ac02b8dd9007a03c201fc6390a86044442980bf006605340a1803f0da21ffc2ae8433009e35040a8403f95b211040318b9e807b08fc85892a7007900960028013004a11ec3778005002618e42a1811110a6475c42c87e910b618ac0108009093200b41278b61254e155c2ae815b007e3142016c0330c72015c05f804d0aba2f84a4e80278cbe2b0a012c019000a004c31c8543004a044442991d724c60024019802100ae12640ff80011bb2009c078805d254e1ffcb7b8d3102a2060403a802d01aa00f405486eb01c61134120805f09f60854275812d02120492016c075263207bc0a38240804f00cc02486cb01f242c40164025804e0092024cb2d074a300a013c0270b9200140098021001200cc0ff80490296093c025929507fe0abc0c680d2809700cc31c8057017e30942ab847b009a2f84a4e865f00a9012600c86390a86044442d85e500ae02fc0ff80012e96376407883c30e622f84219802d09725bdc2858151040602b40e681c7089d009e00c80a90b92001400986390a860084004803300fe021c1ae82fb017e015c08380f10e6200b2012c01900120084008807d000a00cc24c81ff000217c4a2080890852109409c836f0786009402584f12e410096009854300220e2c1d98a9f004e214c6ec8b1300c1001600c85510002009406d8019004a00141c580210bb21544004849903fe06d4024807b00ee59ac92b94f900ba30a409c405d803201ec32680331bb2574c0a64049803201c40364025800a004401085d90716045c42983b3001200cc0248019002201f42e480870aa201c40ff80010c523724a218459020a0f840318c1b165a1bbc01280ca80930064008807d000a00842ec838b022e214c8eb83b3010e02fc2a88009006600040e380c3014601fc6fe88891bb22c4c95385bf0079001600c80210bb21544004803303fe00041e18005018600dc024962500ae2ad2024c019017e01c40198dd900ae1c3c42991d7009234b499c80f88093004405f870f10a6475c019853f0e620124059815080af110485e83fc806f00642a8807103fe000416e836d0a260fb402e966b0d2601b2002c019004207fc00083c3294a1544038971d0c5204c4099800506de036c16c9443185655ba002c0190aa207fc0ea81812e3a04c4010800100120f0ca52973f00660dac14182751bb2027401b82f101d207ac312829925ea015c16084bd000900de58980331bb2053457c803710ca2b64220885508e1015e00c81d5030200041108a950bde1104049813c804300640ff8001073608940108013018a1922010c019001207fc0008225073601cc02b8019017e4bfc42991d708f60e6c019804d0aba2f8457c85990cbe02dc0a8400980320004046838b0012253c010807300af026454c8275041e08aa010c009023a0234220853f00ae219442a801d817e) (ReplayFast.packedGroup 4 0x21943f48855066a0d741e1838b1a09002e00c800f017e07fc000800b07860e2c0408007027a1c5c01385988017003c0048011017e0034345813d0a1a001c08f835d07661bdc0058847158e2cf422081d6801f006405f813d001a14340ff8007000200c41129379031500360048005000e04f408f82df16760034562868d1d42219453b885526ea0084009400d8012001416f80bf000e047c045806514ee18ec2df8b5a8017006411b86130a9207fc002800f029d0026008800b07660efc0028da5029e00242a480e080170064000804303fe0f0c1c98225000a04f405086c70016003400a819516561a2c5944015827a1b1c0028b3b0d162cf2006c01d0017028409e86c71256004c2a1800d004a11ec0ca8b268013008c00c800b002e0e6c03980150012004a00ac0190016005c1cd81ff00020f0c0028da5029e0d7400a853b011600ac04d802b017e053400288590fd20cd40a24015803200040058017073607fc1e180051b4a014a005c019023a008c0ff800b0029005e002801b0302007c05e81570282005c014819102bd00a6002815d067a04ea00bc017003e050405e8157003606041c58005004601e429f808f19de039a00fc01b030200e405080bf003e03e439781e5067a2cf200fc0070aba00ba00dc017071600441dc80ed026a))) (q (ReplayFast.packedGroup 2 0x7fc003800124be0cd42e4835d06920f0c1f8838b09ba1a840794015801e219c3f4800b001a04f40048015284a110c6a840158016003409e80118596098c155400f801604f438b839e801700640068009027a000405f868b001e002c0088717254e2d84a2c8627046e2d72008c019017e07fc09e800110ce) (q (ReplayFast.packedGroup 1 0x8c00280010aae15842ae856328623112000c13d001a002c008800b027a110c00c80770012002c00a83bb001e219c3f485b9023e0d6409e800d0a1a) (ReplayFast.packedGroup 0 0x1017a055c00280e7014e11ec0098003018e25dc31980468003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34667 : (runProg 6 (evenMask 217) (s34667,get4 s34667 0) p34667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h64 h78 h90 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34667 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z7304,(R u1 Z4 1)⟩,⟨(R u96 Z790 96),(R Z4957 u15 15),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1813 u103 103),(R Z5573 u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2727 53),Z6614,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4068 u15 15),(R Z7457 u95 95),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R (R Z5086 u26 26) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u40 Z2036 40),(R Z5829 u124 124),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2906 u104 104),Z6859,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4303 u26 26) u90 90) u124 124),Z7609,(R u68 Z372 68)⟩,⟨Z1189,(R Z5267 u103 103),Z1189,Z1189⟩,⟨Z2237,Z6150,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z599,(R Z4610 u124 124),(R Z7767 u64 64),Z599⟩,⟨(R Z1495 u95 95),(R (R (R Z5404 u26 26) u90 90) u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 (R u40 Z2456 40) 48),Z6370,(R u48 (R u40 Z2456 40) 48),(R u48 (R u40 Z2456 40) 48)⟩,⟨Z3418,Z7164,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R Z7391 u64 64),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),(R Z4997 u15 15),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1848 68),(R Z5661 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6690,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4118 u15 15),(R Z7485 u64 64),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),Z5136,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2121 121),(R Z5872 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6906,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4380 u103 103),(R Z7656 u95 95),(R u65 Z430 65)⟩,⟨Z1231,Z5312,Z1231,Z1231⟩,⟨Z2308,Z6222,Z2308,Z2308⟩,⟨Z3211,Z7069,Z3211,Z3211⟩⟩,⟨⟨Z641,(R Z4679 u114 114),Z7810,Z641⟩,⟨(R u78 Z1546 78),Z5426,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2576,Z6440,Z2576,Z2576⟩,⟨Z3488,Z7194,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,Z7413,(R u68 (R u65 Z64 65) 68)⟩,⟨Z947,(R Z5032 u15 15),Z947,Z947⟩,⟨(R Z1919 u103 103),(R Z5705 u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2782 117),Z6737,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4176,Z7520,(R u78 Z268 78)⟩,⟨Z1118,(R (R Z5196 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u106 Z2180 106),Z6014,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),(R Z6958 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z525,(R Z4491 u114 114),(R Z7686 u64 64),Z525⟩,⟨Z1364,(R (R Z5336 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2356,(R Z6292 u64 64),Z2356,Z2356⟩,⟨(R u96 Z3305 96),Z7095,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4905 u15 15) u26 26) u90 90),Z7849,(R u78 Z692 78)⟩,⟨(R u96 Z1652 96),(R Z5485 u124 124),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2660,Z6502,Z2660,Z2660⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3880,(R Z7435 u95 95),(R u4 Z150 4)⟩,⟨(R u4 Z978 4),(R (R Z5057 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1974 u104 104),(R (R Z5741 u103 103) u114 114),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2822 53),Z6790,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4254 u26 26) u90 90),Z7567,(R Z333 u103 103)⟩,⟨Z1153,Z5220,Z1153,Z1153⟩,⟨Z2213,Z6074,Z2213,Z2213⟩,⟨(R u57 Z3014 57),(R Z7005 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4532 u103 103) u114 114),(R Z7731 u64 64),(R u4 Z557 4)⟩,⟨Z1404,(R (R (R Z5368 u26 26) u90 90) u103 103),Z1404,Z1404⟩,⟨(R u48 Z2407 48),Z6324,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3372,(R Z7128 u95 95),Z3372,Z3372⟩⟩,⟨⟨Z736,(R Z4936 u15 15),Z736,Z736⟩,⟨Z1712,(R Z5537 u103 103),Z1712,Z1712⟩,⟨Z2683,(R Z6566 u64 64),Z2683,Z2683⟩,⟨Z3608,(R Z7262 u95 95),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R Z7331 u64 64),(R u1 Z11 1)⟩,⟨Z811,(R (R Z4963 u15 15) u124 124),Z811,Z811⟩,⟨(R Z1817 u103 103),Z5577,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2735 53),(R Z6626 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4078 u15 15) u103 103),Z7461,(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),Z5101,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5837,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R Z2910 u104 104),Z6878,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4309 u26 26) u90 90),(R Z7629 u64 64),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),Z5290,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨Z3158,Z7041,Z3158,Z3158⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4620,(R Z7780 u95 95),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1499 u95 95),(R (R Z5408 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6390,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3425,(R Z7169 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R Z7397 u64 64),(R u65 Z29 65)⟩,⟨(R Z911 u90 90),(R (R Z5003 u15 15) u103 103),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1860 68),(R Z5684 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),(R Z6700 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4130,Z7490,(R u65 Z219 65)⟩,⟨Z1088,(R (R Z5145 u103 103) u124 124),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z5966,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z6915,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4401,Z7662,(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1276 121),(R (R Z5318 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,Z6236,Z2319,Z2319⟩,⟨(R Z3235 u64 64),(R Z7073 u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4695,Z7824,(R u78 Z680 78)⟩,⟨Z1571,(R Z5451 u124 124),Z1571,Z1571⟩,⟨Z2613,Z6454,Z2613,Z2613⟩,⟨Z3495,Z7199,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,Z7420,(R u4 (R u1 Z90 1) 4)⟩,⟨Z954,(R (R Z5043 u15 15) u114 114),Z954,Z954⟩,⟨(R u40 Z1937 40),(R Z5720 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u117 Z2789 117),(R Z6747 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,Z4185,(R Z7530 u64 64),Z281⟩,⟨Z1124,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1124,Z1124⟩,⟨(R u106 Z2184 106),(R Z6026 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2948 57),Z6967,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z535,Z4500,(R Z7696 u64 64),Z535⟩,⟨Z1375,(R (R (R Z5352 u26 26) u90 90) u103 103),Z1375,Z1375⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6300,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3323,Z7105,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z696 78),(R Z4917 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R Z1656 u95 95) 96),Z5502,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2666,Z6524,Z2666,Z2666⟩,⟨Z3581,Z7235,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3884,Z7442,(R u4 Z155 4)⟩,⟨(R u4 Z986 4),Z5069,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u40 Z1979 40),(R Z5748 u103 103),(R u40 Z1979 40),(R u40 Z1979 40)⟩,⟨(R u117 Z2843 117),Z6803,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4272 u26 26) u90 90) u103 103),(R Z7577 u64 64),(R u4 Z340 4)⟩,⟨Z1161,(R Z5232 u124 124),Z1161,Z1161⟩,⟨Z2219,(R Z6098 u64 64),Z2219,Z2219⟩,⟨(R u121 Z3038 121),Z7013,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4540 u103 103),(R Z7739 u95 95),(R u4 Z564 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R Z5372 u26 26) u90 90) u103 103),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2415,Z6336,Z2415,Z2415⟩,⟨Z3378,(R Z7136 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z744,(R (R (R (R Z4941 u15 15) u26 26) u90 90) u103 103),Z744,Z744⟩,⟨(R u106 Z1740 106),(R Z5541 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2699,(R Z6574 u95 95),Z2699,Z2699⟩,⟨Z3633,Z7270,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7352 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4974 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z5582,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z6644,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4100 u15 15) u114 114),Z7472,(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),Z5111,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2083,(R Z5856 u114 114),Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6886,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4328 u103 103),Z7639,(R u1 Z398 1)⟩,⟨(R u96 Z1213 96),(R Z5301 u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u48 Z2261 48),Z6176,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3181 u64 64),Z7048,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4636,(R Z7789 u95 95),(R u78 Z629 78)⟩,⟨(R u96 Z1528 96),(R (R (R Z5412 u26 26) u90 90) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6402,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3441,Z7185,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z7401,(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z5009 u15 15) u103 103) u124 124),Z917,Z917⟩,⟨(R u53 Z1874 53),(R Z5694 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z6708 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4146 u103 103),(R Z7503 u95 95),(R Z250 u14 14)⟩,⟨Z1093,Z5168,Z1093,Z1093⟩,⟨(R u106 Z2171 106),Z5978,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2936 121),Z6935,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4412 u124 124),Z7671,(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1282 u90 90),(R (R (R Z5324 u26 26) u90 90) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,Z6262,Z2342,Z2342⟩,⟨Z3258,Z7078,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z684 78),Z4708,(R Z7829 u64 64),(R u78 Z684 78)⟩,⟨(R u96 Z1644 96),(R Z5459 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2636,Z6478,Z2636,Z2636⟩,⟨Z3531,Z7211,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,Z7424,(R u68 (R u65 Z116 65) 68)⟩,⟨Z964,(R Z5047 u15 15),Z964,Z964⟩,⟨Z1957,(R (R Z5726 u103 103) u114 114),Z1957,Z1957⟩,⟨(R u53 Z2808 53),Z6761,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4210 u103 103),Z7542,(R Z306 u15 15)⟩,⟨Z1128,(R (R Z5206 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u106 Z2188 106),Z6044,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3000 57),Z6979,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z543,Z4508,(R (R Z7704 u64 64) u95 95),Z543⟩,⟨(R Z1388 u95 95),(R (R Z5358 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6308,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3337,Z7110,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z700 78),(R Z4922 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1663 1),(R Z5507 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,Z6538,Z2671,Z2671⟩,⟨Z3586,Z7244,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3930 u103 103),Z7448,(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R (R Z5074 u26 26) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 Z1986 40),Z5794,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2859,Z6827,Z2859,Z2859⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R (R Z4293 u26 26) u90 90),(R Z7587 u64 64),(R u40 (R u4 Z347 4) 40)⟩,⟨(R Z1176 u95 95),Z5250,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2223,Z6116,Z2223,Z2223⟩,⟨Z3072,Z7020,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z580 68),(R Z4548 u103 103),Z7751,(R u68 Z580 68)⟩,⟨Z1447,(R (R Z5389 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2443,Z6344,Z2443,Z2443⟩,⟨Z3385,(R Z7143 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z753,(R (R (R Z4947 u15 15) u26 26) u90 90),Z753,Z753⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6592 u95 95),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3641,Z7284,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7366 u95 95),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4978 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1834 4),(R Z5655 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z6678,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4108 u15 15),Z7481,(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),Z5130,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5863 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2921 57),Z6899,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4355,Z7649,(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),Z5306,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨Z3206,Z7056,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z634 78),Z4644,(R (R Z7795 u64 64) u95 95),(R u78 Z634 78)⟩,⟨(R u78 Z1536 78),(R (R (R Z5416 u26 26) u90 90) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6418,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,Z7189,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,Z7408,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R Z5024 u15 15),Z941,Z941⟩,⟨(R u117 Z1905 117),(R Z5699 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),Z6731,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4167 u114 114),(R Z7511 u64 64),(R u78 Z256 78)⟩,⟨Z1108,Z5186,Z1108,Z1108⟩,⟨(R u106 Z2176 106),(R Z5994 u95 95),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2940 121),Z6941,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4420,Z7682,(R Z515 u15 15)⟩,⟨Z1347,(R (R (R Z5329 u26 26) u90 90) u103 103),Z1347,Z1347⟩,⟨Z2347,Z6282,Z2347,Z2347⟩,⟨(R Z3263 u95 95),Z7083,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4722 u124 124),Z7843,(R u78 Z688 78)⟩,⟨(R u96 Z1648 96),Z5477,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2646,(R Z6490 u64 64),Z2646,Z2646⟩,⟨Z3539,Z7223,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3876,Z7431,(R u4 Z144 4)⟩,⟨Z969,(R Z5052 u15 15),Z969,Z969⟩,⟨Z1970,(R Z5730 u103 103),Z1970,Z1970⟩,⟨(R u53 Z2818 53),Z6781,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,Z4239,(R Z7563 u64 64),Z328⟩,⟨Z1137,Z5214,Z1137,Z1137⟩,⟨Z2198,Z6058,Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z6992 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4521 u103 103),(R Z7726 u64 64),(R u4 Z548 4)⟩,⟨(R Z1392 u95 95),(R (R Z5362 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u48 Z2402 48),(R Z6316 u95 95),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3353,(R Z7119 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z704 78),(R Z4928 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1692 65),Z5528,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,Z6556,Z2678,Z2678⟩,⟨Z3595,(R Z7248 u95 95),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4049 u15 15),(R Z7452 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R (R Z5080 u26 26) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u40 Z2031 40),Z5816,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2894,(R Z6847 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4298 u26 26) u90 90),(R Z7598 u95 95),(R u68 Z361 68)⟩,⟨(R Z1180 u95 95),(R Z5263 u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2232,Z6132,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7031,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4600 u114 114),(R Z7762 u64 64),(R u68 Z589 68)⟩,⟨Z1470,(R (R (R Z5394 u26 26) u90 90) u124 124),Z1470,Z1470⟩,⟨(R Z2450 u112 112),Z6354,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3412,Z7150,Z3412,Z3412⟩⟩,⟨⟨(R Z757 u95 95),(R (R (R Z4951 u15 15) u26 26) u90 90),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1789,(R Z5563 u124 124),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R (R Z6598 u64 64) u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3649,(R Z7289 u64 64),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,Z7305,(R u1 Z8 1)⟩,⟨(R u96 Z792 96),(R Z4958 u15 15),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1814 u103 103),(R (R Z5574 u114 114) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2728 53),Z6618,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4074 u15 15),(R Z7458 u95 95),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R (R Z5087 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5833,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2907,Z6860,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4304 u26 26) u90 90) u124 124),(R Z7617 u64 64),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),Z5277,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,Z6154,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7037,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4612 u124 124),(R Z7768 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1496 u95 95),(R (R (R (R Z5405 u26 26) u90 90) u114 114) u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u48 Z2458 48),Z6374,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3420,(R Z7166 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7393,(R u65 Z26 65)⟩,⟨Z887,(R Z4998 u15 15),Z887,Z887⟩,⟨(R u68 Z1853 68),Z5678,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z6692,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4120 u15 15),Z7486,(R u65 Z213 65)⟩,⟨Z1070,(R (R Z5142 u103 103) u114 114),Z1070,Z1070⟩,⟨(R u121 Z2123 121),Z5895,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6907,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R Z7657 u95 95),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5313 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2313,Z6224,Z2313,Z2313⟩,⟨(R Z3232 u64 64),Z7070,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z644,(R Z4680 u114 114),Z7812,Z644⟩,⟨Z1564,Z5427,Z1564,Z1564⟩,⟨Z2581,Z6442,Z2581,Z2581⟩,⟨Z3489,Z7195,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,(R Z7414 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z948,(R Z5034 u15 15),Z948,Z948⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u117 Z2783 117),Z6738,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4179 u124 124),(R Z7521 u64 64),(R u78 Z269 78)⟩,⟨Z1121,(R (R (R Z5197 u26 26) u90 90) u103 103),Z1121,Z1121⟩,⟨(R u106 Z2181 106),Z6018,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2945 121),Z6961,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z526,(R Z4492 u114 114),(R Z7687 u64 64),Z526⟩,⟨Z1367,(R (R (R Z5337 u26 26) u90 90) u124 124),Z1367,Z1367⟩,⟨(R u48 Z2362 48),Z6294,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7096,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4907 u15 15),(R Z7850 u64 64),(R u78 Z693 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5486,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2661,Z6514,Z2661,Z2661⟩,⟨Z3548,Z7230,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,Z7439,(R u4 Z152 4)⟩,⟨(R u4 Z980 4),Z5058,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,(R Z5743 u103 103),Z1975,Z1975⟩,⟨(R u117 Z2833 117),Z6791,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R (R Z4258 u26 26) u90 90),Z7574,Z334⟩,⟨Z1155,Z5221,Z1155,Z1155⟩,⟨Z2214,Z6082,Z2214,Z2214⟩,⟨(R u57 Z3015 57),(R Z7006 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4536 u103 103),(R Z7732 u64 64),(R u4 Z560 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z5369 u26 26) u90 90) u103 103),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u48 Z2409 48),Z6330,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3373,Z7132,Z3373,Z3373⟩⟩,⟨⟨Z738,(R (R (R Z4937 u15 15) u26 26) u90 90),Z738,Z738⟩,⟨(R Z1734 u42 42),(R Z5538 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2684,(R Z6568 u64 64),Z2684,Z2684⟩,⟨Z3613,(R (R Z7264 u64 64) u95 95),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7332,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4964 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5578 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6634,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4080 u15 15) u103 103),Z7464,(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R Z5104 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5853 u114 114),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R Z2911 u104 104),(R Z6880 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4310 u26 26) u90 90),(R Z7631 u64 64),(R u1 Z392 1)⟩,⟨Z1209,Z5291,Z1209,Z1209⟩,⟨Z2242,(R Z6166 u64 64),Z2242,Z2242⟩,⟨Z3175,Z7042,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z626 78),(R Z4626 u114 114),(R (R Z7781 u64 64) u95 95),(R u78 Z626 78)⟩,⟨Z1500,(R (R (R Z5409 u26 26) u90 90) u124 124),Z1500,Z1500⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6392,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3427,(R Z7171 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7398,(R u65 Z30 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z5004 u15 15) u103 103),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u68 Z1864 68),Z5685,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6702,Z2753,Z2753⟩⟩,⟨⟨Z225,Z4134,Z7499,Z225⟩,⟨Z1089,(R Z5146 u103 103),Z1089,Z1089⟩,⟨(R u106 Z2163 106),Z5970,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2933 121),(R Z6916 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4403,Z7663,(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u121 Z1277 121),(R (R Z5319 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2321,Z6254,Z2321,Z2321⟩,⟨Z3237,Z7074,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z681 78),Z4696,Z7825,(R u78 Z681 78)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5453,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2623,(R Z6458 u95 95),Z2623,Z2623⟩,⟨Z3498,Z7200,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,Z7421,(R u4 (R u1 Z91 1) 4)⟩,⟨Z956,(R (R (R Z5044 u15 15) u114 114) u124 124),Z956,Z956⟩,⟨(R u40 Z1939 40),(R Z5721 u103 103),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2805 u114 114),Z6749,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z291,Z4187,(R Z7535 u95 95),Z291⟩,⟨Z1125,(R (R Z5203 u26 26) u90 90),Z1125,Z1125⟩,⟨(R u106 Z2185 106),(R Z6028 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2951 57),(R Z6970 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z538,(R Z4502 u124 124),(R Z7698 u95 95),Z538⟩,⟨Z1377,(R (R Z5354 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u78 Z2383 78),Z6302,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3331,(R Z7106 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z697 78),(R Z4919 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 (R Z1657 u95 95) 96),Z5504,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2667,Z6526,Z2667,Z2667⟩,⟨Z3582,(R Z7237 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3885,(R Z7443 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),Z5071,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 Z1981 40),(R (R Z5750 u103 103) u124 124),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u117 Z2845 117),(R Z6805 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R (R Z4282 u26 26) u90 90),Z7580,(R u40 (R u4 Z341 4) 40)⟩,⟨Z1165,Z5233,Z1165,Z1165⟩,⟨Z2220,(R Z6100 u64 64),Z2220,Z2220⟩,⟨(R u121 Z3039 121),(R Z7015 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4542 u103 103) u124 124),(R (R Z7740 u64 64) u95 95),(R u4 Z566 4)⟩,⟨(R u96 Z1425 96),(R (R Z5386 u26 26) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2418,Z6338,Z2418,Z2418⟩,⟨Z3380,(R Z7138 u95 95),Z3380,Z3380⟩⟩,⟨⟨Z746,(R (R (R Z4943 u15 15) u26 26) u90 90),Z746,Z746⟩,⟨(R u106 Z1743 106),Z5551,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6582 u95 95),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3635,(R Z7271 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z7359,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4975 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5584 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6646,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4104 u15 15),(R Z7473 u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),Z5113,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2095 57),(R (R Z5860 u114 114) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),(R Z6892 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4340,Z7641,(R u1 Z401 1)⟩,⟨(R u96 Z1216 96),(R Z5302 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2270 106),Z6182,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3182 u64 64),Z7049,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4638 u124 124),(R (R Z7790 u64 64) u95 95),(R u78 Z631 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5413 u26 26) u90 90),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6406,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3443,Z7186,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R Z7402 u95 95),(R u65 Z34 65)⟩,⟨Z935,(R (R Z5010 u15 15) u103 103),Z935,Z935⟩,⟨(R u53 Z1879 53),(R (R Z5695 u114 114) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6710 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z251,Z4154,Z7508,Z251⟩,⟨Z1098,(R Z5169 u124 124),Z1098,Z1098⟩,⟨(R u106 Z2173 106),Z5982,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2937 121),Z6936,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4413,(R Z7672 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1341,(R (R Z5325 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2344,Z6266,Z2344,Z2344⟩,⟨(R Z3259 u95 95),Z7079,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u78 Z685 78),Z4714,Z7830,(R u78 Z685 78)⟩,⟨(R u96 Z1645 96),(R Z5460 u103 103),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2637,Z6484,Z2637,Z2637⟩,⟨Z3534,Z7212,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,Z7426,(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,(R (R Z5048 u15 15) u124 124),Z966,Z966⟩,⟨Z1959,(R Z5727 u103 103),Z1959,Z1959⟩,⟨(R u53 Z2809 53),Z6762,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z309,(R Z4212 u103 103),Z7544,Z309⟩,⟨Z1129,(R (R Z5207 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R Z6981 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z544,Z4512,Z7708,Z544⟩,⟨(R Z1389 u95 95),(R (R Z5359 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6310,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3341,Z7114,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z701 78),(R Z4923 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u1 Z1668 1),Z5508,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2672,Z6542,Z2672,Z2672⟩,⟨Z3589,Z7245,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3954,Z7449,(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),(R (R Z5076 u26 26) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1990,Z5795,Z1990,Z1990⟩,⟨(R u40 Z2878 40),(R Z6828 u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4294 u26 26) u90 90),Z7594,(R u4 Z351 4)⟩,⟨(R Z1177 u95 95),Z5254,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2224,Z6122,Z2224,Z2224⟩,⟨(R Z3073 u64 64),(R Z7021 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4549 u103 103),(R Z7753 u64 64),(R u68 Z581 68)⟩,⟨Z1450,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1450,Z1450⟩,⟨Z2446,(R Z6346 u64 64),Z2446,Z2446⟩,⟨Z3386,(R (R Z7144 u64 64) u95 95),Z3386,Z3386⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4948 u15 15) u26 26) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1782,Z5558,Z1782,Z1782⟩,⟨(R Z2717 u124 124),(R Z6593 u95 95),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3642,(R Z7286 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7367 u95 95),(R u65 Z21 65)⟩,⟨Z859,(R (R Z4991 u15 15) u103 103),Z859,Z859⟩,⟨(R u40 (R u4 Z1836 4) 40),(R (R Z5657 u103 103) u114 114),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2744 117),Z6680,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4112 u15 15) u124 124),(R Z7482 u64 64),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),(R Z5132 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5866 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2922 57),(R Z6900 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,Z7650,(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),Z5308,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2299,Z6206,Z2299,Z2299⟩,⟨Z3207,Z7066,Z3207,Z3207⟩⟩,⟨⟨(R u78 Z635 78),Z4648,(R (R Z7796 u64 64) u95 95),(R u78 Z635 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5417 u26 26) u90 90),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6422,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z7190,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,Z7409,(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R Z5025 u15 15),Z942,Z942⟩,⟨(R u117 Z1907 117),Z5700,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),Z6733,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4171,Z7512,(R u78 Z262 78)⟩,⟨Z1113,Z5188,Z1113,Z1113⟩,⟨(R u106 Z2177 106),Z5998,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2941 121),Z6943,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z517,(R Z4470 u103 103),Z7683,Z517⟩,⟨Z1349,(R (R Z5331 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨Z3292,Z7084,Z3292,Z3292⟩⟩,⟨⟨(R u78 Z689 78),(R Z4724 u124 124),Z7844,(R u78 Z689 78)⟩,⟨(R u96 Z1649 96),Z5479,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2649,(R Z6492 u64 64),Z2649,Z2649⟩,⟨Z3540,Z7224,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3877,Z7432,(R u4 Z145 4)⟩,⟨Z970,(R Z5053 u15 15),Z970,Z970⟩,⟨(R Z1971 u104 104),(R Z5731 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2819 53),Z6782,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u103 103),Z4240,Z7564,(R Z329 u103 103)⟩,⟨Z1146,Z5217,Z1146,Z1146⟩,⟨Z2207,Z6062,Z2207,Z2207⟩,⟨(R u57 Z3011 57),Z6998,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4522 u103 103),Z7727,(R u4 Z551 4)⟩,⟨(R Z1393 u95 95),(R (R (R Z5364 u26 26) u90 90) u103 103),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2403 48),Z6318,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3355,Z7123,Z3355,Z3355⟩⟩,⟨⟨Z732,(R Z4933 u15 15),Z732,Z732⟩,⟨(R u65 Z1698 65),(R Z5533 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,Z6558,Z2679,Z2679⟩,⟨Z3596,Z7254,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4050 u15 15),(R Z7453 u95 95),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5082 u26 26) u90 90) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5825 u114 114) u124 124),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2898,(R Z6852 u95 95),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4299 u26 26) u90 90),(R Z7601 u95 95),(R u68 Z365 68)⟩,⟨(R Z1181 u95 95),(R Z5264 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2233,(R Z6134 u95 95),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7033 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4604,Z7763,(R u68 Z590 68)⟩,⟨Z1472,(R (R Z5395 u26 26) u90 90),Z1472,Z1472⟩,⟨(R (R Z2451 u103 103) u112 112),Z6358,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3413,Z7155,Z3413,Z3413⟩⟩,⟨⟨Z758,(R Z4952 u15 15),Z758,Z758⟩,⟨Z1793,Z5564,Z1793,Z1793⟩,⟨(R u53 Z2724 53),(R (R Z6600 u64 64) u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,Z7290,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R Z7306 u64 64),(R u1 Z9 1)⟩,⟨(R u96 (R u78 Z796 78) 96),(R Z4961 u15 15),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1815,(R Z5575 u114 114),Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z6620,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4076 u15 15),(R Z7459 u95 95),(R u68 Z170 68)⟩,⟨Z1018,Z5088,Z1018,Z1018⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5835 u124 124),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z2908 u104 104),(R Z6862 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4306 u26 26) u90 90),Z7624,(R Z384 u104 104)⟩,⟨Z1205,Z5284,Z1205,Z1205⟩,⟨Z2239,Z6158,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7038,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4614,(R (R Z7775 u64 64) u95 95),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1497 u95 95),(R (R (R Z5406 u26 26) u90 90) u114 114),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6382,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3422,Z7167,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R Z7394 u64 64),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R (R Z4999 u15 15) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1854 68),Z5682,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),Z6694,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4126 u26 26) u90 90),(R Z7487 u64 64),(R u65 Z214 65)⟩,⟨Z1076,(R Z5143 u103 103),Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z5958,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6910,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z436,(R Z4398 u114 114),(R Z7658 u95 95),Z436⟩,⟨(R u57 Z1248 57),(R (R Z5315 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,Z6226,Z2316,Z2316⟩,⟨(R Z3233 u64 64),Z7071,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z651,(R (R Z4682 u114 114) u124 124),(R Z7814 u64 64),Z651⟩,⟨Z1566,(R Z5428 u124 124),Z1566,Z1566⟩,⟨Z2582,(R Z6446 u64 64),Z2582,Z2582⟩,⟨Z3491,Z7197,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7416,Z88⟩,⟨Z950,(R Z5035 u15 15),Z950,Z950⟩,⟨(R u40 Z1928 40),(R Z5717 u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u117 Z2787 117),Z6740,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4181,(R Z7522 u95 95),(R u78 Z274 78)⟩,⟨Z1122,(R (R Z5199 u26 26) u90 90),Z1122,Z1122⟩,⟨(R u106 Z2182 106),Z6020,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,(R Z6962 u95 95),Z2946,Z2946⟩⟩,⟨⟨Z531,Z4496,Z7693,Z531⟩,⟨Z1369,(R (R Z5338 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u106 Z2379 106),Z6296,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3317,(R Z7098 u95 95),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z694 78),(R Z4913 u15 15),(R Z7851 u64 64),(R u78 Z694 78)⟩,⟨(R u96 (R Z1654 u95 95) 96),(R Z5498 u114 114),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨Z2662,Z6518,Z2662,Z2662⟩,⟨Z3550,Z7231,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,Z7440,(R u4 Z153 4)⟩,⟨(R u4 Z982 4),Z5059,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1976 u104 104),(R (R Z5744 u103 103) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2834 117),(R Z6792 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4266 u26 26) u90 90),Z7575,(R u4 Z335 4)⟩,⟨Z1156,(R Z5224 u103 103),Z1156,Z1156⟩,⟨Z2216,Z6086,Z2216,Z2216⟩,⟨(R u121 Z3036 121),(R (R Z7008 u64 64) u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4538 u103 103),(R Z7737 u95 95),(R u4 Z561 4)⟩,⟨(R (R Z1416 u26 26) u32 32),(R (R (R (R Z5370 u26 26) u90 90) u103 103) u124 124),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2412,Z6332,Z2412,Z2412⟩,⟨Z3375,Z7134,Z3375,Z3375⟩⟩,⟨⟨Z740,(R (R (R Z4938 u15 15) u26 26) u90 90),Z740,Z740⟩,⟨Z1735,(R (R Z5539 u103 103) u124 124),Z1735,Z1735⟩,⟨Z2690,(R Z6570 u95 95),Z2690,Z2690⟩,⟨Z3620,Z7268,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,Z7341,(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z4965 u15 15),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1822 4),Z5579,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6638,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4092 u15 15),Z7465,(R u68 Z174 68)⟩,⟨(R u53 Z1036 53),Z5107,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5854 u114 114) u124 124),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u57 Z2914 57),(R Z6882 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4311 u26 26) u90 90),(R Z7632 u64 64),(R u1 Z395 1)⟩,⟨(R u96 Z1210 96),(R Z5298 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u48 Z2248 48),(R Z6168 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3179 u64 64),(R Z7044 u95 95),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),Z4632,(R Z7787 u95 95),(R u78 Z627 78)⟩,⟨Z1509,(R (R Z5410 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u48 Z2467 48),Z6394,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3428,(R Z7172 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,Z7399,(R u65 Z31 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5007 u15 15) u103 103),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1865 u104 104),Z5686,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2754 53),Z6704,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z4142,(R Z7500 u64 64),Z228⟩,⟨Z1090,Z5157,Z1090,Z1090⟩,⟨(R u106 Z2164 106),Z5972,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2934 121),(R Z6931 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4407,Z7665,(R u78 Z467 78)⟩,⟨(R u121 Z1279 121),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z6256,Z2325,Z2325⟩,⟨Z3243,Z7075,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z682 78),Z4702,Z7827,(R u78 Z682 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5455 u103 103),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2634,Z6462,Z2634,Z2634⟩,⟨Z3501,(R Z7201 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R Z7422 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z958,(R (R Z5045 u15 15) u114 114),Z958,Z958⟩,⟨Z1942,(R Z5723 u103 103),Z1942,Z1942⟩,⟨Z2806,Z6752,Z2806,Z2806⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4190 u26 26) u90 90),(R Z7537 u95 95),(R Z302 u15 15)⟩,⟨Z1126,(R (R Z5204 u26 26) u90 90),Z1126,Z1126⟩,⟨(R u106 Z2186 106),Z6030,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6973 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z540,(R Z4504 u124 124),(R Z7701 u95 95),Z540⟩,⟨Z1381,(R (R Z5355 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u78 Z2384 78),Z6304,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3333,Z7107,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z698 78),(R Z4920 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1658 96),Z5505,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2668,(R Z6530 u64 64),Z2668,Z2668⟩,⟨Z3583,Z7241,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R Z7444 u95 95),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),Z5072,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u40 Z1982 40),(R (R Z5751 u103 103) u124 124),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u117 Z2847 117),Z6815,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4290 u26 26) u90 90) u114 114),Z7584,(R u4 Z345 4)⟩,⟨Z1167,Z5234,Z1167,Z1167⟩,⟨Z2221,Z6110,Z2221,Z2221⟩,⟨(R u121 Z3040 121),Z7018,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4544 u103 103) u124 124),Z7744,(R u68 Z574 68)⟩,⟨(R u96 Z1426 96),(R (R (R Z5387 u26 26) u90 90) u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2439,Z6340,Z2439,Z2439⟩,⟨Z3382,(R Z7141 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z749,(R (R (R Z4944 u15 15) u26 26) u90 90),Z749,Z749⟩,⟨(R u106 Z1749 106),Z5554,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6584 u95 95),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3637,Z7275,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7361 u64 64),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z4976 u15 15) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5585 u124 124),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2741 117),(R Z6650 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4106 u15 15),Z7479,(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),Z5114,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2100 57),(R (R Z5861 u114 114) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2919 57),Z6893,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4346 u114 114),(R Z7642 u64 64),(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),Z5303,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2272 106),Z6190,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3183,Z7051,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z632 78),(R Z4640 u124 124),(R Z7791 u95 95),(R u78 Z632 78)⟩,⟨(R u96 Z1530 96),(R (R Z5414 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6410,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,(R Z7187 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,Z7403,(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R Z5011 u15 15) u103 103),Z938,Z938⟩,⟨(R u53 Z1885 53),(R Z5696 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6716,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z253 u14 14),Z4158,Z7509,(R Z253 u14 14)⟩,⟨Z1100,Z5170,Z1100,Z1100⟩,⟨(R u106 Z2174 106),Z5986,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2938 121),(R Z6937 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,Z4415,Z7678,Z493⟩,⟨Z1344,(R (R Z5326 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2345,Z6274,Z2345,Z2345⟩,⟨(R Z3260 u95 95),Z7080,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u78 Z686 78),Z4719,(R Z7831 u64 64),(R u78 Z686 78)⟩,⟨(R u96 Z1646 96),(R (R Z5461 u103 103) u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2639,Z6486,Z2639,Z2639⟩,⟨Z3536,(R Z7214 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,Z7429,(R u68 (R u65 Z118 65) 68)⟩,⟨Z967,(R Z5049 u15 15),Z967,Z967⟩,⟨Z1968,(R Z5728 u103 103),Z1968,Z1968⟩,⟨(R u53 Z2810 53),(R Z6763 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z315,Z4222,(R Z7551 u64 64),Z315⟩,⟨Z1134,(R Z5211 u103 103),Z1134,Z1134⟩,⟨Z2194,Z6050,Z2194,Z2194⟩,⟨(R u57 Z3002 57),Z6990,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z545,(R Z4518 u103 103),(R Z7717 u64 64),Z545⟩,⟨(R Z1390 u95 95),(R (R (R Z5360 u26 26) u90 90) u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u78 Z2394 78),Z6312,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3351,Z7116,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z702 78),(R Z4925 u15 15),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u1 Z1672 1),(R Z5521 u103 103),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2673,Z6550,Z2673,Z2673⟩,⟨Z3591,Z7246,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3958,Z7450,(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5077 u26 26) u90 90) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,Z5809,Z1995,Z1995⟩,⟨(R Z2881 u64 64),(R Z6838 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R (R Z4296 u26 26) u90 90),Z7595,(R u40 (R u4 Z352 4) 40)⟩,⟨Z1178,Z5256,Z1178,Z1178⟩,⟨Z2225,Z6126,Z2225,Z2225⟩,⟨(R Z3074 u64 64),Z7028,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4552 u103 103),Z7759,(R u68 Z586 68)⟩,⟨Z1461,(R (R Z5392 u26 26) u90 90),Z1461,Z1461⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6348 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3388,Z7145,Z3388,Z3388⟩⟩,⟨⟨(R Z755 u95 95),(R (R (R (R Z4949 u15 15) u26 26) u90 90) u124 124),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1787,(R Z5560 u114 114),Z1787,Z1787⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6594 u95 95),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3644,Z7287,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7368 u95 95),(R u65 Z22 65)⟩,⟨Z864,(R Z4994 u15 15),Z864,Z864⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z5658 u103 103),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2745 117),Z6682,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4114 u15 15),Z7483,(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),Z5134,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5867 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2926 57),Z6902,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4368,(R Z7651 u64 64),(R u65 Z427 65)⟩,⟨(R u96 Z1226 96),(R Z5310 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2302,Z6214,Z2302,Z2302⟩,⟨Z3208,(R Z7067 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z637,(R Z4676 u114 114),Z7800,Z637⟩,⟨(R u96 Z1541 96),(R Z5420 u103 103),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6430,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,Z7191,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,Z7411,(R u68 (R u65 Z62 65) 68)⟩,⟨Z944,(R Z5028 u15 15),Z944,Z944⟩,⟨(R u117 Z1914 117),Z5703,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),Z6734,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4172,(R Z7513 u95 95),(R u78 Z263 78)⟩,⟨Z1114,(R (R Z5193 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u106 Z2178 106),Z6002,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2942 121),Z6944,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4472 u103 103),(R Z7684 u64 64),(R Z518 u15 15)⟩,⟨Z1358,(R (R Z5332 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u48 Z2350 48),Z6286,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u96 Z3294 96),Z7087,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4728 u124 124),(R Z7845 u64 64),(R u78 Z690 78)⟩,⟨(R u96 Z1650 96),(R Z5482 u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2658,Z6494,Z2658,Z2658⟩,⟨Z3545,Z7225,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3878,(R Z7433 u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z973 4),(R (R Z5054 u15 15) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1972 u104 104),(R (R Z5738 u103 103) u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2820 53),Z6785,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4250,(R Z7565 u64 64),(R Z330 u103 103)⟩,⟨Z1151,Z5218,Z1151,Z1151⟩,⟨Z2210,(R Z6066 u95 95),Z2210,Z2210⟩,⟨(R u57 Z3012 57),(R Z7000 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4524 u103 103),Z7728,(R u4 Z554 4)⟩,⟨Z1394,(R (R (R Z5365 u26 26) u90 90) u103 103),Z1394,Z1394⟩,⟨(R u48 Z2404 48),Z6320,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩,⟨⟨Z733,(R (R Z4934 u15 15) u124 124),Z733,Z733⟩,⟨(R u65 Z1700 65),(R Z5534 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z6560,Z2680,Z2680⟩,⟨Z3603,(R Z7256 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4052 u15 15),(R Z7454 u95 95),(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),(R (R Z5084 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u40 Z2033 40),(R Z5826 u114 114),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2900,(R Z6853 u95 95),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4301 u26 26) u90 90) u124 124),(R Z7603 u95 95),(R u68 Z366 68)⟩,⟨Z1182,(R (R Z5265 u103 103) u124 124),Z1182,Z1182⟩,⟨Z2234,Z6138,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7034,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4606,(R Z7765 u64 64),(R u68 Z592 68)⟩,⟨Z1473,(R (R Z5396 u26 26) u90 90),Z1473,Z1473⟩,⟨(R (R Z2452 u103 103) u112 112),Z6362,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3415,Z7156,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4954 u15 15),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1799,Z5565,Z1799,Z1799⟩,⟨(R u53 Z2725 53),Z6602,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,(R Z7291 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3719,Z7309,(R u1 Z10 1)⟩,⟨(R u96 (R u78 Z798 78) 96),(R Z4962 u15 15),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1816 u103 103),(R Z5576 u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2731 53),Z6622,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4077 u15 15) u103 103),(R (R Z7460 u64 64) u95 95),(R u68 Z171 68)⟩,⟨Z1023,Z5094,Z1023,Z1023⟩,⟨(R u40 Z2040 40),(R Z5836 u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2909 u104 104),(R Z6877 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z387,(R (R Z4308 u26 26) u90 90),(R Z7626 u64 64),Z387⟩,⟨(R Z1207 u32 32),Z5288,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2240,Z6160,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7040,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4616,(R Z7779 u95 95),(R (R Z622 u14 14) u15 15)⟩,⟨Z1498,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1498,Z1498⟩,⟨(R u48 Z2461 48),Z6386,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3424,Z7168,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R Z7396 u64 64),(R u65 Z28 65)⟩,⟨(R Z890 u26 26),(R Z5000 u15 15),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u68 Z1859 68),Z5683,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R Z6698 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4128 u26 26) u90 90),(R Z7488 u64 64),(R u65 Z218 65)⟩,⟨Z1087,(R Z5144 u103 103),Z1087,Z1087⟩,⟨(R u121 Z2126 121),Z5962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z6914,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z440,(R Z4400 u114 114),(R (R Z7659 u64 64) u95 95),Z440⟩,⟨(R u121 Z1274 121),(R (R (R Z5316 u26 26) u90 90) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2318,Z6234,Z2318,Z2318⟩,⟨(R Z3234 u64 64),Z7072,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4692 u114 114),Z7815,(R u78 Z679 78)⟩,⟨Z1568,Z5429,Z1568,Z1568⟩,⟨Z2585,Z6450,Z2585,Z2585⟩,⟨Z3493,Z7198,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,Z7418,(R u4 (R u1 Z89 1) 4)⟩,⟨Z952,(R (R Z5042 u15 15) u114 114),Z952,Z952⟩,⟨(R u40 Z1935 40),(R (R Z5719 u103 103) u114 114),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u117 Z2788 117),Z6746,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z277,Z4183,Z7528,Z277⟩,⟨Z1123,(R (R Z5200 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u106 Z2183 106),Z6022,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z532,Z4499,Z7694,Z532⟩,⟨Z1370,(R (R Z5339 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u106 Z2380 106),Z6298,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3320,Z7103,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4915 u15 15) u114 114),(R Z7852 u64 64),(R u78 Z695 78)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5500 u124 124),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2665,Z6520,Z2665,Z2665⟩,⟨Z3575,Z7234,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,Z7441,(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z5062 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u40 Z1978 40),(R Z5745 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u117 Z2836 117),Z6798,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4270 u26 26) u90 90) u103 103),Z7576,(R u4 Z339 4)⟩,⟨Z1158,Z5227,Z1158,Z1158⟩,⟨Z2217,Z6094,Z2217,Z2217⟩,⟨(R u121 Z3037 121),Z7009,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4539 u103 103),(R Z7738 u95 95),(R u4 Z563 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z5371 u26 26) u90 90) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2413,Z6334,Z2413,Z2413⟩,⟨Z3376,Z7135,Z3376,Z3376⟩⟩,⟨⟨Z742,(R (R (R Z4940 u15 15) u26 26) u90 90),Z742,Z742⟩,⟨(R Z1738 u42 42),(R Z5540 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2698,(R Z6573 u95 95),Z2698,Z2698⟩,⟨Z3632,Z7269,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R Z7342 u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z4968 u15 15) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5580,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2738 117),Z6642,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,(R (R Z4098 u15 15) u114 114),Z7466,Z175⟩,⟨(R u53 Z1038 53),Z5110,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u40 Z2053 40),(R Z5855 u114 114),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2916 57),(R Z6883 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4312 u26 26) u90 90),(R Z7634 u95 95),(R u1 Z396 1)⟩,⟨Z1212,(R Z5299 u114 114),Z1212,Z1212⟩,⟨(R u48 Z2259 48),Z6174,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3180 u64 64),Z7046,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4634,(R Z7788 u95 95),(R u78 Z628 78)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R Z5411 u26 26) u90 90),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6398 u64 64),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3430,Z7176,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7400,(R u65 Z32 65)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z5008 u15 15) u103 103),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1871,(R Z5693 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z6706 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4143,Z7501,(R Z249 u14 14)⟩,⟨Z1091,Z5164,Z1091,Z1091⟩,⟨(R u106 Z2166 106),Z5974,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2935 121),Z6934,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4408,(R Z7666 u64 64),(R u106 Z470 106)⟩,⟨(R u121 Z1280 121),(R (R Z5322 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z6258 u95 95),Z2336,Z2336⟩,⟨Z3245,Z7077,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z683 78),Z4704,Z7828,(R u78 Z683 78)⟩,⟨(R u96 Z1643 96),(R Z5456 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2635,Z6474,Z2635,Z2635⟩,⟨Z3505,Z7203,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,Z7423,(R u68 (R u65 Z115 65) 68)⟩,⟨Z961,(R (R Z5046 u15 15) u114 114),Z961,Z961⟩,⟨Z1949,(R Z5724 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2807 53),Z6753,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4196,(R (R Z7538 u64 64) u95 95),(R Z303 u15 15)⟩,⟨Z1127,(R (R (R Z5205 u26 26) u90 90) u124 124),Z1127,Z1127⟩,⟨(R u106 Z2187 106),Z6042,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2999,Z6978,Z2999,Z2999⟩⟩,⟨⟨Z541,Z4505,(R Z7703 u95 95),Z541⟩,⟨Z1387,(R (R (R Z5357 u26 26) u90 90) u114 114),Z1387,Z1387⟩,⟨(R u106 Z2391 106),Z6306,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3335,(R Z7109 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4921 u15 15) u26 26) u90 90),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1659,(R Z5506 u124 124),Z1659,Z1659⟩,⟨Z2670,(R Z6534 u95 95),Z2670,Z2670⟩,⟨Z3585,Z7243,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3914,Z7446,(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R (R Z5073 u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u40 Z1984 40),(R Z5752 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2857 u103 103),Z6826,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4291 u26 26) u90 90) u114 114),Z7586,(R u4 Z346 4)⟩,⟨Z1174,(R Z5247 u103 103),Z1174,Z1174⟩,⟨Z2222,Z6112,Z2222,Z2222⟩,⟨(R u121 Z3041 121),Z7019,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4546 u103 103),(R Z7747 u64 64),(R u68 Z577 68)⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R Z5388 u26 26) u90 90),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2440,Z6342,Z2440,Z2440⟩,⟨Z3384,(R Z7142 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R Z752 u95 95),(R (R (R (R Z4946 u15 15) u26 26) u90 90) u114 114),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R Z1761 u114 114),(R Z5556 u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2715 u114 114),(R Z6589 u95 95),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3639,(R Z7277 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7363 u95 95),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4977 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),Z5586,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6674,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4107 u15 15),Z7480,(R u1 Z192 1)⟩,⟨(R u117 Z1059 117),(R Z5127 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2102 57),(R Z5862 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),Z6898,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4354,Z7648,(R u65 Z418 65)⟩,⟨(R u96 Z1219 96),Z5305,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6196,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3205,(R Z7052 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z633 78),Z4642,(R (R Z7793 u64 64) u95 95),(R u78 Z633 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z5415 u26 26) u90 90) u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6414 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,Z7188,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,Z7407,(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R Z5021 u15 15),Z940,Z940⟩,⟨(R u117 Z1903 117),Z5698,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z6730 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4166 u114 114),Z7510,(R Z254 u14 14)⟩,⟨Z1105,Z5171,Z1105,Z1105⟩,⟨(R u106 Z2175 106),Z5990,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2939 121),Z6939,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4416,(R Z7681 u64 64),(R Z514 u15 15)⟩,⟨Z1346,(R (R Z5328 u26 26) u90 90),Z1346,Z1346⟩,⟨Z2346,Z6278,Z2346,Z2346⟩,⟨(R Z3261 u95 95),(R Z7081 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u78 Z687 78),Z4720,(R Z7832 u64 64),(R u78 Z687 78)⟩,⟨(R u96 Z1647 96),(R Z5462 u103 103),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2645,Z6487,Z2645,Z2645⟩,⟨Z3538,Z7220,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3875,Z7430,(R u4 Z143 4)⟩,⟨Z968,(R Z5050 u15 15),Z968,Z968⟩,⟨Z1969,(R (R Z5729 u103 103) u124 124),Z1969,Z1969⟩,⟨(R u53 Z2817 53),Z6776,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z321,Z4224,Z7562,Z321⟩,⟨Z1135,Z5213,Z1135,Z1135⟩,⟨Z2196,Z6054,Z2196,Z2196⟩,⟨(R u57 Z3003 57),(R Z6991 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z546,(R Z4520 u103 103),Z7724,Z546⟩,⟨Z1391,(R (R Z5361 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2401,(R Z6314 u95 95),Z2401,Z2401⟩,⟨Z3352,(R Z7117 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4926 u15 15) u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1689 65),Z5527,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,Z6554,Z2677,Z2677⟩,⟨Z3594,(R Z7247 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3959,Z7451,(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R (R Z5079 u26 26) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2003,Z5813,Z2003,Z2003⟩,⟨Z2890,Z6845,Z2890,Z2890⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R (R Z4297 u26 26) u90 90),(R Z7596 u64 64),(R u40 (R u4 Z353 4) 40)⟩,⟨(R Z1179 u95 95),(R Z5260 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2228,Z6130,Z2228,Z2228⟩,⟨(R Z3075 u64 64),(R Z7030 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4598 u114 114),Z7760,(R u68 Z587 68)⟩,⟨Z1469,(R (R Z5393 u26 26) u90 90),Z1469,Z1469⟩,⟨(R (R Z2449 u103 103) u112 112),Z6350,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3390,Z7148,Z3390,Z3390⟩⟩,⟨⟨(R Z756 u95 95),(R (R (R Z4950 u15 15) u26 26) u90 90),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1788,Z5561,Z1788,Z1788⟩,⟨(R u53 Z2721 53),(R (R Z6597 u64 64) u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,Z7288,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R (R Z7369 u64 64) u95 95),(R u65 Z24 65)⟩,⟨Z877,(R (R Z4996 u15 15) u114 114),Z877,Z877⟩,⟨(R u4 Z1838 4),(R Z5659 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z6686 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4116 u15 15),Z7484,(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R Z5135 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5868,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2927 57),Z6904,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R Z7653 u95 95),(R u65 Z428 65)⟩,⟨(R u96 Z1228 96),(R Z5311 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2304,Z6218,Z2304,Z2304⟩,⟨Z3209,Z7068,Z3209,Z3209⟩⟩,⟨⟨Z639,(R Z4678 u114 114),Z7801,Z639⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5423,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6434,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R Z7193 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,Z7412,(R u68 (R u65 Z63 65) 68)⟩,⟨Z945,(R (R Z5030 u15 15) u114 114),Z945,Z945⟩,⟨(R u117 Z1917 117),Z5704,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),Z6736,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z264,Z4175,Z7518,Z264⟩,⟨Z1115,(R (R Z5194 u26 26) u90 90),Z1115,Z1115⟩,⟨(R u106 Z2179 106),Z6010,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2943 121),(R Z6945 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4484,Z7685,(R Z519 u15 15)⟩,⟨Z1363,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1363,Z1363⟩,⟨(R u48 Z2351 48),(R Z6290 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u96 Z3299 96),Z7093,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z691 78),Z4732,(R Z7847 u64 64),(R u78 Z691 78)⟩,⟨(R u96 Z1651 96),Z5484,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2659,(R Z6498 u95 95),Z2659,Z2659⟩,⟨Z3546,(R Z7226 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,Z7434,(R u4 Z147 4)⟩,⟨(R u4 Z976 4),(R Z5056 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1973 u104 104),(R (R (R Z5740 u103 103) u114 114) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2821 53),Z6789,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u103 103),Z4252,(R Z7566 u64 64),(R Z332 u103 103)⟩,⟨Z1152,(R Z5219 u124 124),Z1152,Z1152⟩,⟨Z2212,Z6070,Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R Z7002 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4530 u103 103) u114 114),(R Z7729 u64 64),(R u4 Z555 4)⟩,⟨Z1403,(R (R (R (R Z5367 u26 26) u90 90) u103 103) u114 114),Z1403,Z1403⟩,⟨(R u48 Z2406 48),Z6322,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3359,(R Z7127 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z735,(R Z4935 u15 15),Z735,Z735⟩,⟨Z1706,(R (R Z5536 u103 103) u114 114),Z1706,Z1706⟩,⟨Z2681,Z6562,Z2681,Z2681⟩,⟨Z3606,(R Z7261 u95 95),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4060 u15 15) u26 26) u90 90),(R Z7456 u95 95),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5085 u26 26) u90 90) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5828,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2903,(R (R Z6855 u64 64) u95 95),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4302 u26 26) u90 90) u124 124),(R (R Z7604 u64 64) u95 95),(R u68 Z371 68)⟩,⟨Z1186,(R Z5266 u103 103),Z1186,Z1186⟩,⟨Z2236,Z6142,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7035 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z595,Z4608,Z7766,Z595⟩,⟨Z1490,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1490,Z1490⟩,⟨(R u48 Z2455 48),(R Z6366 u95 95),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3417,(R Z7157 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R Z4955 u15 15) u103 103),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1805,(R Z5572 u114 114),Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z6610,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3683,(R Z7292 u64 64),Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34667 ok34667)
