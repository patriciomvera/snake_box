import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s14510 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1153030366190682132) (lf 155659) (lf 155659)) (lf 12819243175) (lf 140752589619408) (lf 14362771542)) (node (node (lf 9887797105876965343236) (lf 140748226527264) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 139100905971885) (lf 1958119) (lf 9371927891819419615318)) (node (lf 3825475609) (lf 14027399365) (lf 3227913) (lf 1022425976996937748)) (node (lf 1351717) (lf 5973401623) (lf 3219847) (lf 17181728860))) (node (node (node (lf 1597603) (lf 7969714098252183502870) (lf 1597603) (lf 1597603)) (lf 11216124826914660876304) (lf 8781695141208057757862) (lf 1080983764853276726)) (node (node (lf 3288473613) (lf 1153040263674527792) (lf 3288473613) (lf 3288473613)) (lf 4228325425) (lf 141303419117745) (lf 16913219674)) (node (lf 12550627467) (lf 44535388872717) (lf 3326231) (lf 124804905271322)) (node (lf 88859811120682653817520134) (lf 123709622509769) (lf 1008908580172857402) (lf 5903633721598635327502))) (node (node (node (lf 1237127) (lf 7010483408616565243930) (lf 1237127) (lf 1237127)) (lf 846776247694688404) (lf 1630363545496010794) (lf 123157785346106)) (node (node (lf 1543675923) (lf 1153040265016705092) (lf 1543675923) (lf 1543675923)) (lf 125907840311491) (lf 17114783959) (lf 1022401787203895308)) (node (lf 103364831690892) (lf 1712209) (lf 3391803) (lf 1022424878693253158)) (node (lf 15637749927) (lf 6510321741) (lf 126459139121254) (lf 1153006176531857422))) (node (node (node (lf 1646745) (lf 1153022670414479392) (lf 1646745) (lf 1646745)) (lf 1414164371881812010) (lf 16175177933) (lf 1144031961552699470)) (node (lf 3691192343) (lf 1035945575395639430) (lf 9445881521099734106302) (lf 1022413881966198798)) (node (lf 516123) (lf 1080987069898653840) (lf 3342673) (lf 1022435875822960708)) (node (lf 1417261) (lf 1040463) (lf 123156845821996) (lf 7674701296663068655630)))) (node (node (node (node (lf 548899) (lf 1153049057888632852) (lf 548899) (lf 548899)) (lf 12819193999) (lf 1876195) (lf 1080987067951743072)) (node (node (lf 13758734477) (lf 140748629180454) (lf 13758734477) (lf 13758734477)) (lf 1564735) (lf 13577312605488510992464) (lf 15302574166)) (node (lf 12416393367) (lf 15638077641) (lf 3244301) (lf 1044959918052671508)) (node (lf 125905692565667) (lf 119311441649815) (lf 3408255) (lf 1153018271025725452))) (node (node (node (lf 303109) (lf 1153012774138593302) (lf 303109) (lf 303109)) (lf 1080961228892078224) (lf 13282160193960348811304) (lf 126459138850870)) (node (node (lf 5436219409) (lf 855785090444673080) (lf 5436219409) (lf 5436219409)) (lf 4094107681) (lf 9445818464107209818288) (lf 1135039062526001248)) (node (lf 10805797013) (lf 114912724082829) (lf 3260709) (lf 1022418281220735008)) (node (lf 1384489) (lf 123159866687640) (lf 131950455947342) (lf 7010438366023221690382))) (node (node (node (lf 335889) (lf 1153018271965249562) (lf 335889) (lf 335889)) (lf 34638307581975) (lf 1941675) (lf 16912957498)) (node (node (lf 10403094675) (lf 972891874896052304) (lf 10403094675) (lf 10403094675)) (lf 1026930679425286276) (lf 2056411) (lf 1022421578413490188)) (node (lf 4228128795) (lf 62128917192781) (lf 3522875) (lf 1022435874480783408)) (node (lf 12416589993) (lf 794711) (lf 138553901244518) (lf 7231844330904412749838))) (node (node (node (lf 1812045835) (lf 7674701306558673305632) (lf 1812045835) (lf 1812045835)) (lf 9224227824150620029098) (lf 15906676909) (lf 138553095569486)) (node (lf 83573018345606) (lf 5973286983) (lf 141304359002353) (lf 1022431474152505358)) (node (lf 516111) (lf 14430134467) (lf 3318163) (lf 1022431477910601798)) (node (lf 33538124849165) (lf 6510321697) (lf 963872586918969402) (lf 1153035863346249742)))) (node (node (node (node (lf 1204359) (lf 7969687076654419230742) (lf 1204359) (lf 1204359)) (lf 1071953479747289230) (lf 128108474179749) (lf 17047126142)) (node (node (lf 9961593089371192508422) (lf 1153024870511509552) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 516151) (lf 13577312604388730732592) (lf 1026943874973302874)) (node (lf 14563877013) (lf 13758980291) (lf 3162383) (lf 1022435872735952918)) (node (lf 8412490009117514285188) (lf 972895731106496662) (lf 98967590314028) (lf 1153035863212032012))) (node (node (node (lf 1351813) (lf 7674701301061115166742) (lf 1351813) (lf 1351813)) (lf 12550824099) (lf 1080992019110461640) (lf 1144046255204073526)) (node (node (lf 14026940559) (lf 1153049060304551992) (lf 14026940559) (lf 14026940559)) (lf 1441185969645944864) (lf 2023635) (lf 2064612)) (node (lf 12684845205) (lf 936861435992506508) (lf 3309863) (lf 1022425977802244128)) (node (lf 7046766631) (lf 6241869851) (lf 1035945571099918422) (lf 675618015605342222))) (node (node (node (lf 1253511) (lf 1153049058291286042) (lf 1253511) (lf 1253511)) (lf 101716906541208) (lf 1859787) (lf 119860458373196)) (node (node (lf 14161240211) (lf 140753058463836) (lf 14161240211) (lf 14161240211)) (lf 56630151012419) (lf 1153060609606910140) (lf 1022435872064864268)) (node (lf 270359) (lf 132505178579145) (lf 3162439) (lf 124806918537272)) (node (lf 1417387) (lf 8523571287) (lf 139654889267326) (lf 8560009904213916385294))) (node (node (node (lf 10403029131) (lf 1153025968949411872) (lf 10403029131) (lf 10403029131)) (lf 9224227823600260169882) (lf 7584211047) (lf 1144037459110920270)) (node (lf 1253401) (lf 7047028805) (lf 141304291885296) (lf 140752723230734)) (node (lf 794657) (lf 6241853509) (lf 3285391) (lf 1022435876628267088)) (node (lf 97318390243469) (lf 53332555800657) (lf 1080976072835465292) (lf 5682272796012252938260)))) (node (node (node (node (lf 1335435) (lf 6789122477532624715798) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 57731273252903) (lf 131948912164918)) (node (node (lf 2214731791) (lf 1153029268558086192) (lf 2214731791) (lf 2214731791)) (lf 17114325179) (lf 132507057660081) (lf 15302606938)) (node (lf 1269787) (lf 14698504331) (lf 3277077) (lf 1022424877887946778)) (node (lf 56628540153895) (lf 1108003719927611542) (lf 126455917895782) (lf 5682263785514463297550))) (node (node (node (lf 188423) (lf 1153035863883120662) (lf 188423) (lf 188423)) (lf 101716973625493) (lf 1080992019110232232) (lf 12482887738)) (node (node (lf 11879587985) (lf 972881979291402302) (lf 11879587985) (lf 11879587985)) (lf 13624729795) (lf 1859763) (lf 139654083887216)) (node (lf 12684894349) (lf 1062963875027648652) (lf 3309873) (lf 1044959918857977888)) (node (lf 7046897705) (lf 137453651968154) (lf 14630838362) (lf 7010456380421731205134))) (node (node (node (lf 1253521) (lf 792721501521838112) (lf 1253521) (lf 1253521)) (lf 12416516248) (lf 7584194637) (lf 15302492236)) (node (lf 12147925139) (lf 963880284776317062) (lf 2089087) (lf 1022399588314824718)) (node (lf 1812127759) (lf 132506252353681) (lf 3342663) (lf 1022424880303865918)) (node (lf 1400995) (lf 1040475) (lf 12081004588) (lf 1153012773601722382))) (node (node (node (lf 11476885643) (lf 936836689597956128) (lf 11476885643) (lf 11476885643)) (lf 12685107381) (lf 16175194343) (lf 16107044942)) (node (lf 5972893719) (lf 13490512069) (lf 3162371) (lf 1022405086275698708)) (node (lf 2617548835) (lf 6241689621) (lf 3482023) (lf 124809066020952)) (node (lf 8707655931444491223180) (lf 141302345441489) (lf 1474638) (lf 5903651739295679725588))))) (node (node (node (node (node (lf 286731) (lf 1153035863748902932) (lf 286731) (lf 286731)) (lf 11879637135) (lf 123709555343520) (lf 138552827871318)) (node (node (lf 9887797121270128132100) (lf 1153049058693939232) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 16980091061) (lf 2089199) (lf 123159664394326)) (node (lf 5973155865) (lf 14564270277) (lf 3260681) (lf 1022431474555158548)) (node (lf 10773096719422698307588) (lf 48934106488855) (lf 3416479) (lf 1152999579327774732))) (node (node (node (lf 7158066364012550996100) (lf 720658409925640214) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879686313) (lf 9076870067985174806694) (lf 138553095569462)) (node (node (lf 5435957261) (lf 140749300269104) (lf 5435957261) (lf 5435957261)) (lf 4228325409) (lf 9445818464107210014928) (lf 1144052858447970394)) (node (lf 14698111115) (lf 51132727140365) (lf 3178789) (lf 1022407286104293408)) (node (lf 11342766243) (lf 123709622509721) (lf 138550948454458) (lf 6493929531958414721038))) (node (node (node (lf 1368199) (lf 7231844337501482516506) (lf 1368199) (lf 1368199)) (lf 846777897163456660) (lf 1958125) (lf 1135030263882711098)) (node (node (lf 1812111379) (lf 140750642446404) (lf 1812111379) (lf 1812111379)) (lf 125907840344261) (lf 16577781975) (lf 1022405085738827788)) (node (lf 103364831641740) (lf 53331750412365) (lf 3440955) (lf 1022435873809694758)) (node (lf 11879653541) (lf 6510305359) (lf 1867909) (lf 6493974567954688507918))) (node (node (node (lf 1646761) (lf 7969840204539308245024) (lf 1646761) (lf 1646761)) (lf 11584834534455803985946) (lf 16175177901) (lf 1008926169741606990)) (node (lf 3691175955) (lf 1646665) (lf 1153061709118619838) (lf 1022421578547707918)) (node (lf 4228046863) (lf 1080987069898621072) (lf 3277145) (lf 124807723843652)) (node (lf 33538393350181) (lf 1843297) (lf 1135030262943186988) (lf 1153025967741452302)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5903651740395191353366) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040583311) (lf 1892579) (lf 15033860192)) (node (node (lf 7527046280383705464964) (lf 7674674293757002055728) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4228341815) (lf 13577312605488510992432) (lf 131955757547606)) (node (lf 14563877015) (lf 15638143177) (lf 3260685) (lf 1022405086409916438)) (node (lf 125906229436579) (lf 118211661586583) (lf 3473791) (lf 7231952416195958210572))) (node (node (node (lf 565253) (lf 6936768487716607623190) (lf 565253) (lf 565253)) (lf 12550840499) (lf 132506789404901) (lf 1867830)) (node (node (lf 9731956877) (lf 1153025970560024632) (lf 9731956877) (lf 9731956877)) (lf 4094042145) (lf 9445818464106941382832) (lf 16913268832)) (node (lf 10805797005) (lf 114912724033677) (lf 3309861) (lf 1022420480244023328)) (node (lf 2751782949) (lf 119311374549144) (lf 1105998) (lf 7231799294908138962958))) (node (node (node (lf 598033) (lf 1153025968546758682) (lf 598033) (lf 598033)) (lf 1396149973036613654) (lf 1958115) (lf 138552155947084)) (node (node (lf 10403111059) (lf 1153040265822011472) (lf 10403111059) (lf 10403111059)) (lf 1026932878448541828) (lf 2056379) (lf 1022424876948422668)) (node (lf 270363) (lf 101553310987325458780586000) (lf 3350935) (lf 124806381666352)) (node (lf 15637815465) (lf 8523620431) (lf 2064517) (lf 7674566188674247294990))) (node (node (node (lf 5033271307) (lf 7969849211738563002400) (lf 5033271307) (lf 5033271307)) (lf 9224227824150620029082) (lf 16980484301) (lf 1144034160575987790)) (node (lf 963853893275631750) (lf 7047028807) (lf 141304359002337) (lf 1022435872199081998)) (node (lf 1318945) (lf 14430134419) (lf 3260777) (lf 1022435875957178438)) (node (lf 90673421238059478307651620) (lf 6510288977) (lf 138550948823098) (lf 1153040261392826382)))) (node (node (node (node (lf 1335431) (lf 693636812161368086) (lf 1335431) (lf 1335431)) (lf 1071961176731369614) (lf 1062977070778040516) (lf 12482723894)) (node (node (lf 79174434898054) (lf 7674701315354766327856) (lf 79174434898054) (lf 79174434898054)) (lf 8523341879) (lf 141303419363537) (lf 123159932829786)) (node (lf 12416458905) (lf 14698520779) (lf 3211535) (lf 124804636835862)) (node (lf 8412526037914533249156) (lf 1108004270019068054) (lf 98967590330412) (lf 1153040261258608652))) (node (node (node (lf 1613957) (lf 1153025968278323222) (lf 1613957) (lf 1613957)) (lf 12550824083) (lf 1080992019110461608) (lf 2064438)) (node (node (lf 10805715085) (lf 1153025970828460092) (lf 10805715085) (lf 10805715085)) (lf 4765294659) (lf 2023603) (lf 17047519358)) (node (lf 12684845197) (lf 8707800064226900869260) (lf 3375405) (lf 1022431475360464928)) (node (lf 3825541157) (lf 1558296054712582170) (lf 14362402902) (lf 8559964868217642598414))) (node (node (node (lf 1384583) (lf 1153012774809681952) (lf 1384583) (lf 1384583)) (lf 12416614568) (lf 1859755) (lf 1135026966555738188)) (node (lf 7748434236364146507923) (lf 98530627489893313900199942) (lf 140754468946108) (lf 124803965747212)) (node (lf 4228128783) (lf 132506252353741) (lf 3211591) (lf 1022424880169648188)) (node (lf 11611234467) (lf 745559) (lf 918833291573428268) (lf 1153009475066789902))) (node (node (node (lf 13624254603) (lf 1153029267484344352) (lf 13624254603) (lf 13624254603)) (lf 1548349) (lf 8523751535) (lf 131956697071694)) (node (lf 1677910037) (lf 5973352521) (lf 141304291885280) (lf 140754333843470)) (node (lf 15100813465) (lf 6241853461) (lf 3375473) (lf 124808529150032)) (node (lf 103915728511117) (lf 53332555800609) (lf 117659824472142) (lf 5903633724897170210836)))) (node (node (node (node (lf 1597579) (lf 7010483406417541988374) (lf 1597579) (lf 1597579)) (lf 7583703085) (lf 135805189808295) (lf 1080981565829988406)) (node (node (lf 3288473615) (lf 1153030368069730352) (lf 3288473615) (lf 3288473615)) (lf 17047216314) (lf 141303419314385) (lf 138553767706714)) (node (lf 6107389979) (lf 1679437) (lf 3326229) (lf 1022425977399590938)) (node (lf 56628540137507) (lf 1777753) (lf 16912908423) (lf 5903624714399380570126))) (node (node (node (lf 319495) (lf 1153040261929697302) (lf 319495) (lf 319495)) (lf 846777897163571364) (lf 1080992018976014504) (lf 117660227125306)) (node (node (lf 14027071633) (lf 1153040264614051902) (lf 14027071633) (lf 14027071633)) (lf 14161600707) (lf 1728691) (lf 17047715966)) (node (lf 12684796045) (lf 5436465223) (lf 3424567) (lf 140752723378208)) (node (lf 11342766245) (lf 1126020317460381850) (lf 138553095569415) (lf 7231817309306648477710))) (node (node (node (lf 1384593) (lf 1153018272367902752) (lf 1384593) (lf 1384593)) (lf 101716906541208) (lf 7584194605) (lf 16913104972)) (node (lf 12147957909) (lf 1035937878814244998) (lf 210015244632126) (lf 1022401787338113038)) (node (lf 4228079639) (lf 1080987069898653896) (lf 3178833) (lf 1022431477373730878)) (node (lf 1532075) (lf 8523538511) (lf 138550546104364) (lf 1153018271159943182))) (node (node (node (lf 13624369291) (lf 1153035864554209312) (lf 13624369291) (lf 13624369291)) (lf 12685107373) (lf 17114734831) (lf 2064462)) (node (lf 2214797333) (lf 14027399367) (lf 3514795) (lf 1022408384810631188)) (node (lf 11208532131) (lf 761877) (lf 3252619) (lf 1044959922616074328)) (node (lf 8707709976289488486540) (lf 123709622460577) (lf 16912908366) (lf 1153012774004375572))))) (node (node (node (node (node (lf 548875) (lf 1153040261795479572) (lf 548875) (lf 548875)) (lf 12819243151) (lf 140752589619360) (lf 14631207002)) (node (node (lf 9887797121270329483268) (lf 140748494962724) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16980091053) (lf 1974385) (lf 9371954913417183887446)) (node (lf 10268893333) (lf 15638012101) (lf 3293449) (lf 1022435872601735188)) (node (lf 1315073083908046852) (lf 5839052823) (lf 3359103) (lf 1153002877862707212))) (node (node (node (lf 106501) (lf 8560009908611962896406) (lf 106501) (lf 106501)) (lf 16174686381) (lf 1908841) (lf 1080987063388209206)) (node (node (lf 3288604689) (lf 1153024871048380472) (lf 3288604689) (lf 3288604689)) (lf 4228259873) (lf 9445818464107210014896) (lf 1135033564967780448)) (node (lf 14698373275) (lf 51132458639373) (lf 3195173) (lf 1022408385615937568)) (node (lf 15503515811) (lf 123159866687688) (lf 13690830855) (lf 6789077437138304417806))) (node (node (node (lf 1630343) (lf 720660608948895770) (lf 1630343) (lf 1630343)) (lf 34638441930791) (lf 1941731) (lf 138553767444538)) (node (node (lf 1812127763) (lf 1153049061109858372) (lf 1812127763) (lf 1812127763)) (lf 918844288368394372) (lf 2072827) (lf 1022408384273760268)) (node (lf 2214813719) (lf 62127843434573) (lf 3473723) (lf 124805710577702)) (node (lf 12416524453) (lf 794715) (lf 16913301639) (lf 6789122473134578204686))) (node (node (node (lf 7379454317793767374980) (lf 846764697050382368) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1414164371814563866) (lf 16980484325) (lf 125358956036174)) (node (lf 5838921751) (lf 4899528773) (lf 1153061709118554302) (lf 1022424877082640398)) (node (lf 188431) (lf 8855446076609772716176) (lf 3342681) (lf 1044959921273897028)) (node (lf 26941055082509) (lf 6510321753) (lf 15302230060) (lf 1153029266276384782)))) (node (node (node (node (lf 1138821) (lf 7010456384819777716246) (lf 1138821) (lf 1138821)) (lf 855780697633505422) (lf 1859779) (lf 126459139489894)) (node (node (lf 5301739535) (lf 828759094633889840) (lf 5301739535) (lf 5301739535)) (lf 516155) (lf 13577312605488510795824) (lf 16913186902)) (node (lf 10805780629) (lf 1663051) (lf 3293453) (lf 1022424877619511318)) (node (lf 125906229502117) (lf 135804116066455) (lf 3539327) (lf 7231979437793722482700))) (node (node (node (lf 1155205) (lf 792716003963699222) (lf 1155205) (lf 1155205)) (lf 12148170915) (lf 132506789388489) (lf 138553900974134)) (node (node (lf 10805715087) (lf 1153040264211398712) (lf 10805715087) (lf 10805715087)) (lf 3825606689) (lf 9445818463007429755056) (lf 139653010145376)) (node (lf 12684894363) (lf 130306155323533) (lf 3162407) (lf 1022421579755667488)) (node (lf 3288670247) (lf 1008925627905540248) (lf 16912539726) (lf 7674521152677973508110))) (node (node (node (lf 79791760605869320014184452) (lf 1153035864151556122) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1515577) (lf 1958091) (lf 8486466156383682871372)) (node (node (lf 12013723795) (lf 140751447752784) (lf 12013723795) (lf 12013723795)) (lf 1026932878649892996) (lf 141304224653501) (lf 1022425976460066828)) (node (lf 2214780943) (lf 101553901350691461164236816) (lf 3375425) (lf 1022424879901212728)) (node (lf 15637881001) (lf 794703) (lf 2064519) (lf 7969714093854136991758))) (node (node (node (lf 1812062219) (lf 855771896305139744) (lf 1812062219) (lf 1812062219)) (lf 9224227824150619963546) (lf 16980484269) (lf 15033172046)) (node (lf 117657945956486) (lf 5436416069) (lf 141304358904033) (lf 124804099964942)) (node (lf 270361) (lf 14698569923) (lf 3457387) (lf 124807858061382)) (node (lf 90673421238059478307651596) (lf 6510288929) (lf 112162266267724) (lf 140747018567694)))) (node (node (node (node (lf 1597575) (lf 1153006177068728342) (lf 1597575) (lf 1597575)) (lf 1071961176731336846) (lf 1062977070778040484) (lf 1144016568389681206)) (node (node (lf 1187857) (lf 855780692398161968) (lf 1187857) (lf 1187857)) (lf 1040447) (lf 132507191877809) (lf 1135030266030194778)) (node (lf 14563942553) (lf 13758980235) (lf 3178773) (lf 1022405086678351898)) (node (lf 8412526040113556504708) (lf 9076770979996205891734) (lf 94567060324396) (lf 140746884349964))) (node (node (node (lf 1105927) (lf 1153029266813255702) (lf 1105927) (lf 1105927)) (lf 101716973740197) (lf 8855486620552901755048) (lf 112162668904506)) (node (node (lf 11879456909) (lf 972880879779774524) (lf 11879456909) (lf 11879456909)) (lf 13356277955) (lf 2056419) (lf 16913317990)) (node (lf 10805747853) (lf 1062963875027697804) (lf 3457325) (lf 1022435873407041568)) (node (lf 7046766629) (lf 137453652033738) (lf 138552827502678) (lf 1153003977508569102))) (node (node (node (lf 1646727) (lf 7674638256163890004000) (lf 1646727) (lf 1646727)) (lf 12416614552) (lf 1663147) (lf 123158993305676)) (node (lf 1220629) (lf 98531217821732469624815622) (lf 1153060609606910140) (lf 1044959917515800588)) (node (lf 270351) (lf 123709085556881) (lf 3227975) (lf 1022431477239513148)) (node (lf 12550774955) (lf 8523571279) (lf 98967589863468) (lf 1153011674090078222))) (node (node (node (lf 10403045515) (lf 1153030366995988512) (lf 10403045515) (lf 10403045515)) (lf 4094124077) (lf 7584211023) (lf 1867854)) (node (lf 2214797335) (lf 7047094345) (lf 141304291786976) (lf 1022399588717477908)) (node (lf 15100813457) (lf 5973254165) (lf 3408241) (lf 1044959922079203408)) (node (lf 103915460010125) (lf 53332555735073) (lf 123157382692942) (lf 6493929535256949604372)))) (node (node (node (node (lf 1335443) (lf 7231844335302459260950) (lf 1335443) (lf 1335443)) (lf 7583703081) (lf 9076870068535266394310) (lf 14362001462)) (node (node (lf 5435957263) (lf 1153035865627951152) (lf 5435957263) (lf 5435957263)) (lf 4228358193) (lf 141303419314353) (lf 1135033564565127258)) (node (lf 12550627475) (lf 44535388921869) (lf 3162391) (lf 1022431474957811738)) (node (lf 10846928731713944436742) (lf 6510288983) (lf 16912539702) (lf 1153002877996924942))) (node (node (node (lf 581639) (lf 140747555438614) (lf 581639) (lf 581639)) (lf 846777897163571348) (lf 909421) (lf 119859250413626)) (node (node (lf 14027202705) (lf 1153049060707205182) (lf 14027202705) (lf 14027202705)) (lf 14161633475) (lf 1126035161941164210) (lf 1022395190134030348)) (node (lf 87971266199692) (lf 5436465167) (lf 3178809) (lf 1022424878559035428)) (node (lf 11879653543) (lf 6510321755) (lf 1144037459715145824) (lf 7969687072256372719630))) (node (node (node (lf 1646737) (lf 7674674284960909033504) (lf 1646737) (lf 1646737)) (lf 1531963) (lf 16175177957) (lf 1008923970718318670)) (node (lf 810731505810817156) (lf 8486466154191170060422) (lf 141304358953151) (lf 1022405085873045518)) (node (lf 221207) (lf 1008921229187940496) (lf 3211601) (lf 1022425980218163268)) (node (lf 12550758563) (lf 712783) (lf 11543363628) (lf 1153022669206519822))) (node (node (node (lf 1155085) (lf 972865486616985632) (lf 1155085) (lf 1155085)) (lf 16980091067) (lf 1974511) (lf 139654889193550)) (node (lf 3825410069) (lf 14564270279) (lf 3178761) (lf 1022420479438716948)) (node (lf 11476967587) (lf 1761367) (lf 3449251) (lf 140752723837016)) (node (lf 8707709974640019669132) (lf 141302345441441) (lf 139650057355342) (lf 1153018271562596372))))) (node (node (node (node (node (lf 286739) (lf 140747421220884) (lf 286739) (lf 286739)) (lf 16040583345) (lf 140752589553824) (lf 138553096306778)) (node (node (lf 13758472331) (lf 1153040263003439142) (lf 13758472331) (lf 13758472331)) (lf 1135011022429913260) (lf 62129454063665) (lf 1035953272982913110)) (node (lf 10805780631) (lf 14564335817) (lf 3195149) (lf 124804502618132)) (node (lf 99517413499043) (lf 119311441748119) (lf 3383707) (lf 7231844329804901122060))) (node (node (node (lf 172037) (lf 1153009475603660822) (lf 172037) (lf 172037)) (lf 132503030833297) (lf 62129454243913) (lf 138553498271798)) (node (node (lf 5436088337) (lf 7674701319752812838968) (lf 5436088337) (lf 5436088337)) (lf 4094107697) (lf 8892402629997261095088) (lf 131956428636256)) (node (lf 981886983751221386) (lf 114912724082885) (lf 3227941) (lf 1022413883174158368)) (node (lf 1035920284480454790) (lf 1008925627905540248) (lf 117656804573262) (lf 6936651389728249266190))) (node (node (node (lf 204817) (lf 1153009475872096282) (lf 204817) (lf 204817)) (lf 31339772698647) (lf 1941707) (lf 131953878499386)) (node (node (lf 10134659219) (lf 1153035867104346182) (lf 10134659219) (lf 10134659219)) (lf 8412634141899923931268) (lf 2089211) (lf 1022413881831981068)) (node (lf 2214813711) (lf 62128917192783) (lf 3506491) (lf 1022424879364341808)) (node (lf 15637749925) (lf 6510272591) (lf 15436144742) (lf 7010483402019495477262))) (node (node (node (lf 1006739467) (lf 1153024869437767712) (lf 1006739467) (lf 1006739467)) (lf 105016045559963) (lf 15906676941) (lf 14630469710)) (node (lf 84023517546404981246148614) (lf 5436416071) (lf 1148555360443678910) (lf 1022425976594284558)) (node (lf 516119) (lf 14698602707) (lf 3490139) (lf 140752723673156)) (node (lf 33538393350157) (lf 6510321745) (lf 16912842796) (lf 1153030365788028942)))) (node (node (node (node (lf 1138823) (lf 7231817313704694988822) (lf 1138823) (lf 1138823)) (lf 1071961176731369638) (lf 1859747) (lf 2064564)) (node (node (lf 5301723147) (lf 1153022671488221232) (lf 5301723147) (lf 5301723147)) (lf 8523341883) (lf 13577312605488242360368) (lf 1144052858179534934)) (node (lf 12416393365) (lf 6107537483) (lf 3326221) (lf 1022425977131155478)) (node (lf 6641602578041397330052) (lf 1108004270019068102) (lf 16912539653) (lf 1153029266142167052))) (node (node (node (lf 1220741) (lf 1153018271696814102) (lf 1220741) (lf 1220741)) (lf 12148170899) (lf 132506789388457) (lf 138554572144694)) (node (node (lf 11879456911) (lf 140749837140024) (lf 11879456911) (lf 11879456911)) (lf 1441185969646010416) (lf 2023651) (lf 15436906598)) (node (lf 10403094669) (lf 1062963875027697860) (lf 3211559) (lf 1022424878290599968)) (node (lf 3825541159) (lf 123159866572952) (lf 139647037456462) (lf 7969669057857863204878))) (node (node (node (lf 1187975) (lf 140747823874074) (lf 1187975) (lf 1187975)) (lf 1405154423445192728) (lf 1958059) (lf 117661435084876)) (node (node (lf 14161207443) (lf 140751984623704) (lf 14161207443) (lf 14161207443)) (lf 56630151028807) (lf 140754468946156) (lf 1022431474018287628)) (node (lf 4228128791) (lf 123709085556937) (lf 3547567) (lf 1022435875017654328)) (node (lf 3959791659) (lf 1040481) (lf 17046757502) (lf 720654011879129102))) (node (node (node (lf 9597722763) (lf 8560145022098342395936) (lf 9597722763) (lf 9597722763)) (lf 9224218816401005428890) (lf 15906480301) (lf 138553498271822)) (node (lf 117657878806662) (lf 5973286981) (lf 141304224686305) (lf 1044959917650018318)) (node (lf 270353) (lf 14698569875) (lf 3539307) (lf 1044959921408114758)) (node (lf 103915728511141) (lf 6510223393) (lf 1008918478797406284) (lf 1153049057485979662)))) (node (node (node (node (lf 1204363) (lf 6493974572352735019030) (lf 1204363) (lf 1204363)) (lf 1071961176328683662) (lf 1062975421309026468) (lf 13690830902)) (node (node (lf 1140973581) (lf 1153025970023153712) (lf 1140973581) (lf 1140973581)) (lf 69823216705591) (lf 141303419347153) (lf 9371954915616207143002)) (node (lf 14564139161) (lf 14698504387) (lf 3195157) (lf 1022413882771505178)) (node (lf 1368103) (lf 1108004270018969750) (lf 138550008930348) (lf 5534689832924518449166))) (node (node (node (lf 122887) (lf 1153030366324899862) (lf 122887) (lf 122887)) (lf 103916265447573) (lf 1049465172316979368) (lf 1135019268766269498)) (node (node (lf 14026940557) (lf 1153035866567475262) (lf 14026940557) (lf 14026940557)) (lf 13624713411) (lf 1859795) (lf 16913399920)) (node (lf 12684894357) (lf 1062962225558880396) (lf 3211569) (lf 124805307924512)) (node (lf 3825606697) (lf 137453652033690) (lf 1144031962157006934) (lf 5903651735997144842254))) (node (node (node (lf 1253509) (lf 7969786161343779700768) (lf 1253509) (lf 1253509)) (lf 101716906541208) (lf 9224444023323630321834) (lf 1135030265090670668)) (node (lf 1243006692703223812) (lf 127008023044291) (lf 139105000063164) (lf 1022398488803180558)) (node (lf 516129) (lf 132506252353737) (lf 3293511) (lf 124807186972732)) (node (lf 11611234443) (lf 745551) (lf 981883686356729900) (lf 7305658328797149446158))) (node (node (node (lf 13624270987) (lf 7969930276531855818784) (lf 13624270987) (lf 13624270987)) (lf 103916399665325) (lf 8523735143) (lf 16913301582)) (node (lf 3825410071) (lf 7047159881) (lf 141304157569248) (lf 1022401787740766228)) (node (lf 123156108083344) (lf 761925) (lf 3457393) (lf 140752723771472)) (node (lf 8707709976289488486564) (lf 53332287299617) (lf 131953475846222) (lf 1153003977911222292)))) (node (node (node (node (lf 1597587) (lf 7674566193072293806102) (lf 1597587) (lf 1597587)) (lf 7583703057) (lf 9076870068535266394278) (lf 138552827101238)) (node (node (lf 2214731789) (lf 972874282710007856) (lf 2214731789) (lf 2214731789)) (lf 4228358177) (lf 132506789224625) (lf 131956025983066)) (node (lf 14698111123) (lf 51132727140421) (lf 3211543) (lf 1022435873004388378)) (node (lf 10847144904496058220550) (lf 12691792317210438467608) (lf 102263641718842) (lf 5682272792713718054926))) (node (node (node (lf 1171591) (lf 1153049058022850582) (lf 1171591) (lf 1171591)) (lf 828761849185206420) (lf 892971) (lf 1135026965347778618)) (node (node (lf 1204243) (lf 1153035866970128452) (lf 1204243) (lf 1204243)) (lf 1613893) (lf 17114783975) (lf 1022399588180606988)) (node (lf 103364831690900) (lf 5302181903) (lf 3359035) (lf 124805576359972)) (node (lf 12416524455) (lf 6241869901) (lf 126459139104870) (lf 693632414114856974))) (node (node (node (lf 1384601) (lf 828750298540867616) (lf 1384601) (lf 1384601)) (lf 34638710399003) (lf 16980517101) (lf 14362001486)) (node (lf 1237015) (lf 1035945575462789254) (lf 1153061709118619886) (lf 1022408384407977998)) (node (lf 221199) (lf 1080978823225868432) (lf 3244369) (lf 1022431477776384068)) (node (lf 12550758539) (lf 1040471) (lf 1135026964408254508) (lf 1153024868229808142))) (node (node (node (lf 9887652990688889487364) (lf 1153040262600785952) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12685058221) (lf 17114718439) (lf 119861129461846)) (node (lf 5972893717) (lf 15638012103) (lf 3211529) (lf 1022424877485293588)) (node (lf 8338730055520019054755) (lf 5973401671) (lf 3187075) (lf 127558583386204)) (node (lf 12819243179) (lf 141302345375905) (lf 1080981570393604182) (lf 1153029266679037972))))))
set_option maxRecDepth 524288 in
private def p14510 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2424c1c06f0156024a2c2c54d09b7161426d45658aca162c26d49818386064a4bfc23d048225f60e281908bd702e446d45db8bd609d42ed497b80de022a4bcc367072525de08782408ef71dac3a184190ef525d60848258830705e40c1497383e206424b8c10701d925be06b85170a3d25b606580ea84e3076c138496b83a207ea2b3c4830acd25a60c6824092cf09e4115894a8bef09e446945f18be20d0c2fb426b84f209aa4b2c40b098612f24b1c06f0045258608280e892bf063420a495d8986107a135c22b04d5256e031805f075d18be0cb824a8c43042c0764619884a10522bdc57b0c5e1884275861892b304541d7805d02ed255e089825892ab08ac11e49538982139a4a0c27b1281254608380e883bf04940ef494f862618924a6c46d050a135a131c275039e098a4a5c1db04dd25260ea88d2928f061c0fb491d86260ed2318c4bf08fe137a312c46f01120cd2310c91d0c490b0e23382c30825186e23284128af715ec30cc61b0c6115ee2bd88ef089a18641eb857f0c41251608480e89287073421a494183aa09ba49fc04d0a5a0672109c213042a07640d3493d83b609a249dc0e70a3a13f249cc075015d24de03a8092926b120c477492d8906139248fc465099d24761e68618923711ac26748fd889a137a46ec7d3029e1ed246ac1cb0869186e1f086188b03032c074457f86ce0ed22bdc61b07ba1862005c00b09f915e6012892c84af071412b4577839223722b8c4cb11a9099614b82648adf07242c0456d821209422b5c46f11f90e5e0ec839681af009c06b4185805206120c1c0290305020e012808280ff009403f4081804a0202042c0250109039e01c80e6812300dc048419f8076067a0d0c03b0341067601d819c85ab00f416a42d3807a0b4a294c5710a51142e2b8850a8ad315c42b545558af615522b2c5790ad915862bc85768a97152c2b245598a96158229cc54b0ab114c62b485388a5b15a4298452b8ad214aa005c57f001514162bf852c888315bc220404d8a0a013227fc4ff009913f627e804c8573011415c48fb808223ea057c03f015d09562658254921f131c48748f5898e2472479c483123d23be263891a91db00bc47a44d5808a23ca1d4c0410751131626284d491d3132447748d3899623b2452c1bb11d1069e02181a685bb011416e42e1808a0b8216dc04505b50b6602282d885bf011416f44e3898e138a272c4c709c9137e26384de89cf131c2734191806206421dcc4c907710ede26483b684e3132c13843b589920ed21ddc4c90775134e26284d282ff103c0bf44238816108a075c04101d503be02080ee81db01040764093807e024a045c02d0115037601780dc81d30104074441588121052210c40b0841107e205841e883b102c20e418f8062063a0c9c031032506560188194858f00cc16342c580660b12165c03305950b2601982c8859b00cc1664269899609a2135c4cb04d509be265826e882f102420b44d7898a135a268c4c509a1133e26284ce80ef00fc03b44f98992234a1b5c17110b5002e27c800a85770b7420682bb09790da61b4836b0045219e43388a5055a224209fc143027e01c40454077816201da15cc2b905b501de03b8092926700fc0218210926301141c848438f9220740ac8842908b211441181590f9d14d62bc85348517073c13a828a925b013449880848a7f14fc2a645018af61404026492b809a24ac0c1451d8afe14722c0c1131259145e2c085169263141c27f457d8afa0ef41df86568afb1a541e0865286b30d64032453b8afa14ea288c57f0a21141e2c08506925f0454496c0b900c924ae29284fe8a4f15ec293492189920ee41db844d124124a605d817700c20d8a12ac27b04a9249e119823105791386263848309c1249605c81768a9f02f403245498a9e1522491c29704c1248625884e685170a2c13048d388a212dc1dd424b81ca092a057c0af0125077e26581df04de235411882330629140e281804c83bf132c22a81dd03be234a48fc4cb053213922b6c56d0881247623d84de9237130426f4919868a123248bc1db08ad245626581db0532120c13484b309cd244e0ed827b122311bc04481fa921f11ec27243a9819603ba1d2c3a500c20ea2486c60107ba17e22b3c4cb0532139a1cbc1a3042d0e461cb84b1072111de23b84da89c30a6427044fb89f6159a18ac319062e008a15ec3150622008a068c07b057a0344011490b8436122a484c40d081e008a26ac46b09a9241e23984da920b086c246490383b6084a480c40908d2239247fc3d70bf123f604481fc91f7042c07448f98c2223de1f085f891eb031c06e45038ae2140a479c2b505b523c601881bb02f6064a477c367076d23b6115826891d70bec1af48e982f60642473c8e508ae132409348e58996075422b48e389060a6a470c04505fe0192441c883090e21ea46fc129025a090246ec49d04b2018421c45258b02149246cc1bb11b1236e089817691b3010c0bd81a68b13013416984fd0aa315fc2a8434f869e01922c3c30900c9160e02c83a68a7f161c29f426584ca0d862c184da86b70d6c02e83608827102420945838b1215062c1854084db0c1421c425583aa09b2129c25500be094a46bc11b04c516162c3858491ab0eec25d826e91a70eec1b6836f004510ce02c805f045110c621880630865) (q (ReplayFast.packedGroup 6 0x17de05a808a882b17dc20a47c98f92059440e47cd904205943e647a785561e9a3e7c0cb12891f163e7816510451e9e0a881550f4d1e963d2881902ca1f123d2c15102aa1e923f9c08902851e6e3f981650f3509de13b89488bef0a640ed85f7123313ac30747a388ea2462359c1550f4509c614c827084b3072412c44158d6610544fd84f0856f0adc16249078222037216bc04505ae008a25dc0630755105613e84f0841f083c0578216862b010c4eb41ed88b607b2002c323000909b620a826d082d0a4e149890683a7074c4a3422f897608bc18a83ba931728540e9822d030e05fc10081a3131625dc5074a15862e0e341db83b906de0db618c8022862f0db418b83b494270c4c044846f066d28464bb823a869f0d541a74a0f941e12ec1da4a0f87720ed41b6823b030e0e32501c1d503ed26060e8846308ad12661b3891c86b311bc24c898103f50d5e1ab8358800b028c00240838356020a15dc0450575075e13f81d68b130c2c2c449dd81fa27720cfc1b1033d261618183aa92e702d450743ad8506135a082c115075903ae08280ea830706ac0c141fd888a07f2493c0971309248e0e18972819b00dc06642b585f20ad2452c3031365087e25f821e8a8f0bec15c44d585f213521b0c03111490a5e14b8361124513ee1178a02857b0af4493811d04dd0ece2a384fb076525ae112896a935b0a1426841d7831a15ac4d681d703a6008c11780d90481283e0e181f10451283618383aa941711ac26b4a0988260642503c06300ba11f41144a05816224da4fbc0b713ed161e0e5858680f301ec03c8456940708b40114a01928223944ffc121023a2422340c2fb05b5113e227866107ae1a02227c3dd07a619aa10ac4c70906137c2578456841b0854227820c93fb1acc4fdc46509ad277e0568936800b277c19d80048ac7140c2b1839e93f3141c16949f78656022a4fac3fb02ed27ce19189ef80ce27ba4f8c05f00b605da4f7c097010127b617e806493d70c6c04049e9890a0d6a4f3c31b0589279600b809286d7039c1b582d493c7045c12c4305860a0b224f0c0ad0125157e18583aa8aab028c190808085a701a404040058abe15742aa8507000a0b9c16940eb818e03aa470c1c711c10eb618383fb075900160028080801b0034007806493bf0b9c19d834a8003141c000498980b201741d74987839a10da286c305130d08c60dd8230844f118c11344db851e136a140c281131101ce05b832900e6022a041c0830a1a060a4eec0c301ad14b601d893e834314b40d049db80420074164806101b923ee06588fa8b0701742c14185835605e40c2470188c20cda2c3c0bd0b0d1bee37d84190e01276603a890883fb114c0fe49d7807e085a374c0990dd107f60fe89c903f52756243873293a7081437249d1822e273e18383ae8eeb034c48442ed93821d941768774939b127421849cb80d201fa4e4c409081e26024e3c111075d2716204868892ef094c4bb8258938700ac014873c93830bd4178875e925705e449546cf813e029c36740018a2e00024dfc02700561bfa4d7c239135d26f624f894293771c041c186f484b70184031825a93730b9c27f49af8812103c4d749b7895e12dc205840d05b60e524dac9b507ee0fd43bc49b58ee60fcc3b841938812103c0e38192844f089c25449b38812103416449b1848e1c2a4bac02f12e919761f0865c935f07140c94975819201c448446f38612127c20dc0bd06c50e36091811f0045033601c80cd0f690ad615a82c887170bf41d540cd92ea1f4c083803b0fb200f43f386f30de2033420d80cf01d1033601d87d9007a1f9c37986f112a2007c00e80cd034e0e2c03182dc87170e2c1c684bc92eb00ec3ec89af136225d43ee49b1855a0a8c3ed82010fc526be0de81bf0fb60ab43ee48ed837e069a134c10511d908c60bd818e83bb08c40ee8268935b119c1608416893311bc0fe44958932125422b49ab86260ee2256c4e9134512ae2568443095526a623083530945217608380ea90ab215443482a110b9269e27484d0934b086c0f5441d89861072485c45b1215268e23d88ee933f0c14166499188e60a3c2b2498d896608ea234c18d08d207da4afc11510e702ec0bb453988d2257a298c5e3077a177a067c0cf019a12f2295c1d9034a12041074339821614aa198c339088e0cc2290c23103ba09ba0cfc419033d0dae29c8520843f11fc273404d809a14c4110421d932224d4318848507c60dac10e8171043e21ec44183eb10fe16264cf8438843f24d44c88171043a121410f8059016203b44ce421f87c60d8a10ec36b132208740b8887b11060fac185887e843b0b8c031806106d6087c10e8991060e0bec18083cd04b22634156887f10ea21cc4d18103007a0acc0158588931b263443049a390fe0dfc43a499d933a1f4a4d0c063133f017c1d3499d82ca209a1b5c991126a0dac4cd81710fa6057c0b288470752209a4cdc483040a13921b5c99106d5265e08a8176932326444cb893507c60e924ccc5090101265e4cb83eb07ce233a4cbc8cb07ca23324cac443089a0cd2219c43302ed264e030817693230f8c2428928931f018c02d8362931b0fb4456498b888e11540fb498988da135a4bdc0ff01820e0c07340ab815625ea000c0d7000201fa295c38901d51436295850c930f1044164498580ce) (ReplayFast.packedGroup 6 0x295e0f4818294ab06bc123819c8dc3026405286e094a7294c0a281470db106f6205840f037a069a4d8c9b10e51294e38581590db900be017840f081a01d406480228383102c20781c1034d26c64d8872494a30a6c10b46fb8df61c22527c731149b1c9420c873894930c6c1654a47948e1c141bc8778948f0dd41b88706948b1d841b9876285ef0bc417b876094531cf40c2874091db102c20788ec93db102c20682da93b3111426b49d587f20eba463c4530972231a4dec40908160c244de4693839a1a4a4b0c445099d1ade204840f0d6d257e36583230ebd078e39381e30e551aae35589b2928f0c2c21b473f8e961cfc0f286d2927b0fec4af48e1881610341c482dc91970c044d948c793fe09ba043c451088a021a3d1c40f081a1e8a459c4450272135a3d1c38d09f11ae6204840f03de1ade0e181908d5b1ce44ea87268d5711442048445081a0c04353c33505951a7e06589d88d270c2421b468b860e0d5c1d7468391020fbc46643f79102233c1fb88cc87eb0fd41f988ca8cf328a41af46478fd20cfc46344bf89820d9c32343a780aa01441d3447f88fe12fc211466d80a201541d5465580622382323c041008a0e62320c2ab054a22ca305c0c712c1159e02289ec84bb19e41e6864104ba1a2c140860b07a61a7a12ec25d0c8e159c35c425d8d721adc140860b0d3e0974275888d07a61a2a305c60b0d7219061f086788c1713640bf86790c120f7434545e185f60b72140c2810d5508be2648367098208bc4a342818caa291c349860b050219042f046559492120c477868307ba19b2043c087066d10de2058409086d190632085450ac2291435684e90d4e110432a87a30cd919065268641051a098c08c83ad088e0ee2141c2831279293652689670c15293652381250d25292e120823d038a255a30cc4cd0c32122a524ca450d59291e1eb866c948b0f843364a4380e2008a520c48509e924ae01d892a92d7118c4b54a3f87ae1a8a335c3c5079a19aa51ec17f09bd28ee1f0863894730f641f08666946f0f3433348f589da23d24c9c05d132525be06080f312dd28d61ce868c946702f41af4a31890a13c2517c4d902fd28b617e82dc817302e41144a2b80ea049a3d1c21b0f4528a622f84ce944f13ac48d492b835624aa512c2a51155288e05a8228943b05fc27949ad88c2288a2b8c4eb135910ee13e8125143a15c202dc05b087526b62678443088e137c25883b488db11b44d6499586a60cd4198899506220c144d44a2386a612a2471c3410669138e26f88e309c5286e0308a1a94430a0c269481d88ca20723ffc3710ffd287e02c835c943b111c26b4a1b80b20d7a4d1c4ed13451e8e22c87a29433113419b45ed869217b250bca0f022e1012240c447089a129220fc4c30902107a507c405141a101a23cc0c9120d108623c842094030d4c20349fd89860e4a20ec4810839275e00889d68d5311e435449d780a203724c5c1cf052d033e06780ee8d531174354446983a211a2354c42b0949104e22e841286db0c5c1b683b48caf048c18c83ba8beb195c33783450d5117be2fa85ee8c1315fc22688ee8beb18241a285f4911b223447188ee9303136c299497788be252627484ce928f0d9c1dd493d89a613d422f84d69233267c16683010945245e0e48956922b201c467837511852416115812512951a5e22d89048cbb0f7c32e46638d2e0f841ec86628d2f1a5c1eb8670922311f44c048d784ea178a44ac4c70906245a446c4c109c5215e1da84b109cd0d461a882c8905b09e4410482b844a0a2a0c3c27f04560754500856b030e0af2411c3010599208614c893c882f119420b481d806600c420b481982e2215a3fac4c1071d1ad6230831306690b46092896680170b44005422f845e114425e422f845a08ba33dc4891119140617a85008847010c02284228913122444a46338906254a308c12511d1159e26085668bcf0a84156886c88cf119c209453b84f224520bfc17f103205fc29d86108a870a34130453b82fe14ec14189fc8a7705fc278448985462162187c475061d11c61648330888311ac1d6441580c2017c21d430f868a1222145c1d11221092e055813c82ff05fc48c4223819203720f5c303058905fe27684eb082a0c3c11186490d6e179c31981cf08b609d41468219051615142a185350a7607ac0c084710b9617342418a15045a07640bf81970402092c27384c10d19088e18784eb044617342e5847104fe120c4c58a1509ce08b40c384408c5f09fc0b980db0fe511064bb898c87671f440b28824861f0c3c20a84eb076620742f3863309da13ac35b821b039e116c13a85cb0b9a0a3414585450a8614d429d81eb030211043508a1511d208b40ec817f0c5e1a32220c4eb08810c3e20a830e86f7086c158430f89da13ac1d9881d061e19ec24c83a90d6e179c346863304ea086c072882d105604c41bd87f48cf713ac238c6a108830f5c33d430f903a0a341d9811909da13ac1878123062e17342e586b70bce18cc1c684fb04ea116c0e78263043607642a285430a9214d429d81eb030205fc0cb81a504961ad434684710afe0c34220430f903a0a341d984eb0bce196c3508275039e0c3a40ec4eb0c910ece275827f03a211a4358430f82360efc18783b311ad0c7618e848c803f007c0934415882a13b440cc4ef0d75))) (q (ReplayFast.packedGroup 6 0x1d1c253848704b901fe01380090ebe01c4000874d01fa140c01e89ed0eb901c617182f305ce1ae43b0400980021d3407e80d5004e12e403880090e32030c03f823f01ae152c28c874701f61b9401b809b0a060ab4397876701760ffc0bb8115020e067207dc00101aa12e403f823f0a961d1c11e874d0812103c05882ad0e5e1d9c1ff817704fe017c0c8407f80021d3403f872f14b601fc39780010e9a042407d86e482130a8c102875881f701fc3978009028e1c6203fc0010e9a01fc00181bd0e8101fe084873d00121c6406180010e9a03f406b85190a161d1c07d86cb03ca01fa07dc74700021d3409c80fa8213002438c80c300021d3407e80d70a32142c06a8409081e152c0ca874703c201fc36581f501f70a9c3a9407f80d2028403f40098002035422884b9088a103c20681090d9603ec39e823f00121d4c0fe81e90b2616441c68763066e175c1df85d281f703ec3978109000203542298409088a103c2a58197032a04b40fd4197800212e406a823d001303ec004410981f604ac39740fb80021d3415182ad0eb21d1c10080030e8101c6204840b035206e40db87650e8e127c1848434800301c4000876306e627443b040718ece00041fc8a44809b0ffc3b34009825a1cba000c0090a4a009c47687410076056c0008747035a065c39780fb0ebe146c084804d0556078403887530d961144222832f026602ac38c81470dc9065e000874700121494476874102b6141c2288445032e1b2c09588b30ec60cbc27c8373073e15f20cbc07d00e2079c04240718812103c0f081e512fa1cf2000c0090a4a23b43a0815b0a0e000437280710d96019c0cb872f00fe078435b819f0e79065e00086e502a61d6412281470e1a1f3c38c407180021b9403881330e3204e40a3872e80e3103c20489230e7a072447687410012149428b80d5097209040c181e1032e01c438c80c301ae03cc2b6870c832f1144222832f0bed00c6228844503e62972000c8ed0e820024292815b000204240cb872f01f600c20f3c95f0ec500c639e81ab040a1d6424e824908661c32000c03f039200242838409081e00c40c8892303c21b2c00089cb01e61c6434f870c832f002429288ed0e821cf40cb86cb033f067c52b8752833f1b2c004852511da1d040ad8507025a1c643b1895f05a5065e29e8a5e82b71d7c204840f0152027405187470dca1b2c4918a5f0a7a1cf2084c2e3032d0026476874102121c34079824f004e00ec0f384ff012a056c004875e82b702a40538747122e1cba004c15b0d9604240f3870d0e8214bc2a98221060e0bec18487610eba1d941c1819f0832002416a4221805a1d04084870d01e6093c013803b0a3e079c27f80d5095e12dc25c84b5081608843b089b705761d744bd82490eb209143a380a501361cbc372803f00de04ac3ba42218e82042438680f3049e009c01d851f03ce13fc1268117018203cc07382490eb209143a380a513ea1cba0f3c40b081a0b8c0cb86930eca0bac16d875c833b0b8c25784b9096a102c0f3876082b71d04084870d01e6093c01d8027095e12e425a840b033a056c030811702261d84397809f09fe079e17489b714b1067602e809509fe065c05880bb05ed065e204840b0acd056e3a081090e1a03cc127803b004e056c3a380a109fe0b8c29b8409081605740a887190e5e05dc096875303ce0884242876712860ffc176415b82121c340ad81650dc9056e084870d02b609143ac415b8e82042438680f3049e00ec2978027049206740bc815b0e7a1c640188227140a065c27f4109821210cc3a3410982121d0401d80270896114c205840d043206b410880e9002e15dc32a805d015a02c416d872f0ebe1d7407d89b88cab0424229844b043208444f280e88aef02540494567930e0bb228dc4090816121424384310ec910ce0848258849f06b40d88747049e1d9217bc6e5029a1cba126c37d081610341c083850ec228b43ae424582ca274a113c40f081207140c8844b08160b8c12287650aee26f44a182270ebe1954126424585ee270417580bd0ace1d720cbc0a30ebd000e3b3800301e20404081872f0ec20ff44924003848a065c21981af00761024207849d0d6e248c0f086cb004a13fc27e85070a0a0674001807e893b00ec39e89c302f224fa0cbc197048e182c38644338812102c1718767093a0b8c3b282ed05ee02f425083f906c50936173875c832f09342a5851b048e1c3437f80fd137e06bc0cb803b048a1d9c470843309fd2386204840b05c6238424e876491c30b8c17b82eb0d7323843ae454b89721ae411e89c88a3706bc0cb873d02f2067429784338a4a28a21cfc76107fa1d9a127c409081627343b34245835e012c0238a610e7a05e4531874714ca093c397850514aa0674386824514ce041c3ac80c70196249437f871907c603b41be89dd0a36152c1cf8761040a0fec372809d0ebd093e2918a610e7a093c372809d0ebe14f42194a67848e2544386443394ca1cbc04a876707fe1284219453d83c2060a127c53d008e06bc1028759048a093a532c2a30132274c3ac4a6194c21d1c531c0a501420a9c39786cb02721d4a530c24d0972102420786b9124627243a986cb047a0aa4051872f0ece1d7c08683ff1249297e228844514bb0cbc055449d8396127421a4a5b855a1d1a52cc2bb0eb9) (q (ReplayFast.packedGroup 6 0xb4207840d00fd001e03780a1009a001c3a4800106e21d2a003c0d500de025c01880950292001c0de88db0e161b740f28724800f052406a806f012e00c404a80070406236c36e400782920424048804d018e000c06a8031008e012c02480950002067446d87350e4a293c39882b307060b541b58557000e06820cec14901aa00c404a88db0e150526084804d01aa00c40a484090c5505260de89b102922492063c4af096e031c1ca4149837a0244030810d136e000c0a4819d00021c441ba86f4833b0674000840906ea26ec344419d8e9e091c3a141498812102c0a4877b0c510526000837513761872084c149009b042403780a300621ccc08a80d50099042604a80d5132e0c1c06a806f014200c404a872706c6128439d40d580de028404b80a30062000415f8451088a102c06a819d02120fec001870b0dba1c9c39887370122080c1c28325149e0cdc3264109814600c4084419d821212bc25b81970731042639983fd0eed035625784b7072601bc0508097000203540a481ad021206741b887128213000420586eb0e92024410181090ef21dec192864c835b000415f819f88a2111419b419d8142025c01884090816067436e87270e6202441018383149e1a1a0cec00107fe0dc43c0414980de028c3b8800106e21dca06ac40b081a0b82063c2fb136d01be35f809502ba059436089370d79013604a81768063027c04c80310d9e1af402686bf140a0514360404d813e00c406386cf01221b5404c86bd04061b140cb86cd083201bc01f869f009901be204840b0b7d013604f80310d8200c404f80c701321af410281490d9100c6053806f018e000402682bf00621d54102829f0eb501be063809900de067410086e3033e03540a486da833f1b8c0a786d8833b026403781970dce031c04886ef0dbe1064204840b0d5d01be03780af018d065e205840d0d0102461848090818f1b844c180c6832b0b9c281400985d6140a000c001114a00220adc9f909fd01c60208070801300044658008818f029404f86c6801300240b58403018d040e4b3829a818f00244da8280810306743b64067945e13c2026c0a70dd100260008067001100ce25084f680130024040804d00021bb401986d7032e0ff41b986ea8067232c0db4009809a0004204840d0dba0c14465819f0e66002405186c300de02ba004c15b0e46080c3928179035a229439a80090e721ccc17a81b5005200fc019840f081a040c361806f0046031c38580f90a5a091c394810f04b1040e392803b0e2a1ce439982f50e4606d40148409081a01a408184ff0a0e27ac16541038e2a01a439288a50e6a040c07c87290e16065418d8269046e020c0f4872a83cb09240e0c2050e5906b645287370df20dcc39a415b8e72056c39481b911961ccc17a8409081e103445287350206067c49186b70d86078416582b501460c6c398803d0af1067e22584450d5a129c12e415b9196102420781c50322114431281948103013400086f100cf260c355404d8002102c03384d513660c040264067800210240338081056a1cc2040c001119600040ad80810256057c38d40678002019c0cf88cb035a06de09a8080835b232c38188a50ee20dcc3b941a9820e05da048c409081602420cfc8cb0e65024624f88d480cf019c39b8091000106763bc83830e2502461a080910101065e4c989b28123114425c8409081e22cc09c8135032a18944bf85fa80cf0d0417380010122019c040812b026a1bdc4d9830306e61c7a040c4510812111420686a680cf1c540cb809d068211442048445081a0cd436182c700ce0c8c04083030a1e1cd42ac83f10695065e06a81650e15024625b845102320eec2048665077a02420cac409081a0b2a048c409081a2924173809d00da0d2c2ad85110121056e20482b4821304241bf83810e1d04263b583850e2103ee083896c81ab01040658108809b0cf419f876880030134397800102961c62000c04d0e5e000437f800902aa1b92026c76300021bfc22884b708a612e42228135025204dc1dd83370e322764137804d12be015e329811b0c6d01360268056818712bc25b8041008a0e52017c451088a00ba05fc6a5077a1a72017c135026e0cdc017407f807e258a038c0c71211015e3b180570e320ec422884b7076a000437f8409088a01c426b81370e5e0fa4348407188a2111403883370ec612dc1da857c80e31d8c02b87190762114425b83b500021bfc222813502761cbc26b83e90d29015e00086ff00ae04bc365405780021bfc22884b7076a1d8c222807d066e04c4017c4d70af9002601f802e8007102c20685e08003000c000874d01aa06dc0d987470a961cf2001c0090ebe00043a680fd00061c3406080d70a32015c29480fa80af030401c875f00021d3407e80270816103428a85190a3a140c17182ed05ce1d7416e837d01ce091c0e08740800700243af80010e9a03f4013804100e201fc28c800300ae1b9401b84ff0a0e277406b8719017e030c084c40f081a00b452140c38d96079c4f7405780fe146402080010e9a03f44ee80d70e3202fc34f805701d1000e000874d015202743a386e50006030a03fc0090ebe14a403f80fb815202740ad87470dca030e101874080ff00243af807100021d3407e802708961114281803d007600dc3ae87410dca01fc17f87650406) (ReplayFast.packedGroup 6 0xbea05bc583016e101a07ec0fd02160d3c17640fd855a0ecc242838d0c620bb41cc83a500c60e7c2038229125a07fc100846f040a08541938a2708ce121411481e1141e285c318813d028618bc0ec82fd133a108c0e0816f01fa0de419f42ad87660e3417683a5027a101c1aa8937142e0c743d282ad13390ece1768105822a041420b42fd881a0eca176c2ed05fa0e341c5c485074a101c1838a3285db12141768307073e0d7a176c621071a18c42428399071a0bf4176839f126e0522176c621071a18c42428399071a0bb417ec38d090a0454082806307560e2c18182fd017224b4102846d0c4210c416982cb0c950bf61c68105090a18c41cc811507560c0c118833b08560bf41bc8487118903f64578885100e222407e81b4886320e40b287e8863b0c740a886b28857200c4668379117d109e088834f875628341a74413860e0cc21b5c1e704810d3e181833085db104c176836b090e0d3a04cc099013e1e0a211c7e5029a20d21a7c34f10f502d605a80890451105e4c2833086d3121c45e42ff8886286217dc2fb06d1052620982c7028a0bfc0a48487107d0cee3fe8809090e200a118c8cd1146121c4684147908608c40a381450f550bf645187fd06f222620acc15905fa1f040a6881485fb051c0a287b482930cec42440df85fa037c0a488448827220c42d440d82aa05443d9432f888a114419740d3897212dc06943b183ce08f21cac303056d018e0318394873f017402c83aa87330c2c21c839580be0eaa1c6ca2f07490e1625d89e285fb037c409401b862e006a152c67b032e0a9445442df85fa0b7a1b0c46f06690a1e2418210807b21541b082ad054a229a01dc15702aa1f8201bc03d007600dc3eb41c78c360c2c0e3414f829e05343f0401f890a17bc1a385ec8037006c00f41638fa220940b1886e8383109c35740d381a60702118c7bb029a203a10fc1550f3d071e21c8431038e105a084c7ad021220c210bc21f0906084a0f7c121004507660e181ef031e0a1c11881d90906099c10b436d815a06a21b5c85b0fb60534417433b90b60514417415382a61f8c438814d106503fe07e80ff1159029e05180970fd1022e053833a801b0034045436990b62244154888e86af0d5c3e5436191160a8c4494159908e1f4c0ac882685f30b6c17c4357821221a21a7c7e9029a20e21a5c79b067f05540a88796867702643f442e986020ba218ec7c302ca205a18ac17302ea0192184c491087a123a182c88f10b60a8c44b42e9816e0ba217dc21905f50bfe426887b028a20e217dc86705560a9c43042f98f321fe40a687f085ef011417c806485e7130c46c40e78182039a176c83f029a1fba174c00d13ed0b8620784450972282411f4009807a002216ec1b90a010b6e0a5806f85b6057c03742db8f6e059440542d385a60b6c3ca831f0f1d0b6e190832311850b5e3ed884902b220ba169c8bf0f220c9446642cb867a0cec3f340f9870603e401e80250146158a06fc0df108a05140a687be858f2124426848710a10b0e224844306290af61e683c90cc10aee1e7865c8413082403b8456856b20e44b8887a854311cc0e7821b051e09d426d81ed0aca15cc18e424f86c2093c46c425f8846171a127c42b0825028601280a10a050936021817b03ed09260e1823a83db073c239821b130207b205ec0bd0de60b0c1b141839436100a03fc1830a52146406b407180fe01c2122c07f13fd08de03f88c6845f01fc3d1422780fe1a2a110c07f045d080e03f836c830f01fc0c341fd80fe0b5a0fdc07f069d07de03f8a1483eb01fc1ab41f380fe0af20ebc07f03ad079e03f84fa83bf01fc0ef41e580fe161a0f1c07f06d104fe03f813e81a301fc06841cb80fe15ba0e0c07f1211008e03f802280cb01fc03241bd80fe0c1c2a7415391ba058c0a98826832700f40c941b7821a24920dac029125506b626c8a3c81af03cc06b41a188c226520cec45b1349065e2f38488832b01fc18581cb125d035e06080d68327029c0ca415b82b621c40b487d282b7055c0aa87e28293051c3d840d981b2173a084c15302c6207a06cc3cf0501035623283ac818f00940ad40bf83d2020a054c1cf04ea150a04ec09d10e20a84430409d855a289204dc07f069e189204ac47309150246239890a80ff172c40e85c2807300e449d406f82ba1e82026c1db0875012e26089788093230440283791229011e021803f08aa113410b402d87be0f842d3400780620004003802d0e1604d438983790de900b6003803100020afc2288453097211140168135025e04ec38a873709ae1cac1378049008e1ccc197809d063e1b7431b825f0381011e0188007005a04d4024812f0e2a294c20481350122102c1018047032e293c06c860c8093001c016812f006204d409d84b708a20eec22284d70e6e0004204840b0e4e026c05486dd0e66011c0cb80d90e620dc439a8049135e23c40c989b1149a18b2024c44509ae1cdc22981f70e46078c29883f90e7500b60038031000200b409586f906f21cda016c007006212dc25c80d3008e012425b84b901a60134003802d08a222cc1dd806f013a026c02583fb00fe02440de809502b21c8204ac001057e102c05f857d010e242402286fb06f2000203fc1590e2d01be00080470dae0de4376404d948e0002025c1590e3901265298714808f)))) (q (q (ReplayFast.packedGroup 6 0xe6c188400387f2000a018c07d012d00be13a81ec80570c9c15b400785ce03e2001c307018d0006000805500a2000c1d780ab0003001c00082bf08a211140158031005e22cc19b8064805f001c01781150056273c11780310056000415f832f0af900be018838d045e00c4015800700020afc0174031805600c402b8007022a112c22283af124a083202bc281000e045400082bf08120ebc183832f0ee60fa41a483430ce500c6015800707a204dc09a81b703f226bc1ed402b800e0004040802b00e200ac040822f000e0004222803106e20e34368813702520c9426b823700ae1c7a018c007026a0e32015c06907c6001c000877905de00ac003844507a204dc26b80670f0100ae01584850ee6021c369832101460d342ae85070061021e000877907aa001a040c00700020afc19783ff07f60f02038c3fd07f60c7c1f44069800e0ff43c0403186ea1554383806902521c82015c00707fe1e02003c409081600c4021804506a2001c52785c0800f00c4028805500060a0400383f3075e0d4402280430812102c3bd85c0800f00c40018081000e0df41d3400786a201141518041000e010c01a800100561c4c3a2876d0efe03d40d882b30832087c27e40318006000415f807101820cbc18389c70182000415f8087042601c41978307033e00c400184450186256c1d78425022e042c17080d3048a04cc26b85db07c9030e000895b128e0de438440c18062000c032c25f050100c639b803100e2000c1d2898912b60df414080c100ca0c1c1c540c18002251c3bf82f10056102c20780f10222045c08587070ea21c4c06081b90072091c0d3874480e3000c00082bf088a0a04061819f00e20ef41c6897509f21a8409d84d680e3000415f80c3033e1de41ba870712ea021c03881448187000c14080c304bf08bc16540c380060a0439b83ed0ef102ae0408351008a010c00084af08960dc43bd825e8103030c1a8804500860104205877f0e8a1db404083548007000415f844507ce135c4b080ab07f2000c1c6837707660fa21bbc38d00020dc4192813b0da1000e25784b7088a0f441c7800307260eb413440ab87ce0ddc00082bf065e111426b877307d20c8436980ab0dda0cf4204867487d3102432c437786ee00021f3c4090d610e3e3bc84af096e0e3c3b6837f13890f4600083d10ef10f0600083c10f010c7e18f877687cb00041bc86fc87b71d5c3a882a70e950f5609a83d186ea1c1a1e0c3710ef907e62298409088a07e439f85e4871b0e3400043b38276067a1ccc055009e0d721c6c37106f21c121c5c77307de1cda0a2c7370e420514389436580aa013c1b2436988be269a1aac4190b610d4602a8053086d058e1ab848702c50cfe1a8833e801306c4004434f93120b5200fc01f0bdd0c361d2887e803f0f8c00f85f0820b0c0408242cf9322123403e830d11c5002e167800a867f0c4c3804147828e225a188c3e50621025e04c80970fa50cee1e0839d0c9d0cd6030805906c50cb61ce8600865710bc2168064856f0c0415b406d80d201b43c14329888e113425340bb8176236a191c45f09a10a7e3208891053e225a15dc2bb0d0a0f743384311913e0fb442c430b86260d6a05ec0bd06b5016e02e805a860b0c141f683e510d90c1645c83e910d50c0e224821085bf0b7c18142ed851a185216dc2db06090b5617683f685a70b541694305916a0fb4432430386060fb41f788c8860721f41f5887885f3018450f42ed87ea21fc1f8887a85bf0f941f483e710ed0b6e1f283e910c50b561f283e910fd0b4e44083ed119d0a96223844d0951065e0cb82a510bd0b2e1de83c10ca1084e00082bf0112067a106c30b060e129a0d1c20d08fa06940d18212858f0c2c18384aa855b0c0c20942a380020bc4172876e85430cd41888470850b1a0c1f383e910f507fe0ff820708ad05260a487c48487057c3e3423182ce05a43da421f8aa20b52037c23100de054410f40df81be2672118c11905b508861e782bc842b116415040e781e6039a0f9c4bf0441031e48d8678813f027c063418788de061a0e0c45503e505364298829029a1f620a4c15102aa1ec20a3c369116d04f633183cf0cd502ae14280aa820b02ec1b1409d813a0c1207ec44f01fa0f541e8865e81fb199c1ed867e816b0c7c19187870f160a8c3c64063871a02d41d28111141e02d409a8105071a03f4242899b016a04441d58303141a018c31882df017211b416981d90c9503f61c680b502220e9450780b5026a03f421380b481fb0e9405a8111071a03f409a8a0e81fb0e941c680b50222283c05a811107560c0c1c684850c620e645068129026e134c07e8139876e0ee425888fc81fb0b1c47982d300ad02de09882fa816b188407e80b702720e3409e80b5028e101a05ac13d01fa02dc24289a10169051e194832d125a07fc10a413d871a02dc09c838a81bf05540a887b4816f04f4183838d01fa04e405b848513060d7c18e832b01bd04f61c680fd027218c42428407134216240a481330279037e06f81330f4e267206fc0df05f20de40a341398272245c0e04139890a0e3407e80b30272265c0e0897307f618c416f899b00c6288c23681d9048617ea0ecc2cb0c8d070607e80b3022a265c1fd838d0c6212141cc80fd13060e3419d823108620de41d58303118a121c44c413d93c6) (q (ReplayFast.packedGroup 6 0x13a406c40878b5613d4042c281078e0f0c2d984bf0b71020e1ce85b280a713bc275808307fa25340bf83e1009e014c114803f008216a42ca821b0639020e0228041072200b42d783dd0b6d01fe01f804100dd01d60a08479028501b63e4815502a21eaa02bc3e1147d00e6438814b109500de02b88188063079c03e402791f223fc30280270c122432014c3c50501009e013828111ee05fa013c3cd0bf1008e239845b0436073c26d802f0ae60b3a00ac357029e0422009c473051e027c485400d81962542002c0050fbe01043da8009025a02ba004c04101bd001600487d3000a0034510812b0026259c2d1401384ea00243e98005026a1e7402087b5001a288402187d900fe165c3ea818d0b89003600487d3000a04d43ce80230fba010c3ec80410f6a0144006807f04ae1f52006c00504e60144027805300aa078400684c50b35001600289d70f0600243e980050fda004c3f2832502521f0403680230fba010c3ec8239017e1f52009c0090fa6001409487c100da1e0c01187dd00861f6400a8055002608e43ea82c503d20c6c041401393ae00163c180230fba010c3ec80410f6a01443ce80130faa00e412b801500aa0b243ce80410f6a035c28c856900861f6400987d500461f7411a80f300121f4c13980450fce014c066896908221fbc0d8841905d602842148005002f121405c401383d201fa004c27302d6002400989d70285004e00480170faa014c009818f03e20aac0024017801201043da80f5008a1f9c02187d900a2014c01481ab002e1f9401389d70f3a01fc06b81e10a320ba40c987e8804f010c3ec800900821ed43c181e900fe01d200bc0170f3a275c004c0430fb201043da805100a600c43ce8009013202940458005006e1f5403f81e1004d00de028805303e2009e1748038801301043da80310f3a035c28c802701ea01143f380430fb2005400487ef006e1f542868039802e1f9201bc0410f6a00c43ce80d70a3214a402181850fb100c602087b501ea008c3ee80450fce010c3ec801500aa08e43ea803700621e0c0f48a57036a149c17285090fca279c0424031808205ac018403782d6010404c8031825e0562011c04300821ed40d38087004600dc3ce402381361e0c01280450fce005405987d30062008c17582e50fde1f9428680390fa9008e043804300821f643da80f70046031415487c102621f7a059c0410f6a04a4057c15d0f81026e09a813b01361f4a053c2a70009026e15487de810f01043da80450fce0e0c3f5837d0cd901d64eb879c8073010c3ec817900821ed40c285230a0a295201bc96f01cd008e0d782470071005e1bc87ec800b00dc002802310b601d400b82d7015a04340bb40758ffa008c42d8017006e0b5c0568005132e01d201bc8a30046216c09487fd000a0dcc4ac88a0802f041c002836d035221cc44e80170fb602cc3c48927000a06a40598789020e21cc44e836d0fb6144c2838086802f0cf43ed4005813600dc45080a7105e001447d8848800b029c41780371142005c1c4889b06fa0fec44e88a307c6057c3ed800513061e2200bc0a7105e03ec424885d002e057c4f087da806f00dc05787fc814f026c05389df02ca1f6a057c0af0c1620ba057c02310b604a4053c15d1091026e42d802380460544417402382d6008c0a588490196251405b88a1006e1ff2043c9f3114501d6450803786e6228a011c157112e008c085815502961f6c42480cb12da0ce41c3898311360df40aa87db0296212403a816b0f120bec0b88267024e0ed44518077000a2272011c7cf02962122003c27b1226008c2378007011207542b58189006e021c044827b028620ac494408782860a840308924806f09ec290891303aa15ac0c48089013604a406e89db120e0184198841b094200861698280800f008c00c81d504f6148404d846f018e021c0ee856b02f6062401081df0112001c3f9826901ba276c483833106a61054030803705b225742a3403785320e4407e400784f607542b5802303ba148400c8913015e05ec01081c3011205cc094831503f60cc4286829904f620ac0ba817304f607542b589130386022419882f7055a0b8c18d809b03c2096c0748a0b006e0f8c278800701e2222444383730ff5001e05380070fed03c60d781b11161001e0538801100a200c0038784814f03fc053879506e61e4a053c0a70af1031e13d80231226081c0ee40bd840e244a011c023013708cc08e8940804709ec0e0891308de132c01180c704a9008e044827b03aa0d6404d81c1122611bc090802310560b0405e8332813709ec0e0890103aa15ac48981c30112026c0b982ff02820b0407841a78fb2091c3da419f860e27520cec0411261027e10a809e828b116c10d85350ac205120c0c459061d040622f83ac813f11cc22d8275039e00bc10d8263033a0abc24682b103660bd4080809e82c709d40b8837a828b06740c08618812f118c04b40f988ba0cac25140f1823a07ba034c3df00d1034e50280de819f082c06140018002033a063c00103fd030e000820880f3000403c40c180022252055c0011221028e0008494812f000447240878002239a040c00108ad01f600084bc80e31f340aa81510f5d00ee17e831d02c6121c01d406987c2197a032c06502c2055c0b487b680cb0194121884080cb052c0aa87b880af) (ReplayFast.packedGroup 6 0x4b402882df00c600b2039c291052a0bb202dc48500cd015e16e899880ab02a429f807c80a3004c140404f82222832024c13700790106411803d81420122009c0131442009a011c919059a281c04d401382fe004c51d827d0081004e277825d0082013c01e828f099a09cc23981cf09b6085401181450b0a14cc2b985a50a8a004a027c041099a13bc12e804f042a008c32c404f929a1792020ca0b09de0974239803d0082013c31a81cf04ea0a5c30b404f808201341ec8650808301040268a38808313bc12e803d042a28ea01ec94d07c2177201dc41f083a06940fe4037839a278a00ac0570cd20f6433e400d89622472001c00d000618442bf888d11d201dc020807907f60a6c0ad400d80060d9c51783ff07f215fc474831700e6032c0278077001a1284308829b0345000e0018037002a28bc278804d053500563048014806f000c4d180158c220a6a001c0030afe23a418b807b0252005409684470106135c307401592ae094c0e2812d00fd000e00a84030746000c4f18259039a15fc194825c805b0a442bd400388060e8c1d0857f11d20c5c319840708aa113403d802d023e287401b8131120e000c04b820e806f01ec2268455062e23dc01b823f049a083a016c4ef04ba005624c848500a223a4308857f0086048c2238455089a00b40408407145e28c41d6829b007624e41cb820f049a0694136801500aa196201dc0510afe111c24c88e90c2200b40408403080e0e8c5178a31075a088c14d894d090a00f44fd813f00ea016c4c1803a807b00b4040840311d215fc22384990c22010c2038a2f14620eb4129829b072a04cc295829b090a071c01e8659016a065a040c0510afe111c18b88e902461214094812d01020ff4268860f006e292a040c04b00f2135c278402d80a2121424c802d02ea0fec4758390805b15fc03b8051062e00b40394079862e0d9c4fe83910d021002039c36713fa0e44340840280ab0d142fc4051890a003624c88e9001a23ec0c185808083003447d84048057130418b8002802309e40948010804305740af87b0802308ac525400f801e004414282808023101c007c53b001e241407e400f84562084008822b03b6003c1374011802208ac0398055004208ec5088259039a1202010c07300aa08ac0ed826f0022281423e822b00a200ac127821101660104439802080ab132c0ed80a3045609bc23e8081140a021c05b8055142101ce26581db092e1284249822b11a600440618073008202dc1084073892e135c279405f8252237c0e2823c8023076c115826f0022017c2658a1100aa036c23e823d0226281410880a3044a01cc0a14055845609bc469820102f62364354800f0321004602c822b0996124c250849700aa043c12081db04de01e4049821102f62364008896480ab036c4aa40518456015411e81170482071402840558222014411580b70222015423e81db042228144a540b7837e06ec11d405580aa02ce0e48248815f121419a40918122059c0b481610f3d02963df81651025019e03384f6814324541b987fe813f07ac16283010801025e04b88d91319026e4cf88230955000e2648002808f011c0034053867e1ad201ac053006a100204cc485131d025e26183aa812302440af815d0f5102463dc81651019023e04783cd0c71000e1b386570005023e14084d902fe024404786490ae20f4c31e4091811e18e4309837d06360a041a180e502e20ad417c887301da209a047c9350c750216239808480fb0a340b1400f88fa08ac0ed84cb08c6025c112896b1406074c007898300fa0bcc1084031874a0b7a001c0030061001e0018006811b000c07c408b80060caa041c003076101fe001836a80ab000c0de405380060652028c003044d013e0018202808f000c0c34045800607ea021c00303ed010600181f4807f000c0eb40378006079a01ac00303c9004600181e2801f000c068400b8006072a004c29d006d00160a887c68007003c00185b5007e014c0048005008a01041c883fb00dd000e004800300a50026002805100a621cc03f4005801200d400284d90016049409e400b800a167c1e585a0801300d4029804f00aa00241b181d1044a11f44994009806a02642e6804308d604640088005051e00242a4858d0016133a021c0350732014a005c005051e11dc029800b0b31004601a80530b9a288422083ad092e0d92001c0450082000c1c88010806b014c01f8041002206741fd802d87f2037a008c02d0009003e002837d0059002613185928007013c0014005800a05fc004809080170114021849b08410026023800502fe0264276805300a2013c01f804100160a040bb8009010601c2004c051009e13b40bb8011001e12fc004400b80a2067a004c12700fd001600285cd12ee014c027805512360d7a002c005007e0022002c00b00a60fec0ce85b7008a0104002837f070220da002c03f000a002c029804107f6022a005c09108fe00fc0028051009e0114021803500820a0404d85ad0b1e1724046808f02ee16740b8814d104e21d40cd819901c2038c005409b80a6013c02a891b06b90266029804f00aa0d8a048c5bd079a16ba023c299008e0b0c060405380a6011401f81d90b55022e0b2883a810f110c181408589b615cc0484053810e28bc02985ad010a021e02985d107c216b2029c053010e))) (q (q (ReplayFast.packedGroup 6 0x540058171002221c2010c019004211cc1e780f500a9008600e8019079e023c00fc00300d1007600c801d07b2028200ec05b052a11cc10d845b010a136c017821504ea073c2a68573004a0f644c882b1055e1a5c05f806b02da05bc02b4019810e00b400c8029001b001400640198042021a00bc9e9116e00dc061401193e2005a002c003000a010c00e885d003e0044011801913c2009c019824d02fa02ec5284033845a237c0818090803f0b4401340118046007c3088010803f001400f80430032278400e8173006a03a401940358536008e0028173008600240118a2f017a018c2008129004e08b446f805f03160114020403384621f8c0b28832800b000c0218019006600d4002809300ba02c41d58402800b00cc06f803300de049400240358086006402c809300de049406f8005945e0a6c002403380860074077403187b20f7c05c8003016d003600680a280570f1451b40218502007c10e400d87a602a2004c047001a05d4004813502e628bc00080ad004200c4040808d01b9008600680e1001204a40758a2f01490026015800d02e603845178001015a039401a84b301b2002403a820512e20084018c0c7077e028a015c00d02e600ac51780ad01c600c403f80a7013600f2018ca2f015a038c006817502e6022c4cf802b145e00f2015ca2f01c224f42af8030801b03845178001080a1884006802b019228ac06f402b945e101400680e10c4201d40378111040a03c41d5400d81c228bc202862101b601d4263800d00de081407980ab0495003651780e1080a18840698406800302b40008a2f001a03840158405073e02f43108317013e101c49b804f069601b41bc8148805702b400081ad096602f40948009825a00ca000c009000207cc0134001801200ec4d582810056012c03780ed05f2000416a404b801200ec140802b077201dc16f403b801200ac1db83b9135623a41b7831910ba0a044f08021067600ec40881650f7900ee0ae815f0f5d002601580ad0076139c06b84b30096018400481290067292c013400985020b7c18282db00660022030c281025a0b7c5028004807700ec4f889570076048c0968129062e020c013403b809600ec140802b098e0b4c16f80cd019e0314038404b875200ee015804b007601642c0403b80ca00ac02580cb06ce1fd407480610afe0c6401d82b880cb02b4015804b11de06a414080d505bd00ae01583a480230044034806481e701dc079400581ee00143d48155103500ae015802681ef00140ab81690f4103d64c58096805b12140164073890a01ca007c00f04b9026e04d825c811b023412e405380a60972045c08b04b903ce152825c8187121406140f1858e0972073c4850835039647a825c81c726b412e40e19346097206ec1a104b9036e500825c815702ac12e40d99352097206bc90f04b9035624d825c819b125c12e40bb88fa0972056c47b04b9029e22e825c81030d4c12e407f894a0972018c4ab04b900b601888f2800f00b4003400582ce001202fc12d00bd01ce2378361020a0cda005c00b00ea004c068800300fa01961ee807e80170194139829f10e2236c05d80ad0fc622dc0328273053e21c400588bb07d60cf40404065814e22aa01bc349068e0192008c06900f9002e06b89590742002c1fe83fb006e094c06a80730046004414d407380ea0334039814704b9035e08a838481ab00dc255405b87b2016a068c0690006004a006ca2f001a137a052c83d02ba213a008c01112cd00b601682768043008405240bd945e04e203aca2f1259011e0238a2f09c1011e14c8047145e12cc241827100ea034405e890281a3277c49c809c819b004413540bd808e28bc26083a90966208449c812d02a5011e14083c9008d003e13c800e80eb12cc4168252808f14ec2608074805b02f4023400582ca001200ac02d011d004e0098014818f004c32d40c5802628d2061c0130be900ce00980328183004c27940bf802616ea05cc0130c4502de009861e816b004c2fd40b380261ac2054c0130d19028e00986a08143004c31f40978026189a047c0130c85021e00986ba8103004c337407f80261a3a03ec0130cf901ee00986a280eb004c30140678026181a032c0130c95016e00985de80ab004c2f1405180261a6a026c0130ced01260098644807300e40ab8161108d00c60098066805b004c46b4029898228bc2714023945e24d200fc01300b50006263806f00ca137400040138026009c06a801e8027004c014401f8d32004c140801f00a2008c00f8031005a013424c8049079217fc2f980750bd10126018894d079a1752011c46b1291007e00f845f129a00c4009805109d212b4140891f0646008c1d2832d02e201241864051806201441e683cf0bf9007e016804d003e0154009835b09ea0a6c45b405584ba013402a808f0c690156009807b00aa0a0203dc94d0062176200fc0310026007a018c01302020a0c1d68447076a0d9c1dc8449008608b4009844106b62534140803113e2237c4ef80b9049a0a1a03cc221057501d60e7827508ea0d1c34b85750a820982018c013006100b6016807506d201340394075809a01cc016801305120a04505835b129a248431983a505be27c44ef80b9042d00b613e802d051201cc2418856805b09f42268289002601cc27384e512a612c427483b70616) (ReplayFast.packedGroup 3 0x2e1408039001324dc502834e800f04f4000c007000a00040154007800a002414040058032001c009801109b20a6c00a80c70016253c5098301062602240028a41013202bc073807304a2027200ac019063601a400980110032136414d80030029004e009800700cd005600c829509b2290400b401387b20062003c00b000e109429c80b2800f0064009858b0ac2002c13f8007043211a413f828b018e0604026401385260f3c0188096800f002c00c8473012a0c2421f84590682031c01f894f000e0124315805102360992005c00b0023006426c83e100260b4405a400b803a006400f8019052a1364520829b0042)) (q (ReplayFast.packedGroup 2 0x600082bc801700040684009800201f2003c00100f500160038009000a23a40008078800b00040608005024a048c09681290256006c0218027045a237c0418959031617ac01e80530135002600080c10012056c002829b001e009a004c001000e0304002800b040a03cc00483bb06ce01e2004c0090501) (ReplayFast.packedGroup 0 0x140058003001a0004001c00700060012003c00707ae0022006c00d0501)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14510 : (runProg 6 (evenMask 217) (s14510,get4 s14510 0) p14510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h58 h64 h78 h87 h91 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have good : Claims4 f s14510 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7157 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u87 Z1160 87),(R (R Z2501 u110 110) u111 111),(R (R (R Z5387 u26 26) u60 60) u124 124)⟩,⟨⟨(R Z250 u14 14),(R (R Z7485 u64 64) u110 110),(R Z250 u14 14),(R Z250 u14 14)⟩,Z1544,(R u117 (R u87 Z2845 87) 117),Z5795⟩,⟨(R u4 Z563 4),(R u68 Z1857 68),Z3353,Z6142⟩,⟨Z864,(R u47 Z2196 47),Z3868,(R (R Z6698 u64 64) u110 110)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7197,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1205 u23 23),Z2662,(R Z5484 u91 91)⟩,⟨⟨(R u4 Z346 4),(R Z7681 u64 64),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u32 Z1611 32),Z2905,(R (R (R Z5835 u60 60) u62 62) u124 124)⟩,⟨(R u78 Z633 78),Z1937,Z3430,(R Z6278 u110 110)⟩,⟨Z941,Z2273,Z4396,Z6902⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7298,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1339 u122 122),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R Z5569 u60 60) u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z7811 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1744,(R u121 Z3037 121),Z5966⟩,⟨(R (R u78 Z702 78) u110 110),Z2030,Z3591,Z6418⟩,⟨(R u68 Z1006 68),(R u42 Z2359 42),(R Z4676 u50 50),(R Z6931 u64 64)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7443 u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R Z1469 u25 25) u61 61),(R u117 Z2782 117),(R Z5724 u103 103)⟩,⟨(R u15 Z499 15),(R Z1817 u103 103),Z3259,Z6054⟩,⟨(R u47 (R u15 Z721 15) 47),(R Z2080 u103 103),Z3696,Z6610⟩,⟨Z1076,(R u47 (R u15 Z2421 15) 47),(R (R Z5175 u60 60) u124 124),Z7003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7172 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u87 Z1169 87),(R u121 (R u117 Z2538 117) 121),(R Z5399 u26 26)⟩,⟨⟨(R u78 Z274 78),(R (R Z7629 u64 64) u110 110),(R u78 Z274 78),(R u78 Z274 78)⟩,Z1553,(R Z2880 u64 64),(R (R (R Z5804 u50 50) u60 60) u124 124)⟩,⟨(R u68 Z580 68),(R u68 Z1863 68),Z3375,Z6162⟩,⟨Z897,Z2224,Z3882,(R Z6828 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7226 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R Z1234 u96 96),(R Z2689 u50 50),(R (R Z5494 u50 50) u91 91)⟩,⟨⟨(R u4 Z353 4),(R Z7701 u110 110),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u32 Z1618 32),Z2909,(R Z5848 u62 62)⟩,⟨(R u78 Z679 78),Z1954,Z3493,Z6306⟩,⟨Z970,(R (R Z2291 u106 106) u124 124),(R Z4540 u103 103),Z6908⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z7342 u64 64),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1358,(R u117 Z2741 117),(R (R (R Z5584 u60 60) u62 62) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z7833 u110 110),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1762 u106 106),(R u121 (R u117 Z3148 117) 121),Z5994⟩,⟨(R u15 Z708 15),Z2044,Z3596,Z6474⟩,⟨(R u68 Z1013 68),(R u47 (R u15 Z2408 15) 47),(R Z4704 u62 62),Z6938⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7455,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1495,(R u117 Z2786 117),(R (R Z5730 u62 62) u103 103)⟩,⟨(R (R Z540 u79 79) u91 91),(R u4 Z1827 4),Z3292,Z6078⟩,⟨(R u47 (R u15 Z725 15) 47),(R u121 Z2123 121),Z3756,Z6630⟩,⟨Z1093,(R u47 Z2458 47),(R Z5331 u26 26),(R Z7026 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7183,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1178 87),Z2602,(R (R (R Z5416 u26 26) u60 60) u124 124)⟩,⟨⟨(R Z304 u23 23),(R Z7651 u64 64),(R Z304 u23 23),(R Z304 u23 23)⟩,(R u32 (R u15 Z1559 15) 32),(R Z2885 u64 64),(R Z5817 u50 50)⟩,⟨(R u68 Z587 68),(R u117 Z1903 117),Z3382,Z6214⟩,⟨Z913,(R Z2237 u111 111),(R Z4126 u26 26),(R Z6873 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7259,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u121 Z1279 121),(R Z2713 u124 124),(R Z5505 u91 91)⟩,⟨⟨(R u68 Z367 68),(R Z7732 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R u32 Z1630 32) u64 64),(R u121 Z2937 121),(R (R (R (R Z5860 u50 50) u60 60) u62 62) u124 124)⟩,⟨(R u78 Z684 78),(R Z1972 u110 110),Z3505,Z6322⟩,⟨(R u4 Z980 4),(R u47 Z2299 47),Z4604,(R Z6913 u110 110)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7397 u64 64),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R Z1441 u91 91) u96 96),(R u117 Z2747 117),(R (R Z5684 u60 60) u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z7851 u64 64) u110 110),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1777,(R Z3206 u122 122),Z6010⟩,⟨(R u47 (R u15 Z712 15) 47),Z2068,Z3642,(R Z6518 u110 110)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R u47 Z2413 47),(R Z4732 u62 62),Z6944⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z7460 u64 64),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1499,(R u53 Z2807 53),(R Z5737 u103 103)⟩,⟨Z546,(R u4 Z1834 4),(R (R Z3312 u96 96) u124 124),(R Z6098 u64 64)⟩,⟨(R u32 (R u15 Z768 15) 32),(R u42 Z2147 42),Z3823,Z6654⟩,⟨Z1114,Z2465,(R Z5359 u26 26),Z7037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7191,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,Z2623,(R (R Z5460 u91 91) u103 103)⟩,⟨⟨(R u4 Z339 4),(R Z7666 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u87 Z1594 87),Z2901,(R (R (R Z5825 u50 50) u60 60) u124 124)⟩,⟨Z599,(R u117 Z1917 117),Z3417,Z6262⟩,⟨Z926,(R Z2241 u111 111),(R Z4296 u26 26),Z6885⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7282 u64 64),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1328,(R Z2717 u124 124),(R (R (R Z5539 u60 60) u103 103) u124 124)⟩,⟨⟨(R u68 Z377 68),(R Z7787 u110 110),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u65 Z1698 65),(R u121 Z2943 121),(R (R Z5870 u60 60) u124 124)⟩,⟨(R u78 Z692 78),(R Z1976 u110 110),Z3550,Z6342⟩,⟨(R u4 Z990 4),(R (R Z2345 u110 110) u111 111),(R (R Z4640 u60 60) u124 124),Z6923⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7430 u110 110),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u53 Z2756 53),(R (R (R Z5695 u50 50) u60 60) u124 124)⟩,⟨(R u78 Z472 78),(R Z1813 u103 103),Z3211,Z6034⟩,⟨(R u15 Z716 15),Z2076,Z3651,Z6570⟩,⟨(R u117 (R u87 Z1062 87) 117),(R u47 (R u15 Z2417 15) 47),(R (R (R Z5085 u26 26) u60 60) u124 124),(R Z6970 u64 64)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z7475 u110 110),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u78 Z1532 78),(R u117 Z2833 117),(R (R (R Z5747 u60 60) u103 103) u124 124)⟩,⟨(R u4 Z555 4),(R u68 Z1848 68),Z3317,Z6110⟩,⟨(R u1 Z814 1),(R u42 Z2154 42),Z3830,(R Z6674 u110 110)⟩,⟨Z1125,Z2497,(R (R (R (R Z5370 u26 26) u60 60) u103 103) u124 124),Z7053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7162 u64 64),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u87 Z1161 87),(R (R Z2502 u110 110) u111 111),(R (R Z5388 u26 26) u62 62)⟩,⟨⟨(R Z253 u14 14),(R Z7488 u64 64),(R Z253 u14 14),(R Z253 u14 14)⟩,(R u78 Z1545 78),(R u117 (R u87 Z2847 87) 117),(R (R Z5799 u60 60) u124 124)⟩,⟨(R u4 Z566 4),(R u68 Z1859 68),Z3355,Z6146⟩,⟨(R Z885 u26 26),Z2198,Z3875,(R Z6730 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7198 u110 110),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u87 Z1209 87),Z2665,(R (R Z5486 u62 62) u91 91)⟩,⟨⟨(R u4 Z347 4),(R (R Z7684 u64 64) u110 110),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u32 Z1612 32),Z2906,(R Z5837 u62 62)⟩,⟨(R u78 Z634 78),Z1939,Z3488,Z6294⟩,⟨(R u87 Z944 87),Z2275,(R Z4416 u62 62),Z6905⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z7299,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1340 u122 122),(R u117 Z2737 117),(R Z5570 u62 62)⟩,⟨⟨(R u1 Z392 1),(R (R Z7814 u64 64) u110 110),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1750,(R u121 Z3039 121),Z5970⟩,⟨(R (R u78 Z704 78) u110 110),Z2032,Z3593,Z6430⟩,⟨(R u68 Z1008 68),(R u47 Z2403 47),(R (R (R Z4682 u50 50) u60 60) u124 124),Z6934⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7448,(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1471 u61 61),(R u117 Z2783 117),(R Z5725 u103 103)⟩,⟨(R u15 Z505 15),Z1818,(R Z3260 u111 111),Z6066⟩,⟨(R u15 Z722 15),(R Z2081 u103 103),Z3729,(R Z6614 u110 110)⟩,⟨Z1087,Z2454,(R Z5176 u62 62),(R Z7008 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7173,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u87 Z1175 87),(R u121 (R u117 Z2544 117) 121),(R (R (R Z5400 u26 26) u60 60) u124 124)⟩,⟨⟨Z277,Z7637,Z277,Z277⟩,(R u32 Z1554 32),(R Z2881 u64 64),(R (R Z5811 u60 60) u124 124)⟩,⟨(R u68 Z581 68),(R u68 Z1864 68),Z3376,Z6174⟩,⟨Z899,Z2230,Z3884,Z6831⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7228,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u121 Z1268 121),Z2693,(R (R (R (R Z5496 u50 50) u60 60) u91 91) u124 124)⟩,⟨⟨(R u68 Z361 68),(R Z7704 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 Z1620 32),Z2910,(R (R (R Z5850 u60 60) u62 62) u124 124)⟩,⟨(R u78 Z680 78),Z1963,Z3495,Z6310⟩,⟨(R u4 Z973 4),(R (R Z2292 u106 106) u124 124),(R (R (R Z4544 u60 60) u103 103) u124 124),Z6909⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z7369 u64 64),(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R Z1367 u25 25) u59 59),(R u117 Z2742 117),(R (R Z5661 u62 62) u103 103)⟩,⟨⟨(R u65 Z424 65),(R Z7836 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1763 u106 106),(R u121 (R u117 Z3149 117) 121),Z5998⟩,⟨(R u47 (R u15 Z709 15) 47),Z2052,Z3613,(R Z6478 u110 110)⟩,⟨(R u68 Z1015 68),(R u47 Z2409 47),(R (R (R Z4722 u60 60) u62 62) u124 124),Z6940⟩⟩,⟨⟨⟨(R u1 Z182 1),Z7456,(R u1 Z182 1),(R u1 Z182 1)⟩,Z1496,(R u117 Z2787 117),(R Z5731 u103 103)⟩,⟨(R Z543 u91 91),(R u4 Z1828 4),Z3293,Z6082⟩,⟨Z758,(R u121 Z2125 121),Z3797,Z6634⟩,⟨Z1098,(R u47 Z2459 47),(R (R Z5338 u26 26) u62 62),(R Z7030 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7184 u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z1179 87),(R Z2607 u122 122),(R (R (R Z5428 u60 60) u91 91) u124 124)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z7654,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R u32 Z1560 32),Z2893,(R (R Z5820 u60 60) u124 124)⟩,⟨(R u68 Z589 68),(R u117 Z1905 117),Z3384,(R Z6218 u110 110)⟩,⟨Z914,(R Z2238 u111 111),(R Z4128 u26 26),(R Z6877 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7264 u64 64),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u121 Z1280 121),(R Z2714 u124 124),(R (R (R (R Z5506 u60 60) u62 62) u91 91) u124 124)⟩,⟨⟨(R u68 Z371 68),(R Z7740 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u1 Z1663 1),(R u121 Z2938 121),(R (R (R Z5861 u50 50) u60 60) u124 124)⟩,⟨(R u78 Z686 78),Z1973,Z3527,Z6326⟩,⟨(R u4 Z984 4),(R (R Z2320 u41 41) u61 61),(R (R Z4612 u60 60) u124 124),Z6915⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z7422 u64 64),(R u68 Z162 68),(R u68 Z162 68)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u117 Z2748 117),(R Z5685 u62 62)⟩,⟨Z436,Z1787,(R (R Z3207 u110 110) u122 122),(R Z6014 u110 110)⟩,⟨(R u15 Z713 15),Z2070,Z3644,Z6538⟩,⟨(R u117 Z1056 117),(R u47 (R u15 Z2414 15) 47),(R Z5076 u26 26),(R Z6945 u64 64)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7467 u64 64),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1500,(R u53 Z2808 53),(R (R Z5739 u50 50) u103 103)⟩,⟨(R u4 Z548 4),(R u4 Z1836 4),(R (R Z3313 u96 96) u124 124),(R Z6100 u64 64)⟩,⟨(R u78 Z797 78),(R u42 Z2149 42),Z3826,(R Z6658 u110 110)⟩,⟨Z1116,Z2467,(R (R Z5364 u26 26) u103 103),Z7038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7193,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1197 32),Z2659,(R Z5477 u91 91)⟩,⟨⟨(R u4 Z340 4),(R Z7672 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2902,(R (R Z5826 u50 50) u62 62)⟩,⟨(R u15 Z615 15),Z1924,Z3420,Z6266⟩,⟨Z932,Z2242,(R (R Z4308 u26 26) u62 62),Z6886⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7286 u64 64),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1336 u122 122),(R Z2718 u124 124),(R (R Z5556 u60 60) u124 124)⟩,⟨⟨(R u68 Z378 68),(R Z7790 u64 64),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u65 Z1700 65),(R u121 Z2944 121),(R (R (R Z5872 u60 60) u62 62) u124 124)⟩,⟨(R u78 Z695 78),(R u47 Z1982 47),Z3575,(R Z6346 u64 64)⟩,⟨(R u68 Z999 68),(R Z2346 u110 110),(R Z4643 u62 62),Z6924⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7433 u64 64),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1446 u96 96) u124 124),(R u53 Z2757 53),(R (R (R Z5705 u60 60) u62 62) u124 124)⟩,⟨(R u78 Z478 78),(R Z1814 u103 103),(R (R (R Z3233 u59 59) u61 61) u64 64),Z6038⟩,⟨(R u15 Z717 15),(R Z2077 u103 103),Z3689,Z6578⟩,⟨(R u117 (R u87 Z1064 87) 117),(R u47 Z2418 47),(R (R Z5086 u26 26) u62 62),(R Z6981 u64 64)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z7478 u64 64),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u78 Z1534 78),(R u117 Z2834 117),(R (R (R (R Z5750 u60 60) u62 62) u103 103) u124 124)⟩,⟨(R u4 Z557 4),(R u68 Z1851 68),Z3337,Z6118⟩,⟨(R u65 Z840 65),(R u58 (R u42 Z2155 42) 58),Z3854,Z6682⟩,⟨Z1126,Z2498,(R (R (R Z5371 u26 26) u62 62) u103 103),(R Z7106 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7166 u64 64),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u87 Z1163 87),(R (R Z2503 u110 110) u111 111),(R (R (R Z5394 u26 26) u60 60) u124 124)⟩,⟨⟨(R Z254 u14 14),(R (R Z7563 u64 64) u110 110),(R Z254 u14 14),(R Z254 u14 14)⟩,(R u78 Z1546 78),Z2859,Z5801⟩,⟨(R u68 Z574 68),(R u68 Z1860 68),Z3357,Z6150⟩,⟨(R (R Z888 u26 26) u50 50),(R u47 Z2207 47),Z3880,(R Z6747 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7200,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u87 Z1212 87),Z2666,(R Z5490 u91 91)⟩,⟨⟨(R u4 Z351 4),(R Z7696 u64 64),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u32 Z1614 32),Z2907,(R Z5845 u62 62)⟩,⟨(R u78 Z635 78),Z1942,Z3489,Z6298⟩,⟨(R u87 Z956 87),(R (R Z2289 u106 106) u124 124),(R (R Z4503 u60 60) u124 124),Z6906⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7303 u110 110),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1346,(R u117 Z2738 117),(R (R Z5575 u50 50) u62 62)⟩,⟨⟨(R u1 Z398 1),(R Z7817 u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1760 u106 106),(R u121 (R u117 Z3136 117) 121),Z5978⟩,⟨(R u15 Z706 15),Z2033,Z3594,(R Z6434 u110 110)⟩,⟨(R u68 Z1010 68),(R u47 (R u15 Z2405 15) 47),(R (R Z4688 u50 50) u62 62),Z6935⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7449 u110 110),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R Z1473 u25 25) u61 61),(R u117 Z2784 117),(R (R Z5726 u50 50) u103 103)⟩,⟨(R u15 Z512 15),(R u4 Z1822 4),(R Z3261 u111 111),Z6070⟩,⟨(R u47 (R u15 Z723 15) 47),Z2082,Z3732,Z6622⟩,⟨Z1088,(R u47 Z2455 47),(R (R (R Z5180 u50 50) u60 60) u124 124),(R Z7015 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7179,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1176 87),(R u121 (R u117 Z2550 117) 121),(R (R Z5403 u26 26) u50 50)⟩,⟨⟨(R u15 Z290 15),(R Z7639 u110 110),(R u15 Z290 15),(R u15 Z290 15)⟩,(R u32 (R u15 Z1556 15) 32),(R Z2883 u64 64),(R (R (R Z5814 u60 60) u62 62) u124 124)⟩,⟨(R u68 Z583 68),Z1871,Z3378,Z6202⟩,⟨Z908,Z2235,Z3886,Z6848⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7234 u110 110),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u121 Z1270 121),Z2704,(R (R Z5501 u62 62) u91 91)⟩,⟨⟨(R u68 Z365 68),(R Z7726 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u32 Z1623 32),Z2911,(R (R Z5851 u60 60) u124 124)⟩,⟨(R u78 Z681 78),Z1966,Z3498,Z6314⟩,⟨(R u4 Z976 4),(R Z2293 u124 124),(R (R Z4548 u62 62) u103 103),Z6911⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7387 u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1394,(R u117 Z2744 117),Z5675⟩,⟨⟨(R u65 Z427 65),(R (R Z7839 u64 64) u110 110),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1764 u106 106),Z3199,Z6002⟩,⟨(R u15 Z710 15),Z2056,Z3614,Z6502⟩,⟨(R u68 Z1016 68),(R u47 (R u15 Z2410 15) 47),(R (R (R Z4724 u60 60) u62 62) u124 124),Z6941⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z7457 u110 110),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1497,(R u117 Z2788 117),(R (R (R Z5735 u60 60) u103 103) u124 124)⟩,⟨(R (R Z544 u79 79) u91 91),(R u4 Z1831 4),Z3298,(R Z6086 u110 110)⟩,⟨(R u32 (R u15 Z764 15) 32),(R u121 Z2126 121),Z3806,(R Z6638 u110 110)⟩,⟨Z1100,(R u47 Z2461 47),(R (R Z5352 u26 26) u103 103),(R (R Z7033 u64 64) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7187 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u87 Z1180 87),(R Z2608 u122 122),(R Z5430 u91 91)⟩,⟨⟨Z334,(R Z7656 u110 110),Z334,Z334⟩,(R u32 (R u15 Z1563 15) 32),Z2895,(R Z5821 u62 62)⟩,⟨(R u68 Z590 68),(R u117 Z1907 117),Z3412,Z6234⟩,⟨Z915,Z2239,(R Z4148 u103 103),(R (R Z6880 u64 64) u110 110)⟩⟩,⟨⟨⟨Z88,(R Z7271 u64 64),Z88,Z88⟩,Z1316,Z2715,(R (R Z5529 u60 60) u124 124)⟩,⟨⟨(R u68 Z372 68),(R Z7759 u110 110),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u65 Z1689 65),(R u121 Z2939 121),(R (R (R Z5866 u60 60) u62 62) u124 124)⟩,⟨(R u78 Z689 78),(R Z1974 u110 110),Z3531,Z6330⟩,⟨(R u4 Z986 4),(R (R Z2342 u110 110) u111 111),(R Z4616 u62 62),(R Z6916 u64 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7428,(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R u117 Z2751 117),(R (R Z5690 u60 60) u124 124)⟩,⟨Z440,Z1789,(R Z3208 u110 110),Z6022⟩,⟨(R u47 (R u15 Z714 15) 47),Z2071,Z3645,Z6546⟩,⟨(R u117 Z1058 117),(R u47 Z2415 47),(R (R Z5077 u26 26) u103 103),(R Z6958 u64 64)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7473 u64 64),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u32 Z1502 32),(R u53 Z2809 53),(R (R (R (R Z5740 u50 50) u60 60) u103 103) u124 124)⟩,⟨(R u4 Z551 4),(R u4 Z1837 4),(R (R Z3315 u96 96) u124 124),Z6102⟩,⟨(R u78 Z799 78),(R u42 Z2151 42),Z3827,Z6666⟩,⟨Z1119,Z2469,(R (R Z5366 u26 26) u103 103),Z7041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7194,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1200 32),Z2660,(R (R (R Z5478 u60 60) u91 91) u124 124)⟩,⟨⟨(R u4 Z341 4),(R Z7677 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 Z1608 32),Z2903,(R Z5830 u62 62)⟩,⟨(R u78 Z631 78),Z1928,Z3422,Z6270⟩,⟨(R Z938 u23 23),(R u42 Z2243 42),(R (R Z4364 u62 62) u91 91),(R Z6900 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7289 u64 64) u110 110),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1337 u122 122),(R u53 Z2721 53),(R (R Z5563 u60 60) u124 124)⟩,⟨⟨(R u68 Z379 68),(R Z7796 u64 64),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u65 Z1703 65),(R (R u121 Z2945 121) u122 122),Z5954⟩,⟨(R (R u78 Z700 78) u110 110),(R u47 Z1986 47),Z3581,Z6370⟩,⟨(R u68 Z1002 68),(R u42 Z2349 42),Z4672,Z6927⟩⟩,⟨⟨⟨(R u68 Z170 68),Z7438,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1447,(R u117 Z2780 117),(R Z5718 u103 103)⟩,⟨(R Z490 u106 106),Z1815,Z3244,Z6042⟩,⟨(R u47 (R u15 Z718 15) 47),(R Z2078 u103 103),Z3690,Z6602⟩,⟨(R u117 Z1067 117),(R u47 (R u15 Z2419 15) 47),(R (R (R Z5145 u60 60) u103 103) u124 124),(R Z6991 u64 64)⟩⟩,⟨⟨⟨Z228,(R Z7479 u110 110),Z228,Z228⟩,(R u78 Z1536 78),(R u117 (R u87 Z2836 87) 117),(R (R Z5752 u62 62) u103 103)⟩,⟨(R u4 Z560 4),(R u68 Z1853 68),Z3351,Z6130⟩,⟨(R u65 Z843 65),Z2189,Z3861,(R Z6686 u64 64)⟩,⟨Z1127,Z2499,(R (R Z5372 u26 26) u103 103),(R Z7117 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7169 u64 64) u110 110),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u87 Z1164 87),(R (R Z2504 u110 110) u111 111),(R (R Z5395 u26 26) u62 62)⟩,⟨⟨(R u78 Z263 78),(R Z7626 u64 64),(R u78 Z263 78),(R u78 Z263 78)⟩,(R Z1548 u96 96),Z2878,(R Z5802 u50 50)⟩,⟨(R u68 Z577 68),(R u68 Z1862 68),Z3373,(R Z6154 u110 110)⟩,⟨Z895,Z2219,Z3881,Z6785⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7201 u64 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1224,Z2672,(R (R Z5492 u62 62) u91 91)⟩,⟨⟨(R u4 Z352 4),Z7699,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u32 Z1617 32),Z2908,(R (R Z5847 u60 60) u124 124)⟩,⟨(R Z651 u79 79),Z1951,Z3491,Z6302⟩,⟨(R Z967 u91 91),(R Z2290 u106 106),(R Z4520 u103 103),Z6907⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z7306 u64 64),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1349,(R u117 Z2740 117),(R (R Z5581 u60 60) u124 124)⟩,⟨⟨(R u65 Z415 65),(R Z7822 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1761,(R u121 (R u117 Z3142 117) 121),Z5982⟩,⟨(R u15 Z707 15),Z2038,Z3595,Z6462⟩,⟨(R u68 Z1012 68),(R u47 Z2406 47),(R (R Z4700 u60 60) u124 124),Z6937⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7452 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1476,(R u117 Z2785 117),(R (R (R Z5729 u60 60) u103 103) u124 124)⟩,⟨Z517,(R u4 Z1825 4),(R Z3263 u111 111),Z6074⟩,⟨(R u47 (R u15 Z724 15) 47),(R u121 Z2121 121),Z3739,(R Z6626 u64 64)⟩,⟨Z1090,(R u47 Z2456 47),(R (R (R Z5190 u60 60) u62 62) u124 124),(R Z7021 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7180,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1177 87),(R u121 (R u117 Z2551 117) 121),(R (R (R (R Z5415 u26 26) u60 60) u62 62) u124 124)⟩,⟨⟨(R u15 Z296 15),(R Z7642 u64 64),(R u15 Z296 15),(R u15 Z296 15)⟩,(R u32 Z1557 32),(R Z2884 u64 64),(R Z5816 u62 62)⟩,⟨(R u68 Z586 68),(R u53 Z1879 53),Z3380,Z6206⟩,⟨Z911,(R Z2236 u111 111),(R Z3966 u62 62),(R Z6862 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7237 u64 64),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u121 Z1271 121),Z2705,(R (R Z5504 u62 62) u91 91)⟩,⟨⟨(R u68 Z366 68),(R (R Z7729 u64 64) u110 110),(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R u32 Z1628 32) u64 64),(R u121 Z2936 121),(R (R (R Z5854 u50 50) u60 60) u124 124)⟩,⟨(R u78 Z683 78),(R Z1971 u110 110),Z3500,Z6318⟩,⟨(R u4 Z978 4),(R (R Z2294 u106 106) u124 124),(R Z4552 u103 103),Z6912⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z7394 u64 64) u110 110),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1418 u26 26) u60 60),(R u117 Z2745 117),(R (R Z5677 u60 60) u124 124)⟩,⟨⟨(R u65 Z428 65),(R (R Z7845 u64 64) u110 110),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1771,(R (R Z3205 u110 110) u122 122),Z6006⟩,⟨(R u15 Z711 15),Z2067,Z3620,Z6514⟩,⟨(R u53 Z1032 53),(R u47 (R u15 Z2411 15) 47),(R (R Z4728 u60 60) u124 124),(R Z6942 u110 110)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7459,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1498,(R u117 Z2789 117),(R (R Z5736 u62 62) u103 103)⟩,⟨(R (R Z545 u79 79) u91 91),(R u4 Z1833 4),Z3304,Z6094⟩,⟨(R u32 (R u15 Z766 15) 32),(R u121 Z2128 121),Z3809,Z6646⟩,⟨Z1113,(R u47 Z2463 47),(R Z5356 u26 26),(R Z7036 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7190,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1181 87),(R Z2611 u122 122),(R (R (R Z5451 u60 60) u91 91) u124 124)⟩,⟨⟨(R u4 Z335 4),(R Z7659 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1566,Z2899,Z5822⟩,⟨(R u68 Z592 68),(R u117 Z1914 117),Z3413,Z6246⟩,⟨Z917,(R Z2240 u111 111),(R Z4184 u62 62),Z6884⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7277 u64 64),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1326,(R Z2716 u124 124),(R Z5530 u62 62)⟩,⟨⟨(R u68 Z373 68),(R Z7786 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u65 Z1692 65),(R u121 Z2942 121),(R (R (R Z5869 u60 60) u62 62) u124 124)⟩,⟨(R u78 Z690 78),(R Z1975 u110 110),Z3546,(R Z6334 u110 110)⟩,⟨(R u4 Z987 4),(R (R Z2344 u110 110) u111 111),Z4620,Z6917⟩⟩,⟨⟨⟨(R u68 Z165 68),Z7429,(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R Z1444 u91 91) u124 124),(R u117 Z2752 117),(R Z5691 u62 62)⟩,⟨(R (R Z461 u14 14) u26 26),Z1805,(R (R Z3209 u110 110) u122 122),Z6030⟩,⟨(R u47 (R u15 Z715 15) 47),Z2073,Z3649,(R Z6554 u110 110)⟩,⟨(R u117 Z1059 117),(R u47 (R u15 Z2416 15) 47),(R Z5080 u26 26),Z6964⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7474,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1531,(R u53 Z2817 53),(R (R (R Z5741 u50 50) u62 62) u103 103)⟩,⟨(R u4 Z554 4),(R u4 Z1838 4),(R (R Z3316 u96 96) u124 124),Z6106⟩,⟨(R (R Z809 u79 79) u96 96),(R u58 (R u42 Z2153 42) 58),Z3829,(R Z6670 u64 64)⟩,⟨Z1124,Z2472,(R (R Z5369 u26 26) u103 103),(R Z7052 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7196,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1202 32),Z2661,(R (R Z5479 u62 62) u91 91)⟩,⟨⟨(R u4 Z345 4),(R Z7678 u110 110),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u32 Z1609 32),Z2904,(R (R Z5832 u60 60) u124 124)⟩,⟨(R u78 Z632 78),Z1935,Z3424,Z6274⟩,⟨(R Z940 u23 23),(R Z2267 u60 60),(R Z4380 u103 103),Z6901⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7292 u64 64),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1338 u122 122),(R u53 Z2725 53),(R Z5564 u62 62)⟩,⟨⟨Z387,(R Z7807 u64 64),Z387,Z387⟩,Z1712,(R u121 Z3036 121),Z5962⟩,⟨(R (R u78 Z701 78) u110 110),(R u47 Z1995 47),Z3589,(R Z6386 u110 110)⟩,⟨(R u68 Z1004 68),(R u42 Z2353 42),(R Z4674 u50 50),(R Z6928 u110 110)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7440 u110 110),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1450,(R u117 Z2781 117),(R (R (R Z5722 u60 60) u103 103) u124 124)⟩,⟨Z493,(R Z1816 u103 103),(R Z3258 u111 111),Z6050⟩,⟨(R u47 (R u15 Z720 15) 47),(R Z2079 u103 103),Z3691,Z6606⟩,⟨(R u117 Z1069 117),(R u47 (R u15 Z2420 15) 47),(R Z5170 u62 62),(R Z7000 u64 64)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z7482 u64 64),(R Z249 u14 14),(R Z249 u14 14)⟩,(R u78 Z1543 78),(R u117 Z2843 117),(R (R Z5793 u60 60) u124 124)⟩,⟨(R u4 Z561 4),(R u68 Z1854 68),Z3352,Z6138⟩,⟨Z859,(R u47 Z2194 47),Z3866,(R Z6694 u110 110)⟩,⟨(R u87 Z1157 87),Z2500,(R Z5386 u26 26),(R Z7151 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14510 ok14510)
