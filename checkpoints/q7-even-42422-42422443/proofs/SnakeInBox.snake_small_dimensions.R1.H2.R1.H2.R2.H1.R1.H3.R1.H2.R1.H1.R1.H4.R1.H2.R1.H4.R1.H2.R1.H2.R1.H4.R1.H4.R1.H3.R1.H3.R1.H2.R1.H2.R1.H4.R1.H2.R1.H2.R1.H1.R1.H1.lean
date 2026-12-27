import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s36301 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195229) (lf 8560117997202043240474) (lf 90117)) (node (lf 8486285992611741450374) (lf 1135032458745249797) (lf 1153049061915164752) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 138546787516502) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554371768524) (lf 6936651389728249266190) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1384581) (lf 12079955973) (lf 8560172043696106668064) (lf 1384581)) (node (lf 8781505959783715651750) (lf 1135009369000722476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 124807857881108) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 8191237152325639897102) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 119858847760389) (lf 855785096081768496) (lf 11879456909)) (node (lf 8120639529) (lf 9150611976940543574062) (lf 8120639529) (lf 8120639529)) (node (lf 8523604059) (lf 124807321944120) (lf 8523604059) (lf 8523604059)) (node (lf 1720444884832075870) (lf 972878680487821332) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12617728140) (lf 113258758062158) (lf 1153043562746331192) (lf 12617728140)) (node (lf 13758963909) (lf 8486430117691059191866) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 7674566187574735667212) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 8191147084731138834454) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204357) (lf 3506535) (lf 8560262112390119358490) (lf 1204357)) (node (lf 11879653541) (lf 1144040757645852677) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784587) (lf 9298194966416557129828) (lf 52232238784587) (lf 52232238784587)) (node (lf 16040714415) (lf 8191048001141289992206) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 125353251864620) (lf 1044923081460252704) (lf 10403029131)) (node (lf 11879694504) (lf 136347495612460) (lf 11879694504) (lf 11879694504)) (node (lf 52232775720983) (lf 1022413882771505178) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466033208) (lf 1153043559927758862) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 945853788618670227) (lf 138550545784956) (lf 972881984928546864) (lf 945853788618670227)) (node (lf 11585104749883086422042) (lf 1135009372759359546) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248755921) (lf 1022435875957178438) (lf 17248755921) (lf 17248755921)) (node (lf 17249050873) (lf 140750776483860) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 1144027563506122757) (lf 1153040264479834172) (lf 1318945)) (node (lf 8486430125394151096454) (lf 1035930176393625658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 792710506405560332) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309881) (lf 936853186164686870) (lf 3309881) (lf 3309881)))) (node (node (node (lf 303109) (lf 3424627) (lf 1153012774809681952) (lf 303109)) (node (lf 12550791339) (lf 1144050653854679160) (lf 12550791339) (lf 12550791339)) (node (lf 122609439694991) (lf 1022405085738827788) (lf 122609439694991) (lf 122609439694991)) (node (lf 811091) (lf 8560027918612425900046) (lf 811091) (lf 811091))) (node (node (lf 918813498284261508) (lf 98967724531758) (lf 1153024869706203172) (lf 918813498284261508)) (node (lf 12550824083) (lf 136347495825452) (lf 12550824083) (lf 12550824083)) (node (lf 1777865) (lf 124805307924512) (lf 1777865) (lf 1777865)) (node (lf 9445854497302812360920) (lf 140747823333396) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3825410069) (lf 1035930177937129530) (lf 1153040263674527792) (lf 3825410069)) (node (lf 16980091067) (lf 1144027567130394702) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 5534662810227242549260) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 7231817313704694988822) (lf 3293449) (lf 3293449))) (node (node (lf 55528357437477) (lf 136348502523990) (lf 140752388079710) (lf 55528357437477)) (node (lf 14027399367) (lf 1035940071998275660) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 8191246158425383026700) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 1153040261929697302) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335879) (lf 3359103) (lf 1153022670414479392) (lf 335879)) (node (lf 25841409253391) (lf 112162266251308) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 1022425976594284558) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056518695862450) (lf 7674674275065304383502) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 95666572230702) (lf 8560118003799113007142) (lf 1187857)) (node (lf 16577454265) (lf 1144013273076580398) (lf 16577454265) (lf 16577454265)) (node (lf 1126021967331868874) (lf 140754334040102) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329235005) (lf 792724797103849492) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 1026932871938015237) (lf 104465953423416) (lf 12550627475)) (node (lf 1597507) (lf 1135032462503542884) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 999876089398591500) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326229) (lf 8191075027137100775446) (lf 3326229) (lf 3326229))) (node (node (lf 25841275035683) (lf 1117012563281772634) (lf 8191327255104513048646) (lf 25841275035683)) (node (lf 13758980291) (lf 1035941171509903438) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 738668406630416398) (lf 1663147) (lf 1663147)) (node (lf 3342673) (lf 6493992588950267789338) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 90119) (lf 3318163) (lf 936853186433122330) (lf 90119)) (node (lf 3825541159) (lf 1144039658134208517) (lf 1153049062452035672) (lf 3825541159)) (node (lf 114912724082829) (lf 1144052852273938518) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 7674521152677973508110) (lf 7584211023) (lf 7584211023))) (node (node (lf 1646737) (lf 102263507337260) (lf 891800693324169248) (lf 1646737)) (node (lf 1450033) (lf 1117004865827602476) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 127558583386132) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 8191246159524894654478) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 125356406268004) (lf 855787295105056816) (lf 14027202705)) (node (lf 12416622745) (lf 9150620984139798331438) (lf 12416622745) (lf 12416622745)) (node (lf 8523604047) (lf 1130531062167699512) (lf 8523604047) (lf 8523604047)) (node (lf 141304358953151) (lf 936852081955274772) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6375612443) (lf 1026933973664432206) (lf 882808887232200764) (lf 6375612443)) (node (lf 1630279) (lf 1035930175722405946) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 8560009903114404757516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 7674674279463350894614) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335431) (lf 3391851) (lf 1153049058291286042) (lf 1335431)) (node (lf 15637815465) (lf 136348502524016) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784527) (lf 9298276031209849946212) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992432) (lf 6493974567954688507918) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 8926396460) (lf 1153049058693939232) (lf 11476787339)) (node (lf 1466419) (lf 119854284357676) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1022431474957811738) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956299961) (lf 792716001010696212) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1237015) (lf 139650057429118) (lf 140750240481328) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1026932877306921036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752388292816) (lf 140752723689542) (lf 140752388292816) (lf 140752388292816)) (node (lf 3227907) (lf 140751447654420) (lf 3227907) (lf 3227907))) (node (node (lf 1319057) (lf 119852807929863) (lf 1153043563014766652) (lf 1319057)) (node (lf 1646665) (lf 1116994970223247418) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 855785093665849356) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473723) (lf 1153029266813255702) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3424633) (lf 7674638256163890004000) (lf 1613957)) (node (lf 33538393350181) (lf 98967723819052) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 124807321583628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 8191102044336818536462) (lf 2023669) (lf 2023669))) (node (node (lf 5301723147) (lf 927837185984806917) (lf 7969930278730879074340) (lf 5301723147)) (node (lf 103916265447589) (lf 1144050653250650156) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885001) (lf 140752723378208) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 104464342319124) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5973155865) (lf 1116994970222804997) (lf 8560289146082511536176) (lf 5973155865)) (node (lf 17114325179) (lf 136351522422870) (lf 17114325179) (lf 17114325179)) (node (lf 107598382910851810972958756) (lf 7305550241306580729868) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244301) (lf 8559982887014198624278) (lf 3244301) (lf 3244301))) (node (node (lf 10773348923200854310916) (lf 138547525812310) (lf 8560181070686570725444) (lf 10773348923200854310916)) (node (lf 14564270277) (lf 9372062994310682837068) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 8191291194421656813580) (lf 1958125) (lf 1958125)) (node (lf 3375437) (lf 8560289131788860375062) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335889) (lf 3473791) (lf 8560136014899087638560) (lf 335889)) (node (lf 11142328842871013457934) (lf 125356405981228) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 101553901283135817486237712) (lf 1044959917650018318) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 855787292823355406) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957263) (lf 1144009971924451374) (lf 1044939578295517222) (lf 5435957263)) (node (lf 12819259543) (lf 8486430111093989425198) (lf 12819259543) (lf 12819259543)) (node (lf 9224371956382669815962) (lf 1022425978875985968) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675216444) (lf 104465416192020) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698373275) (lf 112159112429644) (lf 7674728341350577111096) (lf 14698373275)) (node (lf 14161584323) (lf 1135033562015170662) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 6051207673089068548108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359007) (lf 8560027923010472411158) (lf 3359007) (lf 3359007))) (node (node (lf 10846892702916925472774) (lf 1135026961187028999) (lf 140750776664134) (lf 10846892702916925472774)) (node (lf 14698537163) (lf 1135020364117442638) (lf 14698537163) (lf 14698537163)) (node (lf 8389533805) (lf 882783596853755918) (lf 8389533805) (lf 8389533805)) (node (lf 3490135) (lf 8560036932408750424090) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 140750240301082) (lf 155659)) (node (lf 7046766629) (lf 126452763590758) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 1035947768579670106) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 1153003977508569102) (lf 8523735119) (lf 8523735119))) (node (node (lf 7379454317793767374980) (lf 113258757996588) (lf 7969930276531855818784) (lf 7379454317793767374980)) (node (lf 3288719377) (lf 1035941170838618156) (lf 3288719377) (lf 3288719377)) (node (lf 134154915823812) (lf 1022401787874983958) (lf 134154915823812) (lf 134154915823812)) (node (lf 2040055) (lf 8191291195521168441358) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 12080685168) (lf 7969840213335401267248) (lf 1812111379)) (node (lf 136901614280873) (lf 918836590645182522) (lf 136901614280873) (lf 136901614280873)) (node (lf 140202699612367) (lf 1022425979681292348) (lf 140202699612367) (lf 140202699612367)) (node (lf 140203773386943) (lf 114361960628244) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812127759) (lf 1035941173053407310) (lf 8560181066288524214332) (lf 1812127759)) (node (lf 56630151012419) (lf 8486484160886587736122) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500754985) (lf 8191093036038052151308) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 855787293360226326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3375473) (lf 7674584212968361459744) (lf 1597579)) (node (lf 3020251171) (lf 138547525812336) (lf 3020251171) (lf 3020251171)) (node (lf 100949364644900102929465358) (lf 9298276032309361573990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312604388730732592) (lf 7231844330904412749838) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7453250302387237781643) (lf 136348368306220) (lf 7674638258362913259556) (lf 7453250302387237781643)) (node (lf 1482931) (lf 125351842578476) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215052822) (lf 1022408385615937568) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283577) (lf 972859988789870612) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893331) (lf 102263507566650) (lf 7674737344151785357360) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 1144026467618766924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140751985574048) (lf 1044959922079203408) (lf 140751985574048) (lf 140751985574048)) (node (lf 3482023) (lf 127550328897556) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 125351037157383) (lf 972891881472720976) (lf 2886000675)) (node (lf 7047028807) (lf 8043708269816829296716) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 855787292689137676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375425) (lf 8560181045397803286550) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3219847) (lf 1153018272367902752) (lf 319495)) (node (lf 90671650296583557193433100) (lf 981880382318559276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781650092566125265038) (lf 124804099375118) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023651) (lf 7305703364793423233038) (lf 2023651) (lf 2023651))) (node (node (lf 113809185431691) (lf 981880385204600878) (lf 140748494962724) (lf 113809185431691)) (node (lf 1098981675520925874) (lf 927840490962403374) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398212635) (lf 1044959919126413348) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007707) (lf 87967104499732) (lf 1007707) (lf 1007707))) (node (node (lf 12416458905) (lf 1135009369605242938) (lf 7674692312553558081592) (lf 12416458905)) (node (lf 4094107697) (lf 1035947773143072858) (lf 4094107697) (lf 4094107697)) (node (lf 134705812644037) (lf 1152999579327774732) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162383) (lf 6789122477532624715798) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436579) (lf 1026940568519524357) (lf 140750642446404) (lf 125906229436579)) (node (lf 15638143177) (lf 1117005965339312206) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 1153040261258608652) (lf 1941675) (lf 1941675)) (node (lf 3408207) (lf 855771900465643546) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598057) (lf 113258757996549) (lf 972881983854805024) (lf 598057)) (node (lf 97318524510351) (lf 138550545711148) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 124804904730644) (lf 14027448525) (lf 14027448525)) (node (lf 16712114357) (lf 891817189354029070) (lf 16712114357) (lf 16712114357))) (node (node (lf 3288604689) (lf 112162266251271) (lf 8560226090190170095654) (lf 3288604689)) (node (lf 16577257623) (lf 95665028513838) (lf 16577257623) (lf 16577257623)) (node (lf 1567320846287716428) (lf 1022439173015715888) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1153060609606975724) (lf 972874282441244692) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805797005) (lf 1117004866834595916) (lf 936849883737489464) (lf 10805797005)) (node (lf 1613893) (lf 139650057355376) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 8191029985643268849676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178789) (lf 8560036930209727168534) (lf 3178789) (lf 3178789))) (node (node (lf 10847144907794593103878) (lf 1035953265466703877) (lf 8191327260602071187536) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 1135026961187029078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 1044913185855012878) (lf 7315693645) (lf 7315693645)) (node (lf 3277145) (lf 7674638252865355120666) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 7969930273233320935450) (lf 548883)) (node (lf 11342766245) (lf 1135033558256893957) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697804) (lf 9372063002007264231514) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911055) (lf 855768601125404686) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 119852807585797) (lf 1153035864554209312) (lf 2885787659)) (node (lf 62125695672337) (lf 1144027563506122796) (lf 62125695672337) (lf 62125695672337)) (node (lf 16376283332) (lf 1022431474689376278) (lf 16376283332) (lf 16376283332)) (node (lf 2039929) (lf 1153040261392826382) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 136351522529400) (lf 1153024870511509552) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 1026922981702271034) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14967054497) (lf 1044959920737026108) (lf 14967054497) (lf 14967054497)) (node (lf 9445881521099197104318) (lf 936857579513495572) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1288081172622163990) (lf 1117005966212005966) (lf 8560226102284798001212) (lf 1288081172622163990)) (node (lf 98531217821732469624815622) (lf 8486529196882861523002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 6936768482219049484300) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522863) (lf 8191201127926667378710) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 6494001599448057430048) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 1135043454465704056) (lf 3154468875) (lf 3154468875)) (node (lf 131405666967751) (lf 1144052852273938544) (lf 131405666967751) (lf 131405666967751)) (node (lf 958515) (lf 720654011879129102) (lf 958515) (lf 958515))) (node (node (lf 9887797121270329483268) (lf 138547391594540) (lf 1153018272636338212) (lf 9887797121270329483268)) (node (lf 1532083) (lf 126451354222636) (lf 1532083) (lf 1532083)) (node (lf 66526426882073) (lf 124807321747488) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185305) (lf 720660604922314772) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214797335) (lf 1026922978548154426) (lf 936845485690978352) (lf 2214797335)) (node (lf 68723570860077) (lf 1035941176073306190) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 140752723886174) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 140753058463764) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 8926396502) (lf 1044953873557291096) (lf 12013854883)) (node (lf 5973352521) (lf 8412697194487219961932) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 1044939576550686732) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 8191291199919214952470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3441021) (lf 7969822190140798730272) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1116988373152940076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434573) (lf 1022407284896333838) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056371) (lf 8191147080333092323342) (lf 2056371) (lf 2056371))) (node (node (lf 927820697673220230) (lf 1026916381612605486) (lf 6936768496512700645414) (lf 927820697673220230)) (node (lf 12819308723) (lf 1035926882019491886) (lf 12819308723) (lf 12819308723)) (node (lf 104576584816600607743361050) (lf 1022425978204897318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 882795691481792532) (lf 2056411) (lf 2056411))) (node (node (lf 3959644179) (lf 927853682350473292) (lf 882809992917844024) (lf 3959644179)) (node (lf 175925887434800) (lf 1144034164200161370) (lf 175925887434800) (lf 175925887434800)) (node (lf 9003074085041039229124) (lf 792710503452540940) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 7305631311597431685142) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 1035947770123173978) (lf 936857580318883910) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 981897975981359182) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 1153049057351761932) (lf 1958059) (lf 1958059)) (node (lf 3178833) (lf 720660608948895770) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384583) (lf 126452897726469) (lf 140750240350240) (lf 1384583)) (node (lf 131404458762415) (lf 1026922976333217836) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432081) (lf 124806381305876) (lf 14027432081) (lf 14027432081)) (node (lf 2007269) (lf 999903580411117582) (lf 2007269) (lf 2007269))) (node (node (lf 10805715087) (lf 12080300037) (lf 1044926379995136038) (lf 10805715087)) (node (lf 1107986675349635222) (lf 981880383795314734) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451415) (lf 140752723509296) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 140749299908628) (lf 2089087) (lf 2089087))) (node (node (lf 103364831690892) (lf 1144026463994478597) (lf 8191327247407931654200) (lf 103364831690892)) (node (lf 11953940561512800755716) (lf 8486421110491804434490) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266394278) (lf 6051252709085342334988) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 7305703369191469744150) (lf 3162407) (lf 3162407))) (node (node (lf 11745419427) (lf 125353386180708) (lf 1044949469739319376) (lf 11745419427)) (node (lf 51132458688525) (lf 126451354222678) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 6051207674188580175886) (lf 7315497005) (lf 7315497005)) (node (lf 3391835) (lf 8560081968405024210970) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 1153022670011826202) (lf 155653)) (node (lf 1384489) (lf 1135032459349426276) (lf 999917870841036888) (lf 1384489)) (node (lf 51132458639373) (lf 139646433362006) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 855766402102116366) (lf 1957999) (lf 1957999))) (node (node (lf 1646725) (lf 12080685100) (lf 1153029267484344352) (lf 1646725)) (node (lf 8781442908838841073806) (lf 1144016568389681196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1794259) (lf 124808529051668) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 1153029266276384782) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 119858848112730) (lf 8191183127821809025072) (lf 14026940557)) (node (lf 8120639513) (lf 9298185929530488422446) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418639) (lf 1022431476971077688) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529118) (lf 1044936275599491092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12617777292) (lf 981897977390645326) (lf 1153049060304551992) (lf 12617777292)) (node (lf 15369576645) (lf 927843785336537146) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243941) (lf 7969714092754625363980) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260715) (lf 8560081966206000955414) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597573) (lf 3309929) (lf 1153040262198132762) (lf 1597573)) (node (lf 12416524453) (lf 1144040758250029158) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139599) (lf 1117018059967430756) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129722695729) (lf 1153006176531857422) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476770955) (lf 125353386082348) (lf 140748226527264) (lf 11476770955)) (node (lf 11879694480) (lf 138546787303468) (lf 11879694480) (lf 11879694480)) (node (lf 48934106488855) (lf 1022418280818081818) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543862660726840) (lf 1153049057485979662) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1243006692703223812) (lf 138550545711111) (lf 104465416552496) (lf 1243006692703223812)) (node (lf 105016045559963) (lf 1144016572014116922) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564335777) (lf 999907975571947590) (lf 14564335777) (lf 14564335777)) (node (lf 141304291885304) (lf 972891874627551252) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 270361) (lf 1144027563976278094) (lf 999902477678247996) (lf 270361)) (node (lf 1035937878814244998) (lf 9150620990736868098106) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 8191147079233580695564) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326265) (lf 999903580947988502) (lf 3326265) (lf 3326265)))) (node (node (node (lf 565253) (lf 3252619) (lf 6789194540624220913696) (lf 565253)) (node (lf 11745452171) (lf 1144052852273938437) (lf 11745452171) (lf 11745452171)) (node (lf 131406606491847) (lf 1022408384273760268) (lf 131406606491847) (lf 131406606491847)) (node (lf 811059) (lf 1153011674090078222) (lf 811059) (lf 811059))) (node (node (lf 1171471) (lf 98967724548142) (lf 936853187104210980) (lf 1171471)) (node (lf 103916265447603) (lf 138546787516460) (lf 103916265447603) (lf 103916265447603)) (node (lf 2040025) (lf 1022439171941974048) (lf 2040025) (lf 2040025)) (node (lf 9445854497302812360888) (lf 738678302235164692) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5972893717) (lf 102262098051077) (lf 999895880608481328) (lf 5972893717)) (node (lf 16980091061) (lf 119858847760470) (lf 16980091061) (lf 16980091061)) (node (lf 57731139018789) (lf 5903597691702104670220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 7305604289999667413014) (lf 3326217) (lf 3326217))) (node (node (lf 10773096719422698307588) (lf 138546787303429) (lf 140753059168360) (lf 10773096719422698307588)) (node (lf 14564270279) (lf 1117004865827897420) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 8560181039900245147660) (lf 811051) (lf 811051)) (node (lf 3162439) (lf 999881586957320214) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335877) (lf 3383707) (lf 855787294031314976) (lf 335877)) (node (lf 11142049619144025096206) (lf 113261777895468) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 62127843418129) (lf 1022431474152505358) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 8191183109130111352846) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 1116988374025961518) (lf 1153022670817132582) (lf 1140973581)) (node (lf 12416508055) (lf 8486340039101441851438) (lf 12416508055) (lf 12416508055)) (node (lf 1126021967331868826) (lf 1022418282294476848) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68726792364093) (lf 1044926379994693652) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 1026932874152804428) (lf 999903583229689912) (lf 14698111123)) (node (lf 4765294659) (lf 1144039661758300260) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1044912086343385100) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 8560009908611962896406) (lf 3162391) (lf 3162391))) (node (node (lf 56627600613411) (lf 1117012563415990362) (lf 8560262136579375169606) (lf 56627600613411)) (node (lf 14698520779) (lf 9298194954321929224270) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 747675606019375118) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408215) (lf 8560027925209495666714) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 972881983452151834) (lf 155655)) (node (lf 7046766631) (lf 1144039658604183652) (lf 140752387293276) (lf 7046766631)) (node (lf 112713566560397) (lf 8486529214475047567450) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 675618015605342222) (lf 7584210991) (lf 7584210991))) (node (node (lf 1384601) (lf 102263641554988) (lf 8191246169420499304480) (lf 1384601)) (node (lf 3288719405) (lf 1144026463994478636) (lf 3288719405) (lf 3288719405)) (node (lf 14698569875) (lf 138004279394324) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 8560181040999756775438) (lf 7986798679) (lf 7986798679))) (node (node (lf 7674638256168252850316) (lf 126455917625349) (lf 7231970450385677025328) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 1116988373153480750) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 140752723574840) (lf 14967070927) (lf 14967070927)) (node (lf 141304358887647) (lf 1044938474622779412) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214780943) (lf 1026933973798649934) (lf 1153029269363392572) (lf 2214780943)) (node (lf 56630151028807) (lf 102262098280506) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 1153009474932572172) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457325) (lf 8191183113528157863958) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3457387) (lf 6125057710773940551712) (lf 1597575)) (node (lf 15637881001) (lf 138546787516421) (lf 15637881001) (lf 15637881001)) (node (lf 52232104534031) (lf 1117019159479058534) (lf 52232104534031) (lf 52232104534031)) (node (lf 111225344864161882050265136) (lf 6789122473134578204686) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624270987) (lf 7516553223) (lf 6789194542823244169252) (lf 13624270987)) (node (lf 3959840803) (lf 1117012562409111596) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 1044959918455324698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456473) (lf 828744798566531092) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838675991) (lf 918836587491065914) (lf 7674728336952530599984) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 112162266546252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122060287901856) (lf 1022435876628267088) (lf 122060287901856) (lf 122060287901856)) (node (lf 3326211) (lf 999917870841004052) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 119855827861590) (lf 1153049060572987452) (lf 1335331)) (node (lf 4899528773) (lf 1135009369001164858) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129425608) (lf 7674674273965792755724) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506491) (lf 7674737329858134196246) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7969786161343779700768) (lf 1105927)) (node (lf 26941055082509) (lf 918829986595848236) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 1022425976460066828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007267) (lf 1153012773601722382) (lf 2007267) (lf 2007267))) (node (node (lf 5301985295) (lf 927837189810274350) (lf 8191291207615796346916) (lf 5301985295)) (node (lf 134702591025317) (lf 1144052852273938476) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711884953) (lf 140754333990944) (lf 16711884953) (lf 16711884953)) (node (lf 9445854496202495295672) (lf 891800691847462932) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10805780631) (lf 1116994971095728186) (lf 1153043562209460272) (lf 10805780631)) (node (lf 140200551866543) (lf 138550545711190) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 7674485122781442850828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 1153006177068728342) (lf 3260685) (lf 3260685))) (node (node (lf 10773348923201055662084) (lf 139646433148933) (lf 8191291225207982391364) (lf 10773348923201055662084)) (node (lf 15638012101) (lf 9372081008709192351820) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 8560226075896518934540) (lf 1941731) (lf 1941731)) (node (lf 3457357) (lf 1153043560464629782) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598033) (lf 3506559) (lf 1153024869437767712) (lf 598033)) (node (lf 11142328842871013425166) (lf 126455917625388) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12396716465226540220432) (lf 140752723230734) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980582645) (lf 8191201123528620867598) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214731789) (lf 102266662068282) (lf 140750240399398) (lf 2214731789)) (node (lf 12819161239) (lf 927837188266770478) (lf 12819161239) (lf 12819161239)) (node (lf 68725718605901) (lf 1022431476434206768) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050138345532) (lf 882802288551657492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 120409073868947) (lf 112159246647372) (lf 8560172056890246201400) (lf 120409073868947)) (node (lf 13624729795) (lf 1144040761269928038) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 6493929530858903093260) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408159) (lf 1153011674626949142) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 1135026961925505114) (lf 8560289158177139441734) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 1144027563506401358) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 891790796242714638) (lf 7584194637) (lf 7584194637)) (node (lf 3178841) (lf 6789194537325686030362) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 7674737332057157451802) (lf 286731)) (node (lf 3825606697) (lf 126451354222599) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 1117012562409291866) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 5903651735997144842254) (lf 8523735087) (lf 8523735087))) (node (node (lf 1138699) (lf 5771722757) (lf 936836689597956128) (lf 1138699)) (node (lf 7583703087) (lf 113257214492716) (lf 7583703087) (lf 7583703087)) (node (lf 14497235140) (lf 1022405086409916438) (lf 14497235140) (lf 14497235140)) (node (lf 17114783975) (lf 8560226076996030562318) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 12080513031) (lf 846773493143404592) (lf 1812127763)) (node (lf 136901614280857) (lf 927843789899939898) (lf 136901614280857) (lf 136901614280857)) (node (lf 139652943790286) (lf 1022431477239513148) (lf 139652943790286) (lf 139652943790286)) (node (lf 9445881521099734106334) (lf 118760007204884) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6375563287) (lf 113258624057422) (lf 1153030368875036732) (lf 6375563287)) (node (lf 56630687883331) (lf 981886980865081402) (lf 56630687883331) (lf 56630687883331)) (node (lf 66528037642341) (lf 8560027917512914272268) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408175) (lf 7305757412386998288406) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3408241) (lf 7969732118148251156512) (lf 1335443)) (node (lf 3959791659) (lf 139646903238768) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929432590) (lf 9372063008604333998182) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974965) (lf 7305631307199385174030) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 136347495268359) (lf 792723700545093668) (lf 1155085)) (node (lf 12550840499) (lf 1117018059967332396) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1022413883174158368) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238745) (lf 999881586956746772) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83573018345606) (lf 102263641784378) (lf 8191246178216592326704) (lf 83573018345606)) (node (lf 1548349) (lf 113261777961038) (lf 1548349) (lf 1548349)) (node (lf 1859683) (lf 140752723771472) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 17180622868) (lf 3514795) (lf 3514795))) (node (node (lf 3422871587) (lf 125353386082390) (lf 999913479236993104) (lf 3422871587)) (node (lf 5436416069) (lf 8486430127586663841868) (lf 5436416069) (lf 5436416069)) (node (lf 1117020816129196200) (lf 8191201122429109239820) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408193) (lf 1153030366324899862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3375485) (lf 855785095008026656) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1026916379263352876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092016033906830) (lf 1022399588314824718) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023635) (lf 7674638246268285353998) (lf 2023635) (lf 2023635))) (node (node (lf 113811198713999) (lf 981880385338818606) (lf 1153043561404153892) (lf 113811198713999)) (node (lf 1098979476296319140) (lf 98967724146734) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608357357961290) (lf 140754334023716) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 999887084514967572) (lf 1007675) (lf 1007675))) (node (node (lf 14563942553) (lf 1135009369739460666) (lf 8191201146618365050936) (lf 14563942553)) (node (lf 4094107681) (lf 119858847940698) (lf 4094107681) (lf 4094107681)) (node (lf 134705812644005) (lf 675616911396077580) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211535) (lf 6936696430122569564182) (lf 3211535) (lf 3211535))) (node (node (lf 125906229469349) (lf 1026940570734198874) (lf 1153043563551637572) (lf 125906229469349)) (node (lf 1663051) (lf 1135020364117229646) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 140746884349964) (lf 1958115) (lf 1958115)) (node (lf 3440975) (lf 7231844337501482516506) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869320014184452) (lf 9060401157) (lf 104464342810656) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 139650057355308) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448521) (lf 124805307432980) (lf 14027448521) (lf 14027448521)) (node (lf 16980549861) (lf 936853185627815950) (lf 16980549861) (lf 16980549861))) (node (node (lf 5436088337) (lf 112162266734668) (lf 1153035864956862502) (lf 5436088337)) (node (lf 855785096216887446) (lf 1116988373153267758) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 191323345494092) (lf 1044959919931719728) (lf 191323345494092) (lf 191323345494092)) (node (lf 1153060609606975676) (lf 96763197653012) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684894363) (lf 1135019264605519877) (lf 8191291218610912624696) (lf 12684894363)) (node (lf 55530505183301) (lf 1135043457619820664) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 8559964867118130970636) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 1153012774138593302) (lf 3195173) (lf 3195173))) (node (node (lf 11745435815) (lf 125351842578437) (lf 8560262142076933308496) (lf 11745435815)) (node (lf 1679437) (lf 1144034160575987798) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 140747017977870) (lf 7315693613) (lf 7315693613)) (node (lf 3293529) (lf 7969786158045244817434) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 8191291202118238208026) (lf 548899)) (node (lf 11879653543) (lf 1135033558861054054) (lf 11879653543) (lf 11879653543)) (node (lf 1062962225558880396) (lf 9372081016405773746266) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 7231817309306648477710) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 119855693643820) (lf 8560262115688654241824) (lf 5033271307)) (node (lf 7583703081) (lf 119852807929900) (lf 7583703081) (lf 7583703081)) (node (lf 16376332484) (lf 1044959918186889238) (lf 16376332484) (lf 16376332484)) (node (lf 66527500640313) (lf 999877188910809102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 136351522422791) (lf 882809992380973104) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 1035930180957028410) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17248805073) (lf 140754334220348) (lf 17248805073) (lf 17248805073)) (node (lf 9408965512754617893054) (lf 972886377069330452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288081172622163982) (lf 1117005966346223694) (lf 1153035866433257532) (lf 1288081172622163982)) (node (lf 98531217821735768226848774) (lf 1026922977138868282) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642313) (lf 7231916387398939181068) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 8560136009401529499670) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3506545) (lf 7305658338692754096160) (lf 1089541)) (node (lf 3959775267) (lf 1135043454599921784) (lf 3959775267) (lf 3959775267)) (node (lf 114912858267791) (lf 1022395190134030348) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 8191075022739054264334) (lf 974947) (lf 974947))) (node (node (lf 9731940491) (lf 138547525812268) (lf 7674674287159932289060) (lf 9731940491)) (node (lf 1466531) (lf 1117019159478976556) (lf 1466531) (lf 1466531)) (node (lf 1549287205854838808) (lf 1022425977802244128) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141303956185273) (lf 792718200033984532) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3825410071) (lf 1026922978682372154) (lf 8191291214212866113584) (lf 3825410071)) (node (lf 8389107757) (lf 113261778174030) (lf 8389107757) (lf 8389107757)) (node (lf 1892579) (lf 140753059471464) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 5903651740395191353366) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 9060614230) (lf 127556100358236) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 8486484170782192386124) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 1153029266142167052) (lf 892971) (lf 892971)) (node (lf 3195205) (lf 8560226081394077073430) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3473789) (lf 828750298540867616) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 1135002771930857516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523155985) (lf 1022408384407977998) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859795) (lf 8560081961807954444302) (lf 1859795) (lf 1859795))) (node (node (lf 7600842263877932630150) (lf 1035923578652311557) (lf 8560081975002093977638) (lf 7600842263877932630150)) (node (lf 12416606359) (lf 98967724359726) (lf 12416606359) (lf 12416606359)) (node (lf 104576584825607806998102042) (lf 1022431475763118118) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 936838887815544852) (lf 2056379) (lf 2056379))) (node (node (lf 6107127827) (lf 112155958018053) (lf 891817192172601400) (lf 6107127827)) (node (lf 175925887434784) (lf 1035953270701211748) (lf 175925887434784) (lf 175925887434784)) (node (lf 9003074085041039229092) (lf 891789696731086860) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227925) (lf 7674566193072293806102) (lf 3227925) (lf 3227925))) (node (node (lf 1026919682161262724) (lf 119855693824090) (lf 8191291226307494019142) (lf 1026919682161262724)) (node (lf 6107521091) (lf 9371927887421373104206) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 675618010907705358) (lf 1859787) (lf 1859787)) (node (lf 3211601) (lf 8191075029336124031002) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646727) (lf 9060614149) (lf 7305793446681575456800) (lf 1646727)) (node (lf 131403519221903) (lf 1035930175722176556) (lf 131403519221903) (lf 131403519221903)) (node (lf 941365585509941392) (lf 124806918242324) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 140750240202766) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456911) (lf 12080685142) (lf 1153043561538371622) (lf 11879456911)) (node (lf 1107989974287171734) (lf 9150566940944269787182) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6376087639) (lf 140749300523056) (lf 6376087639) (lf 6376087639)) (node (lf 14093884496544902529118) (lf 104465953128468) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10738679948) (lf 1144026464464650316) (lf 1153040264211398712) (lf 10738679948)) (node (lf 13490495683) (lf 918836586081779770) (lf 13490495683) (lf 13490495683)) (node (lf 8781695141208057757862) (lf 6493974566855176880140) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211559) (lf 7674638250666331865110) (lf 3211559) (lf 3211559))) (node (node (lf 127005338427555) (lf 1117018059967332357) (lf 140751447752784) (lf 127005338427555)) (node (lf 51132727140421) (lf 1117019159478976598) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 6124994650483552600078) (lf 16980484325) (lf 16980484325)) (node (lf 3473755) (lf 1153018271965249562) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 855787293628661786) (lf 286725)) (node (lf 2751782949) (lf 1135032458745249799) (lf 140751984623704) (lf 2751782949)) (node (lf 100344827885064449117683724) (lf 1135043453861691478) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 7231799294908138962958) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253521) (lf 12079955975) (lf 7674737335355692335136) (lf 1253521)) (node (lf 8781505959783715651726) (lf 1026932871938015276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728707) (lf 15234465812) (lf 1728707) (lf 1728707)) (node (lf 8121147479) (lf 7674737325460087685134) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 119858848129114) (lf 8560118009296671146032) (lf 11879587985)) (node (lf 1405189058262794264) (lf 9371972905825460846638) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6376054863) (lf 1130517868027969592) (lf 6376054863) (lf 6376054863)) (node (lf 141304358953199) (lf 140749836845076) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214813719) (lf 981897977524863054) (lf 936853188714823740) (lf 2214813719)) (node (lf 15369609413) (lf 9150512904345811009594) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 720652912367501324) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375405) (lf 1153018271696814102) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1138823) (lf 3342697) (lf 8560289133987883630618) (lf 1138823)) (node (lf 15637749925) (lf 136347495825413) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 1135032458745348196) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 6051252710184853962766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 126450682658821) (lf 8560289137286418513952) (lf 13624254603)) (node (lf 97318457376912) (lf 139646433148972) (lf 97318457376912) (lf 97318457376912)) (node (lf 47834326425623) (lf 1022420479841370138) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496542763149099064) (lf 693636807732150292) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 151734014066692) (lf 138550545801340) (lf 999903582692818992) (lf 151734014066692)) (node (lf 103916399648923) (lf 927853685504589900) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248755873) (lf 1022439174492110918) (lf 17248755873) (lf 17248755873)) (node (lf 3162371) (lf 999913472794427412) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 1144027564110495822) (lf 140750105575484) (lf 270353)) (node (lf 1035941177416278150) (lf 9298194943326812946490) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608659625) (lf 8560081960708442816524) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359035) (lf 1044939577221775382) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3375481) (lf 6936768493214165762080) (lf 1155205)) (node (lf 12550758563) (lf 1144052852743716988) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 1022413881831981068) (lf 122609439662223) (lf 122609439662223)) (node (lf 679987) (lf 7305658328797149446158) (lf 679987) (lf 679987))) (node (node (lf 3154255887) (lf 837765197128482862) (lf 1044939578161299492) (lf 3154255887)) (node (lf 101716973740197) (lf 139646433361964) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777817) (lf 1044959918857977888) (lf 1777817) (lf 1777817)) (node (lf 9445854497302812229816) (lf 792721498568917012) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3825475609) (lf 102263507779642) (lf 1044931877553274928) (lf 3825475609)) (node (lf 138551150198964) (lf 125356405981270) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280644) (lf 6051171644292049518604) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 7674539171474529533974) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 138547391594582) (lf 7674737355146901635140) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 1135019264605814860) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1153030365653811212) (lf 614443) (lf 614443)) (node (lf 3260743) (lf 1044917583902113814) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598021) (lf 3408255) (lf 7674692299359418548256) (lf 598021)) (node (lf 11142328842871013457958) (lf 12080300076) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12396716465226540220488) (lf 124804099964942) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8389599349) (lf 8560117990604973473806) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731791) (lf 1135002772535476270) (lf 8560136018197622521894) (lf 2214731791)) (node (lf 16577405095) (lf 837765195719196718) (lf 16577405095) (lf 16577405095)) (node (lf 1126021967331803290) (lf 1022420481317765168) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020088513050675347548) (lf 140748628738068) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 1035940071326973957) (lf 1044939579503476792) (lf 12550627467)) (node (lf 13356277955) (lf 126455917707366) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 140746883760140) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 1153009475603660822) (lf 3211543) (lf 3211543))) (node (node (lf 56628003282983) (lf 1135026961187028997) (lf 1153040265150922822) (lf 56628003282983)) (node (lf 13758980235) (lf 9371981930616901648462) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 792711602964168718) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 1153011674895384602) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3375461) (lf 104463940157466) (lf 286727)) (node (lf 3288670245) (lf 1144039658738401380) (lf 140753058463836) (lf 3288670245)) (node (lf 130306155323589) (lf 1026940569324912730) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 8191029986742780477454) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646745) (lf 112155286667269) (lf 8560181050895361425440) (lf 1646745)) (node (lf 62125695688749) (lf 113255469662252) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564352197) (lf 17181728788) (lf 14564352197) (lf 14564352197)) (node (lf 17114800375) (lf 1153030365788028942) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 126455917895782) (lf 7305757426680649449520) (lf 1204243)) (node (lf 16711622825) (lf 1135002771931398190) (lf 16711622825) (lf 16711622825)) (node (lf 17114587355) (lf 140754334187576) (lf 17114587355) (lf 17114587355)) (node (lf 141304358887615) (lf 140750105313300) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375612439) (lf 1035941170838618117) (lf 7969885255928744820796) (lf 6375612439)) (node (lf 56630687899719) (lf 1116994970223034426) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 855774098549407756) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506477) (lf 8560117995003019984918) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204363) (lf 3539307) (lf 6789140497428692369440) (lf 1204363)) (node (lf 1400875) (lf 138547391594608) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 1135033558256975974) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510795824) (lf 6936696425724523053070) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476885643) (lf 9060614188) (lf 6936768495413189017636) (lf 11476885643)) (node (lf 3959840787) (lf 1144034160575987756) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 1130531060154433562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 104463671148564) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838659603) (lf 918836587625283642) (lf 882802290162434096) (lf 5838659603)) (node (lf 9224227824150619963546) (lf 1117004869854494796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752388292768) (lf 999913473130086480) (lf 140752388292768) (lf 140752388292768)) (node (lf 3416479) (lf 1044953867785797652) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 125351037157381) (lf 999907981678854214) (lf 2617548835)) (node (lf 5436416071) (lf 1144016568390123578) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129425576) (lf 8560117989505461846028) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522875) (lf 891795195766030358) (lf 3522875) (lf 3522875)))) (node (node (node (lf 122887) (lf 3473785) (lf 8191147090228696973344) (lf 122887)) (node (lf 33538393350157) (lf 927837185984806956) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 1022431474018287628) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 6936768483318561112078) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723237347941498886) (lf 95666437799982) (lf 8560226089090658467876) (lf 81605370723237347941498886)) (node (lf 846777897163571364) (lf 837768498414829614) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794139) (lf 1022408385884373028) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 936836688792256532) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 1116994971229945914) (lf 1153049059767681072) (lf 12416393367)) (node (lf 17114325167) (lf 139650057355350) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132933) (lf 8190993956846249820172) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293453) (lf 6051252714582900473878) (lf 3293453) (lf 3293453))) (node (node (lf 99517145063587) (lf 139646903238742) (lf 8560226106682844512324) (lf 99517145063587)) (node (lf 14564335817) (lf 981897974504931406) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 1153035863212032012) (lf 2056429) (lf 2056429)) (node (lf 3490125) (lf 1153049058022850582) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335897) (lf 3539327) (lf 891817190561988640) (lf 335897)) (node (lf 11142328842320922066958) (lf 12080513068) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12396716465226540187664) (lf 140754333843470) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712114405) (lf 1153024868229808142) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473613) (lf 102266662084666) (lf 8191246172719034187814) (lf 3288473613)) (node (lf 16577454247) (lf 9150512897748741242926) (lf 16577454247) (lf 16577454247)) (node (lf 191321265094732) (lf 96763667775536) (lf 191321265094732) (lf 191321265094732)) (node (lf 114852565098911132447113276) (lf 891809487940616212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120409073868939) (lf 1117004865827602437) (lf 7674737348549831868472) (lf 120409073868939)) (node (lf 14161600707) (lf 136351522422896) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 7305586270103599759372) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490079) (lf 7674593214670058078230) (lf 3490079) (lf 3490079))) (node (node (lf 10847144904496058220550) (lf 1144034161046044762) (lf 1153043563685855302) (lf 10847144904496058220550)) (node (lf 14698504387) (lf 9372081009808703979598) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 972855590743343118) (lf 7584194605) (lf 7584194605)) (node (lf 3211609) (lf 6936768489915630878746) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 8191246166121964421146) (lf 548875)) (node (lf 7046832169) (lf 126452897808486) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027697860) (lf 1135026961187209306) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449731119) (lf 6051225688587089690638) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 8926183468) (lf 8191291205416773091360) (lf 1006739467)) (node (lf 62125695672361) (lf 1117005965339246636) (lf 62125695672361) (lf 62125695672361)) (node (lf 16376332498) (lf 1022413882503069718) (lf 16376332498) (lf 16376332498)) (node (lf 2089207) (lf 1153035863346249742) (lf 2089207) (lf 2089207))) (node (node (lf 82814444134824463330082835) (lf 12080701552) (lf 8191201142220318539824) (lf 82814444134824463330082835)) (node (lf 1116994424494424216) (lf 102266661683258) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14967054545) (lf 124807186972732) (lf 14967054545) (lf 14967054545)) (node (lf 9445881521099734106302) (lf 17181425684) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375563279) (lf 113258758275150) (lf 7969930291925018607676) (lf 6375563279)) (node (lf 56630687948871) (lf 9150566947541339553850) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 1153011673955860492) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440943) (lf 7674692293861860409366) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3441009) (lf 8560027928508030550048) (lf 1597587)) (node (lf 3154468899) (lf 139647037456496) (lf 3154468899) (lf 3154468899)) (node (lf 100949364644899552838074382) (lf 1135043453861691504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958563) (lf 7674566188674247294990) (lf 958563) (lf 958563))) (node (node (lf 9887652990688889487364) (lf 136348502523948) (lf 8191147092427720228900) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 1135032458745249836) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1022418281220735008) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 1044917583901540372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1253401) (lf 981886982408585274) (lf 1153030368069730352) (lf 1253401)) (node (lf 4094124077) (lf 981897980544761934) (lf 4094124077) (lf 4094124077)) (node (lf 827491) (lf 1044959923018727518) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 1044957166320730132) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 126452763508822) (lf 140751448555600) (lf 11208532131)) (node (lf 5973286981) (lf 927853680941187148) (lf 5973286981) (lf 5973286981)) (node (lf 1117020815994978472) (lf 1153024868095590412) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3473729) (lf 7969930271034297679894) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171591) (lf 3391869) (lf 7231952427191074488352) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 1035923578652311596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 1022401787338113038) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7969786151448175050766) (lf 2023603) (lf 2023603))) (node (node (lf 113811198697611) (lf 1026916379263352837) (lf 1153049058962374692) (lf 113811198697611)) (node (lf 1098981675319574692) (lf 981883686490947630) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 104576584825608357357961242) (lf 1022413883576811558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072827) (lf 1044923081459761172) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 1144016568994218042) (lf 8560136028093227171896) (lf 14564139161)) (node (lf 4094042145) (lf 1117012566435889242) (lf 4094042145) (lf 4094042145)) (node (lf 128108474179749) (lf 720652908340871180) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490067) (lf 855771900197208086) (lf 3490067) (lf 3490067))) (node (node (lf 810740302977712260) (lf 1035947767908483077) (lf 1153049061109858372) (lf 810740302977712260)) (node (lf 5302231115) (lf 1144027563506188366) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 8560289126291302236172) (lf 2056431) (lf 2056431)) (node (lf 3457359) (lf 7305631313796454940698) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187975) (lf 119855827861509) (lf 999903581619077152) (lf 1187975)) (node (lf 97318524477583) (lf 918836583665713196) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 124805575901204) (lf 14027448465) (lf 14027448465)) (node (lf 2072821) (lf 972881982646845454) (lf 2072821) (lf 2072821))) (node (node (lf 5436219409) (lf 113261778346062) (lf 8560262118987189125158) (lf 5436219409)) (node (lf 1107989974287270054) (lf 1144009971320143918) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826911) (lf 1044931878828441648) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910140) (lf 999895880608120852) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12684845197) (lf 1135019265209892940) (lf 8560226100085774745656) (lf 12684845197)) (node (lf 11953832472922519257092) (lf 1144050656874578040) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 1153003977374351372) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260709) (lf 6936768487716607623190) (lf 3260709) (lf 3260709))) (node (node (lf 127005338443943) (lf 125353251962980) (lf 1153040265822011472) (lf 127005338443943)) (node (lf 44535388921869) (lf 125351842578518) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 5682272792713718054926) (lf 8389501005) (lf 8389501005)) (node (lf 3342681) (lf 792718202986954778) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 8560226083593100328986) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1135033558256893959) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027648652) (lf 1035953266137808996) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718415) (lf 7305604285601620901902) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812062219) (lf 119855827861548) (lf 1153040262600785952) (lf 1812062219)) (node (lf 7583703057) (lf 125351037157420) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 1022405086678351898) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164312) (lf 140747018567694) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 136351522545784) (lf 891817191635730480) (lf 12013756563)) (node (lf 11585104750433446215706) (lf 102266661896250) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14966988961) (lf 124808529952848) (lf 14966988961) (lf 14966988961)) (node (lf 17249067261) (lf 999907975236206612) (lf 17249067261) (lf 17249067261))) (node (node (lf 1288081172622131214) (lf 1135020364117164037) (lf 8191327249606954909756) (lf 1288081172622131214)) (node (lf 127007486173379) (lf 9150611983537613340730) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642281) (lf 7674638245168773726220) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211577) (lf 1153024868766679062) (lf 3211577) (lf 3211577)))) (node (node (node (lf 106501) (lf 3539313) (lf 7969741125347505913888) (lf 106501)) (node (lf 90067113590792198824411146) (lf 1144050653250650117) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122609573945487) (lf 124803965157388) (lf 122609573945487) (lf 122609573945487)) (node (lf 974931) (lf 8560009904213916385294) (lf 974931) (lf 974931))) (node (node (lf 13758472331) (lf 139646432804869) (lf 8560118002699601379364) (lf 13758472331)) (node (lf 1466515) (lf 1135033558256893996) (lf 1466515) (lf 1466515)) (node (lf 12691900403601495359512) (lf 1022431475360464928) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956054201) (lf 936833390257324052) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5972893719) (lf 1035930175722176517) (lf 8560226095687728234544) (lf 5972893719)) (node (lf 12685107381) (lf 1117005969366122574) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 140754334580840) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 6493947550754970746902) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 136347495612421) (lf 17181425756) (lf 1351717)) (node (lf 7047159881) (lf 981896876469731404) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 7674737324360576057356) (lf 909411) (lf 909411)) (node (lf 3227973) (lf 1153035863883120662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 139271) (lf 3506557) (lf 8191183119025716002848) (lf 139271)) (node (lf 1433647) (lf 1144009971319816236) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 1022418280012775438) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 1153018271159943182) (lf 1859763) (lf 1859763))) (node (node (lf 927837190414786694) (lf 1035923580867362862) (lf 1153018272770555942) (lf 927837190414786694)) (node (lf 12819308711) (lf 1116991675312308270) (lf 12819308711) (lf 12819308711)) (node (lf 122610245066907) (lf 1022435873809694758) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 1044925280483049492) (lf 2072701) (lf 2072701))) (node (node (lf 6107127819) (lf 112159112216652) (lf 936853188446388280) (lf 6107127819)) (node (lf 175925887369248) (lf 125356406079588) (lf 175925887369248) (lf 175925887369248)) (node (lf 8707908163813707907236) (lf 936825693675880460) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 7969714098252183502870) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682362613892) (lf 119855828041818) (lf 8560226107782356140102) (lf 1026919682362613892)) (node (lf 6107521035) (lf 1026933972255146062) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 693632409685622798) (lf 1859755) (lf 1859755)) (node (lf 3244369) (lf 8560009910810986151962) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187973) (lf 95666437472300) (lf 7674728328156437577760) (lf 1187973)) (node (lf 105015105904783) (lf 102262098051116) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 124807186710548) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 7305793436785970806798) (lf 2007221) (lf 2007221))) (node (node (lf 14026940559) (lf 12080300039) (lf 1153049059096592422) (lf 14026940559)) (node (lf 1107989973884518550) (lf 8486529190285791756334) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451407) (lf 140754334122032) (lf 69825364451407) (lf 69825364451407)) (node (lf 1720444884832141422) (lf 882806686598234132) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12617777306) (lf 1144026464598868044) (lf 1044936275599786040) (lf 12617777306)) (node (lf 13758931139) (lf 8043708259921224646714) (lf 13758931139) (lf 13758931139)) (node (lf 9076843046387410583718) (lf 6789122472035066576908) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 7969786155846221561878) (lf 3227943) (lf 3227943))) (node (node (lf 15503515811) (lf 1117018060839911524) (lf 8560289163674697580624) (lf 15503515811)) (node (lf 44535388872717) (lf 1135033558256894038) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 6493929531958414721038) (lf 15906676941) (lf 15906676941)) (node (lf 3490139) (lf 855785094605373466) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3342685) (lf 1153024869035114522) (lf 548869)) (node (lf 3288670247) (lf 1135032459483644004) (lf 1153043564893814872) (lf 3288670247)) (node (lf 100344827939107644646129676) (lf 1144050653250650198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 7305586271203111387150) (lf 8523751535) (lf 8523751535))) (node (node (lf 1384593) (lf 12080701484) (lf 7969885240535582031904) (lf 1384593)) (node (lf 8781505959233624260750) (lf 112157702848556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 124809468690452) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 891790797719519246) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 125356406251620) (lf 1153022671488221232) (lf 14027071633)) (node (lf 12416622761) (lf 1035923579323858990) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 1044959920468590648) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953183) (lf 882808885621522452) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2214813711) (lf 1026933971449659397) (lf 140750240579644) (lf 2214813711)) (node (lf 8412634141899923931268) (lf 9298086856935755857978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 8191075021639542636556) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391789) (lf 855785094336938006) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204359) (lf 3359083) (lf 1153043560733065242) (lf 1204359)) (node (lf 12416589993) (lf 136348368306288) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 1144039658134306916) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 6125039686479826386958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403045515) (lf 7516553221) (lf 1153043561135718432) (lf 10403045515)) (node (lf 11879645328) (lf 1026940568519524396) (lf 11879645328) (lf 11879645328)) (node (lf 52232641372183) (lf 1022425977399590938) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956300009) (lf 720658405899026452) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 151734215417860) (lf 139650057412734) (lf 1044939578966605872) (lf 151734215417860)) (node (lf 103916399583387) (lf 112162266333260) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248690337) (lf 1044959921408114758) (lf 17248690337) (lf 17248690337)) (node (lf 3219847) (lf 1044949469739221012) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 119855693643862) (lf 8560289152679581302844) (lf 1319065)) (node (lf 1035941177349128326) (lf 9371981919621785370682) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835899593) (lf 1153018271025725452) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 140750240268310) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3408249) (lf 855780696961450016) (lf 1351813)) (node (lf 12550758539) (lf 1144052852877934716) (lf 12550758539) (lf 12550758539)) (node (lf 131406606491791) (lf 1022418279878557708) (lf 131406606491791) (lf 131406606491791)) (node (lf 111830139851395718072385586) (lf 7674593210272011567118) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5301739535) (lf 837765197262700590) (lf 882795693092667428) (lf 5301739535)) (node (lf 103915996995749) (lf 1135043453861691436) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711884953) (lf 1130531060557086752) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 828750296124751892) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5972959257) (lf 102263641997370) (lf 140749300269104) (lf 5972959257)) (node (lf 12819325103) (lf 12080513110) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 6493893502061884063756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 8191048005539336503318) (lf 3195149) (lf 3195149))) (node (node (lf 10773348921001831055364) (lf 138546787303431) (lf 8191246189211708604484) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 1144026463994773580) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 7969930265536739541004) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342663) (lf 140747555438614) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 3441023) (lf 8191201133424225517600) (lf 204817)) (node (lf 91277957880799342247591950) (lf 119858847760428) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396576851988690042896) (lf 999877189246369806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131109) (lf 1153022669206519822) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473615) (lf 1144009971790233646) (lf 1153024869840420902) (lf 3288473615)) (node (lf 16577405079) (lf 918829989012013102) (lf 16577405079) (lf 16577405079)) (node (lf 1126020317460381850) (lf 1130506872374657072) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675347516) (lf 846773490995822612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111115) (lf 112157702848517) (lf 140750240546872) (lf 14698111115)) (node (lf 13624713411) (lf 1117019163505655910) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 5903633720499123699724) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277079) (lf 7674584207470803320854) (lf 3277079) (lf 3277079))) (node (node (lf 56628003266595) (lf 1135026961791287386) (lf 999907975236386886) (lf 56628003266595)) (node (lf 13893198019) (lf 1117005965339525198) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 104463134261262) (lf 7584194661) (lf 7584194661)) (node (lf 3473751) (lf 6494001596149522546714) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 1044939577490210842) (lf 548871)) (node (lf 3825541157) (lf 126451354222597) (lf 1153049062854688862) (lf 3825541157)) (node (lf 114912724033677) (lf 9298185953719744233562) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 8559964868217642598414) (lf 7449927759) (lf 7449927759))) (node (node (lf 1646761) (lf 113254932512773) (lf 1153030366995988512) (lf 1646761)) (node (lf 3288719401) (lf 1026933971449659436) (lf 3288719401) (lf 3288719401)) (node (lf 16443449541) (lf 17181925396) (lf 16443449541) (lf 16443449541)) (node (lf 16712130791) (lf 936826793993306126) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 12080513029) (lf 7674692308155511570480) (lf 1543675923)) (node (lf 16711622809) (lf 1144009971320356910) (lf 16711622809) (lf 16711622809)) (node (lf 17114587343) (lf 124807321976892) (lf 17114587343) (lf 17114587343)) (node (lf 141304358756543) (lf 108864402407444) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375612431) (lf 1035941172919189582) (lf 8191246184813662093372) (lf 6375612431)) (node (lf 47834057990211) (lf 1135009369000951866) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500755017) (lf 7231862344203410636812) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522861) (lf 1153022669743390742) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3285391) (lf 7305649331493499338784) (lf 1335435)) (node (lf 3154485291) (lf 138546787516423) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 1144040757645934694) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 855771899660337166) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624369291) (lf 136347495268357) (lf 855780697229885476) (lf 13624369291)) (node (lf 1378133375235407890) (lf 1035953265466703916) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 103367511405016791359471638) (lf 1022407286104293408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956283625) (lf 936831191234035732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10256777027746147745798) (lf 927843786880041018) (lf 1153029268558086192) (lf 10256777027746147745798)) (node (lf 9224218816401005428890) (lf 1135019268364009548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752388227232) (lf 1022439175163199568) (lf 140752388227232) (lf 140752388227232)) (node (lf 3449251) (lf 140751984590868) (lf 3449251) (lf 3449251))) (node (node (lf 3422855203) (lf 125353251864662) (lf 140750777466950) (lf 3422855203)) (node (lf 5973286983) (lf 9298276008120105762874) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 1153022669072302092) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3350935) (lf 8191246163922941165590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3187075) (lf 8560081971703559094304) (lf 188423)) (node (lf 33538124849165) (lf 95663283355692) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 1044959917515800588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007219) (lf 855780695753490446) (lf 2007219) (lf 2007219))) (node (node (lf 96216999387275) (lf 95666572017710) (lf 1153035864822644772) (lf 96216999387275)) (node (lf 9002857885867424759972) (lf 918833291707645998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52233044189211) (lf 1022431475628900388) (lf 52233044189211) (lf 52233044189211)) (node (lf 1040507) (lf 972865486348091412) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 1135009369000722437) (lf 855787295641927736) (lf 14563877015)) (node (lf 139650796044462) (lf 1026940573888315482) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132901) (lf 8559928838321111941132) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326221) (lf 6493974572352735019030) (lf 3326221) (lf 3326221))) (node (node (lf 125905424130211) (lf 139647037456470) (lf 1153035866970128452) (lf 125905424130211)) (node (lf 15638077641) (lf 113257214558286) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 8560262104693537964044) (lf 1941707) (lf 1941707)) (node (lf 3539277) (lf 6493974574551758274586) (lf 3539277) (lf 3539277)))) (node (node (node (lf 598041) (lf 8925839367) (lf 936853186835775520) (lf 598041)) (node (lf 105015240155307) (lf 136351522422828) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226405969936) (lf 124804636262420) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2040053) (lf 882809990099271694) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 112162266718284) (lf 8191291208715307974694) (lf 5435957261)) (node (lf 16577454231) (lf 9371873826633658515502) (lf 16577454231) (lf 16577454231)) (node (lf 191323345494106) (lf 999895880944042032) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304224653501) (lf 936845484885409812) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 981886983751221386) (lf 1117004866700378188) (lf 7969930289725995352120) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 138550545711216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 7674521151578461880332) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522847) (lf 8191102048734865047574) (lf 3522847) (lf 3522847))) (node (node (lf 10847144907794660253702) (lf 1144034161180262490) (lf 1153049061244076102) (lf 10847144907794660253702)) (node (lf 14698504331) (lf 119854284357718) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 999877188910219278) (lf 8389501029) (lf 8389501029)) (node (lf 3227993) (lf 855780696558796826) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 1153030366593335322) (lf 286739)) (node (lf 7046897705) (lf 1117019159478976517) (lf 7046897705) (lf 7046897705)) (node (lf 936861435992506508) (lf 1144034160576168026) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 6493947546356924235790) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812045835) (lf 9060401196) (lf 8560226086891635212320) (lf 1812045835)) (node (lf 7583703085) (lf 1135020364117164076) (lf 7583703085) (lf 7583703085)) (node (lf 134154915823812) (lf 1022425977131155478) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023655) (lf 8191327224318187470862) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 136351522422789) (lf 8560136023695180660784) (lf 10403111059)) (node (lf 1531963) (lf 981886985428484154) (lf 1531963) (lf 1531963)) (node (lf 17248805081) (lf 1022439173821022268) (lf 17248805081) (lf 17248805081)) (node (lf 9445881521099733975230) (lf 140750642249748) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6375530511) (lf 1117005965339246597) (lf 8191291220809935880252) (lf 6375530511)) (node (lf 98530627489893313900199942) (lf 9298140900131284402234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 8560036924712169029644) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457327) (lf 7969840199041750106134) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3457393) (lf 1153011675298037792) (lf 1597603)) (node (lf 3959808043) (lf 1135043453861691397) (lf 3959808043) (lf 3959808043)) (node (lf 122609573945543) (lf 1144050653250650224) (lf 122609573945543) (lf 122609573945543)) (node (lf 958547) (lf 7969714093854136991758) (lf 958547) (lf 958547))) (node (node (lf 9887797105876965343236) (lf 138546786959365) (lf 8560081973902582349860) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 1144039658134208556) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 1022420480244023328) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641107641) (lf 140747554865172) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1677910037) (lf 1026922976333217797) (lf 7969930285327948841008) (lf 1677910037)) (node (lf 8389107771) (lf 1026933976818548814) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 140752387334238) (lf 843875) (lf 843875)) (node (lf 3383707) (lf 140752387293204) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 126452897726550) (lf 999917877283504216) (lf 11476967587)) (node (lf 7047028805) (lf 112157702930508) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 882809989965053964) (lf 909421) (lf 909421)) (node (lf 3522881) (lf 936831192039817238) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7674674284960909033504) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 95665028186156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523156041) (lf 1022405085873045518) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056403) (lf 792711605917188110) (lf 2056403) (lf 2056403))) (node (node (lf 783705509597364358) (lf 1026916381478387758) (lf 6789194543922755797030) (lf 783705509597364358)) (node (lf 1098981675520925860) (lf 1026919682764734510) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 104576584825608357357895706) (lf 1022418281623388198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 140748226035732) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 927853678659469317) (lf 1153024871048380472) (lf 1269787)) (node (lf 3825606689) (lf 1135026964945403994) (lf 3825606689) (lf 3825606689)) (node (lf 130307497435301) (lf 738667307118788620) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178773) (lf 7231844335302459260950) (lf 3178773) (lf 3178773))) (node (node (lf 1026913085091496068) (lf 1035947769988956250) (lf 7969930297422576746566) (lf 1026913085091496068)) (node (lf 6107537483) (lf 8486484171881704013902) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 1153043559793541132) (lf 1958091) (lf 1958091)) (node (lf 3490127) (lf 7674566195271317061658) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253511) (lf 125353251864583) (lf 1044939577892864032) (lf 1253511)) (node (lf 105015240155279) (lf 927843783054671916) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 124805710135316) (lf 14027432137) (lf 14027432137)) (node (lf 16980549813) (lf 104463134851086) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956877) (lf 113261778362446) (lf 1153040263003439142) (lf 9731956877)) (node (lf 1107989974287270038) (lf 8412697177994545545262) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909938767) (lf 140749300326448) (lf 52232909938767) (lf 52232909938767)) (node (lf 1139548161054703804) (lf 1044931877552914452) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12684894349) (lf 1135019265344110668) (lf 1153035866164822072) (lf 12684894349)) (node (lf 11953940559313576148996) (lf 1144052855897833596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 6493947545257412608012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 855780696290361366) (lf 3309861) (lf 3309861))) (node (node (lf 15503532199) (lf 125351842578439) (lf 999913472794525776) (lf 15503532199)) (node (lf 42336231399437) (lf 1135032458745249878) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 5903633721598635327502) (lf 8389500973) (lf 8389500973)) (node (lf 3359067) (lf 8191147086930162090010) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1153035864151556122) (lf 1138821)) (node (lf 15637749927) (lf 1135033558995271782) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 9150621013826612281444) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 7674539167076483022862) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 125351036813317) (lf 999887084515459104) (lf 9597722763)) (node (lf 97318457376912) (lf 7516897324) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775721031) (lf 1022408385213284378) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164280) (lf 8560289127390813863950) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 138550545711109) (lf 936853187909517360) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 1116994974249844794) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248805025) (lf 1022431477910601798) (lf 17248805025) (lf 17248805025)) (node (lf 17249067257) (lf 1044943972181000212) (lf 17249067257) (lf 17249067257))) (node (node (lf 1288081172219478030) (lf 1135020364855738446) (lf 8560262131081817030716) (lf 1288081172219478030)) (node (lf 927851487757353094) (lf 9298185936127558189114) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108807751456828358694338600) (lf 7969786150348663422988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277113) (lf 891817189890899990) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3391859) (lf 8560036935707285307424) (lf 172037)) (node (lf 11745452195) (lf 1144050653720461432) (lf 11745452195) (lf 11745452195)) (node (lf 122609439695047) (lf 1022399588180606988) (lf 122609439695047) (lf 122609439695047)) (node (lf 974899) (lf 1153009475066789902) (lf 974899) (lf 974899))) (node (node (lf 13758505101) (lf 139647037456428) (lf 8191201135623248773156) (lf 13758505101)) (node (lf 12550824099) (lf 1144040757645852716) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248486395928) (lf 1022435873407041568) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 136904835801273) (lf 1044919782924828692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214797333) (lf 1035930177802911802) (lf 1153035865627951152) (lf 2214797333)) (node (lf 139100906021045) (lf 1135020367875637326) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 639588114242846732) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 855768601662275606) (lf 3260681) (lf 3260681))) (node (node (lf 55528357404707) (lf 136348368306262) (lf 1044957172092174430) (lf 55528357404707)) (node (lf 13490512069) (lf 1026932872743518284) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 7969885229540465754124) (lf 909387) (lf 909387)) (node (lf 3260741) (lf 8560262110191096102934) (lf 3260741) (lf 3260741)))) (node (node (node (lf 204807) (lf 3539325) (lf 8560118000500578123808) (lf 204807)) (node (lf 26941189316623) (lf 102266661453868) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 1022420479036063758) (lf 62127843434513) (lf 62127843434513)) (node (lf 1728691) (lf 855785093800067086) (lf 1728691) (lf 1728691))) (node (node (lf 927837190347636870) (lf 95666438012974) (lf 7674674288259443916838) (lf 927837190347636870)) (node (lf 12819308695) (lf 1135006073821823022) (lf 12819308695) (lf 12819308695)) (node (lf 122610245001371) (lf 1044959919260631078) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727329366109) (lf 140748494503956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 981896877879017548) (lf 972881985465417784) (lf 6107389979)) (node (lf 175925618933792) (lf 1117018063994028132) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003056068993060733092) (lf 972854491231715340) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293461) (lf 720658409925640214) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1117012562409111557) (lf 1153035867104346182) (lf 1368103)) (node (lf 13893214411) (lf 9298185947122674466894) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 720654007852498958) (lf 2056363) (lf 2056363)) (node (lf 3260753) (lf 1153009475872096282) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253509) (lf 95666571690028) (lf 882793494069411872) (lf 1253509)) (node (lf 105015105872015) (lf 1116994970222805036) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 15235268628) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7674728318260832927758) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 12080701526) (lf 6936804530807277813808) (lf 10805715085)) (node (lf 1515577) (lf 1026916380069101614) (lf 1515577) (lf 1515577)) (node (lf 6376087631) (lf 1022420481854636088) (lf 6376087631) (lf 6376087631)) (node (lf 1720444884832141406) (lf 936849882931986452) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 103364831690892) (lf 113258623844430) (lf 8560289150480558047288) (lf 103364831690892)) (node (lf 15369543875) (lf 8412643141396086767674) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 7231844329804901122060) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 792716003963699222) (lf 3309863) (lf 3309863))) (node (node (lf 15503581351) (lf 1117018060974129252) (lf 1153043564356943952) (lf 15503581351)) (node (lf 59929625501773) (lf 136347495825494) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484301) (lf 6789077437138304417806) (lf 16980484301) (lf 16980484301)) (node (lf 3539291) (lf 7674674281662374150170) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p36301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c0fa8add04fe4ada95ec5cf25754ade36d85e3089a1794537845525530a5c3164cf585721a1c29b86070d9e1b6c0ef911b06520cc419986fd10c2219c39b872f10a620742b485810b062d7c29c92a919ea2dca954c5390bd21bac37385d50bfa44760b48b2d09d62d5288dc6070d9e08b41208a6f15ba0a3496386fca15f14e467ac6730bf6156a133c241050907d60dc81df14de08bc146862d04ce1154061844c837307d45b981b90f2b17dc537455da54a21820dcc5c90ba606e410f821903ea2dcc2ea855d16ea1e5436686030dfa218439b88530dce1e6619d8a6e8bab198c334855b16bd15760fa8b730372086410f821b011e077c5b685e90c2e2d9c30f8add0c3a2cf436686030bb217542e985c9123a0a4c67a8b1f06920ae41949127215e44a419985830aba1c2c5af911b224a156c94a8663223a1b9c216885f25521cd639a879899eb1b3419b823704ca1e443c987370e5a214c3d386e70c720c620fac1f514dd18ae3108b3c83eb06e40fa862b16ea1e5634381f716cd18ae0fa861725822d9a0fac1b90432087c95b8b5f0be614d410d860303be07d45ba861d0c3e185c59e8b6d15ba2d9c117828d258633d42b488191036207439b872d0e5e20c441487950c56171c211826683eb2db436781b90432087c95b8b5f0be6180c14b86fd10c221a439b873110621e5c31492bd0b062b740fa8b66a58b1b3c96252cb9096207295ec60303be4abe53792a3845e0a3413241b983be4a8c0da81b916aa4af456e81fb0c42187c59e8b7509fa4aba958d2b10ad14b0e2c08583256e2d7a957cb6d16ce1a1c29b86030df6219c397881d0ad2160c5af8679255d4af60dc8b550da24a8c0da860303be4b0c5ba861d0c2e2cf45b383d9259a4af429b92cb245b48b42e352cd96da185c2f485e716e62d7c33992aea59714dc40d8b490d164b261ca856a8fcf207c41c87e6a58706e45aa86d12546077c96192c909ea13f459e861916ce2db414985370c06175c37e886110ce21a439b872f0e6220c440e87970ad6099413583890b76030c22584550c594b2695192c925871a1c96152c983722d5453781df0da2180c962c22f25891c0e38192c7a53e0992962c70310d21cc43cb828b04c906e695181b9258707f45b341b983724b063458b48a55f174c2e492ae8373158c95181b50ba617240dc8b5f258216cc1e586790ac106e60dc8b7316da17a429b860303be160c334856910321cdc406883110a6151c2f486cd0c061b9c314824914dd4b0695181b50ba6172495dc6790ab506e629b92a3037206d430181df257615a42c092b716be4afe2c18b6ca56f174c2e492b6a57b08bc53752bb903a1cbc43386030bae17542e985c9090619d433084e10de21c1c27a92b396ea1bee36786faa55f156c91c8560a5472d2495792a30c362d9c30f8b750d0e1b3c29b8621167a180c0ef839525654ac636792b0a57319d437852b78ce6156a95ac7f710c61f22959c56b2563207439788670df54abe951861f16ea18849568b3ca547247410086190c2e2cf45ba92a3255b140c5a452a395ba4a8c5a452ab81be037405380f901f6411c7bb81851fdd4aa6301829304d54a8e0ef861716ea1a2430c8b3d16da180c065829325454a9e3fb92a590c6214a951c6cf0e064a7c13552a190721e5a94fc797107221a294ec0df01ba00b40428132a5371cc443487008abb16041b885430aba2d7a3cfc0730f3e4a66417873ea52f0af4330811b05ed4a561b283a085af011c10c81b503b10b36166864f05ad4a4e1598328a5230ac417b52158d2e4852947d28f21360eec848528f877a0ee484b528d836a075a945c2d1059a19c433d82250b614a2633e82d0a1034a1c84083b3212d41ee83d908d0756420283dc3b1076e41ea943c3bb076e41f221fc43f250a0e941d1843706ca1052942c3bf0782105221fc43f2425000600a800106e940ae815903f040a40d2815c20b042240aa941c207042a40fa940c059043a024293fc05b078a024293ed0a924f7189484c5279a14a1c3c85452778a761b5c3498660a4eb05dc16a477390a21dca939c219043e42f23e1c84f0f8549c62968529034e06a4937c477012149b6366926d09ae0c6c3fb86390e6e214c376526d8d9a1e943d587370e66214c3fe84d509ae18dc2dc86eca4d7032c0cd52698c8a1362933c3cf01214996261852ca4c7120c925c6d90a16492a930c62108a5497e43187a4a4bb1cb4432525b85660b5292cc5390ab1495e24184e2a4ab1b641f184e6a4a71b3c30883d90df618f4269525184660c72927c86d06ba1ede39a87b6a49b057c190524b87d21382924c539070a1582923c6db248b0ae419452438d9e490a91ec6cf247a1cdc429923b0f4e1cb443292438dfe1c0431985b70dcd48ee18d863924754906432923f90ae1e9a91ec6cf0f4a218418d863f0dfd48ee18e85bb0dcd48e61e585b2a46f1b3c3fb87f90e6e1cb442988650dca16dc37d523585720cba919c6cf0c2608bc37e92318b8e48be432922d90ae20a2915c6650bea1b9a914c6d102be0c72913c28b0c260d6437e92258f62488e4318860a44317dc19d86eaa43f19d437b521d868e0ca290dc4e70cbe0cba90cc48309cd485e2738489091600e290ac53b0c3607fc2bf521386d60e9a908c6950e3516b6042808b054d16ae2d5808f0b59) (ReplayFast.packedGroup 6 0x4ca4433872f0fca4c3c0dc85d5165a0ae45a4847f0d1234e49628a6e9a732d240948d39123a24640ef82f9240e47b425584b50a5249c42388477045615e41d2520783be34e41c484a30afe481c5b384c50aca0c54115920ea6a33f2c16f82eb230243ec1048b490d1211fc9a784b3075e052425f83050fe61e8640487a0a69f11fc256472796924c3c0dc891705de0b8417691811f9643ec104812b060a1e743938759024e3cda9a6c1b90db64d2e34a8712a6931b6c1a58718a68f15cc2d853458caa0ca29a1c6070df54c961a09324a67f20ac2e3532583724c92995c48309c1468e0b491a2a6230e5474452db8d9a1a2437f52bd8db64af427152c18db605a427284e30bc24af632f8330837306e45aa81690372468c5aa52b78e5a215292bc4590c59468e36d92568bab1b441eb85f5257906e6368930f14de4b0459683d70bf206e495b91a2837329bc9608b2d0bf21b4496d81570baa2dd499e86db0b92174499583410bf62db41978b5f0c0e06e414b86552652218439b88310c5216042c19310a3472dcc27591a306661bac42987370fee4cd699a84d2a3474c3c19d91a2a5831b4496d81570baa2dd4537933d258217fc391533da61e1b6c29c853b0bba19745af8b67065e17cc343860d06660d0437d8b7310c219a439b88530dcd4b0653785d516ea4b6c0ab86d119e24cf49608b7325f717dc19d92fb26514b0698786db06822db437b92c10c9e450c197824105414cf62ea8b7519e24b6c0ab86d10db61344995834116da1bdc99485ed0c9e19cc432832f16be1cb411685351052171a995c5d50e4533c636d86030c22184c59e8add07be33be12085e28bab4b6c0ab86d1261e1c745b68b73265617a499e8add05264cfc27584d1165a29bc150833b045e33c467785c7104e1cdc3c2883110a6094c31492e10dce06f42c085d4a67f4b6c5b68157267a2b74149930f0542450a99ec6db04820d2c30f871b0caa0cc296dd33d25b62dd45b692c1267d4d061c28414a5b71be499e933125b54c1e98387e4a67b1b4498786db267a2dd49a08b73243e2db42ff8607165a4ca41eb88650e5a1fe499b5341a67a4cc299fc6db267e0d2c30f9210a67f4c3c150912506463fda99ecb6d25821c745b9930f267229bc150833b22294cee327865f09294ce636d82410696187c19486550e354cde26d933588fe2d22999c6db243d4cc636e8722a65f2d9c56e81ff0af14cb643187f6a6571b6c30186050c162d9c56e869306961c6a972c6d109ae13542df92e4a6534c3c96cd2d90df54c9e1a093258db64c8e33a86f2a6430d1c56e531f8c221c023ccc79923514c761ae931b90aa215c3d953198d9a218443287370e5a214c3fc84d709aa16e431b86e4a62f19d424a5315890a121c01c42a389f22d22150c2a3010e0a82987cb49261e4c4c5aa83e926294c4e27d8b48a61f2d2498784fb16a94c3e27a86db26264c5c97e8b7509ea1b6c329930ea62f2d2497e8b750c3a4c562828b3ca62705a427453118af22d9a987c3490e354c363cc86eaa61705a45aa5309906218b2983c84b10cd4c161f583e700714c0e36786e52603157497fc6cf0d0e183437e456b8a6e15aa97ec50716914bee2ae86eaa5f30d2c38a52f7869a1c5297ac21f0432156a979c53b0a7e0802974d2310df54b7e39b88270b8d1ff62e3885310c6209a399c7330ff94b762628090a5b70d045b952c78db60cbc0ab84db0c6e29bc19d85f70dcd4ade33a86db258d4ac62fa84eb24a713f436792b10dca214c39b87f710c2494a958c4fd07b2184436786330c6e1bec0fa84d2a55b215c3fc41b9923206e40da821903a949761f7925c82d702bc0b5925d87da00e2299c3e507c200e20fad25d0ff106e60ef81f5037209045378add0c0e1b3c9568701253e4a8a0dcca6f03ea181c36792ad0e02077c0fa92dd255a14cc96f8b5525d20f642f686070d9e219439688292562171c0dc822f0d0e4ada958c8610e6e20c42f6853525b506e64308737106207d496e8b2d25be2d5497486db0372077c95685330bc60f841f283d90bda181c95892db96be19e42ad858125dd4ac630388650e5a20a42f686cf0b8e08bc56e88670e5e2074430873710a61b6c0ef891d12324ac45b381fb00720b040b0832f06660d0496d8b72a5e317b4430873710624bbe14b8628a563160c2b445338c0e14cc29c853b16be2d9c343858325614bb69658866a5d32cb495685ed0c0e1b3c9748700a5d70ae419852e98bfe2dcc430873710a60cec97052e78d9e1c02972c63d0df54b7e0b492dea5c714f429f8038a5c317fc2fe8b7325b62d7a96fd2dd165a0f8c36d9218a5bb17b43038459052e18b4418873710c24abc5a452b7a56e2d9a957c6890a061bea3e5c8390f9507d659e81f516ce4abc95b52db8cd21b9a957d2af25b31a245a452d790aa215c41952af8c0e1b3c0ef86fd10d21cc43cb92aea5ab488c41852d38bda4a8c314879125a3218c41852cf86761b9a966c3d70d9e4af2963c3410ded4b0e31492c1852e29ba95ec8650e5a1fe4430873710a613ac372863709a54ade0ff8adc83eb181c0ef85370d0e446c433872f103a15a40fa85830a722d7a88dc60719eb1b3c37e41f599ea1a1c29b860703be15a42b585810b060e245af92bd037229bc2f686070d9e077c88d86fd10c221a439b87311062)) (q (ReplayFast.packedGroup 6 0x8cc2fd8b5f0a6a2db436985e50b9617242c0858316ce1a4c2bb83890fa249a62878b3c8fa3182422c85c70fa210ba3ebc80b0fad21868e9854321a51e565a482a316e617fc59683d714de08cc2fd8b5f0a6a2db436985e5103e1e545ba481f8c0e13e434492e88f4f1ee43d642a3854629ba3d2c839103d1e560dc86fd8b9a17249a542a38da617942e785cd06720a8c43188530dfa2dd43ca92e1165a13ac5aa84830a1a138237ec2a310c6214c11983390da6179437386330c720c643d687b916da21b430386fc854708cc19c86d30f221e9443082a316aa1e9c5ba83190c7e4bf437f47a7846606e42e685c90d2a1c54389834d0a222b7459e861501961c06145826885471e941198339245106e65b681b916ea1c043d382a316a91c060dc8b750c0e1b3c38081b916ea156458f86cf0bca2184431885324d22cb42ff92e114de0ce45b9526990d220e441581b916ea181c3d38b550ab22c7c36785e507ae4b345b985fb16be29bc29a82330b8d494643087a524871b3c37e863f06311e9e24181b916ea156458f86cf0b9e173427084e709ea055c2858b49167a1a2430886fb10ca215c3d38a6f066a49420dcc1b916aa14340dc923596aa48762e785cd2655486692f8852a42f18a414482808e5b194c38d41b983722c7c396871d16e61e5442988630f4a1fdc19b911d8da6057c914831b0b8a49a23cac6d30bca1bac19c8a6e8e5b06e458f86d30bca1c745b9833709d62cb49708a6f10a608cc43187a5245106e62f285cb0b9206e439b87310e0e2dcc5aa86cd0e5a13ac59685fd0a1e29bc5af8b6d167a0cec29a860907b24b8442d8839105620dc2e392c3045e16042c1932e8e5b17440dc870f0b9a1cb40ab92ea8e5b1cc45aa8b4908fe1cdc5b986cd261e179426a87f710c61cb239bc55916ea1c7499347318ab22dd428684d08e5b214c98646e98a6e4b222acc5590ff21cb443287f70e6e214c91a8b730e622b74120930f0db6490c19982b9243915662ac923516e64c3c96d8b488ab31ba459687950ab2173c91a8b73261e1b6c2ea921916a91e5691a8b73261e055c3ca929a90ab1a1c30686fa8f2b48d45b9911d0dd315642f2923516e61b3c5378b6d0676181c970855d265118ae07d80d88ab348d45b9885524e2156431585390a762d7c5b386690bde4c0a315c6cf10aa0ccc93885590f2a2d5498786db0e622b74120862b09a618f431b923516e61ba4429873710c21bfa3cad23516e61cc456e82410d9e1b6c963932910c21cdc42992168ab31b6c2ac8b550f2a176c32d84e68f2b15645aa923516e61cc456e82410db64b1c99488610e6e1e5495d52c78c0618442f183e916794aee2ac8b550db620c424184e707d20f8c59e8b2d0c2229bc5b6829724ad33c61ca85668ab30ccc91a8b730d9e13ac5968a6f0bee4cf4678932910c21cdc41888530dce198c3348b5f070a15642c092c316d94a6e985931925c9215642a927182ae1cc456e82410d9e4c3c36d891d123205840b4816516aa4b8c3159336a48b0df401c462b87a60f6431585e2a46b0d043988add04821b6c91a9244a4bb160c31452358e624c8242ac73115ba090436d8347065920a62d68797844e0c52398c6cf261e184c94d87310666184c3678787105221541a08b7314de08bc2fb828b25f6095c37380b30c6a19a42e38b5f07a60fe459692e1070a106a398d2352616184c36786db0e622dcc3cb872d105249c23cbc6130d9e4c3c3cb47318e6248d40ab8613261e1b3c98c87008e63184c367930f0e62179492e8b7309d62cb42fe8a6f16be19a438088610e6e214c967525d8e62184c367930f24ba20a494dc72d0f2f219438047318db61cc490f8b728e634c3c91a84eb165a4a6c48c891d02c2059497193330c261b3c380886110ca21a439b872d0e621e1441888530ff21e5c5b684eb165a4c3c48e8919257610641e98533057e4b1a95dc5e90db602cc537822f051a18a413482550b02032c0de8b3d25760f7c5af85e30b0618645b3529b8c261b3c9a8929b0fa94cce91a84d1123a24642e885e1048a091c9998b7309d62cb498a816100720df420a851509254cce2e89332a46b1b6c9ac8b73243e1b6c2e89234a6b3184c367930f0e02218439b87b102fa0684537935786764d56145835ca6a71b7437c8722a6a311542388b3d07b2032c218534d87be1052992c3cb012149c690f925d8bca17fc2fd8b2d14de2d7c1eb822f0a6a171a90bc6eb0bea2cb4903c3e3243134de36d8727065e486c15f82c124b91e661a086db0bfe487a397d29900e51c9e36d85e1048a091c90b44d18e4e175c2e4932516e6468c5aa81b9261e247490584eb165a13445ba861f0c3a2b7459e8799019602f4750841908f20372268d1a316aa4c3c39386030da21c0439787270bb21b6c91a88650e5a20a4430873710a6468c5aa930f0372482c397902709a24c945b984eb165a34dc39386030bae174c2e486d1066629bc2fb86e70b8e198c334822f16be2b741c2861b082a15842ac84771a7308942d9472fa61e06e4397832323811e6648e861f0c3a2b7459e80df01963a82397d32516e64c3c0dc87988e4f1c9c1a3872e8e4f1c9c39747d19052215c3e8472f83724c3c8e04727a69a2dd456e861323462d540dc930f0e4e4ca4433872f0fca4d449a68b750c26468c5aa932516e6) (q (ReplayFast.packedGroup 6 0x1f1e3d788248f771ebc3fa479b8f5e1f823c1c7af0f8d1dfe40488228ef320243bf477790121dda3aac85110011d0e42887ba8e4b213c3924741909e1de22e3c82d0b8d0abe3cd82ae847b1e0c11e41158eaa0452039c74300e51cee3a080728e731cec039472b8e7201ca00ec72b00391ca6394801c8f5b1eb43dc939390da1bea9c8c50102be0c6c32286cf063a171431f85c10df64e3e43287f990ae1fe426d531f8d9e4c7a18cc6d306310c86369832086371b4c18d431f8da60c7a372c6cd0dc91bb636686ec8dd71b34375522b8d9a48aa26bc6d109ad136e36884da89a71b4426944d58da2135226cc6d109b1151e29a85468a9314d42a4454b8a6a152a9bcc05526f118ae02a862a904f016c41353498c3e4d22991c6d526454bd629c92f4a52b016c94a52af8c224aba949c6db25254a3610c928ca4e70874939420180b208021d1c05b07450e9e02d83a68743016c1d0439f80b60e7a1d2c05b0749484e02d92128e2f1b5c38b47158dae1c5238cc6d70e311c4e36b87128e371b5c38d52118dae48420ebc04703ad139636c84e489c71b6427143318db60cc2274c6d909d1138636c84e089cf1b64273532b8db24caa379c6d50de506ee29f81ba86df14f41b740db80aa036a06fc05501bd15fe29d857e8267015c09940dd80aa037206bc05501ad036602a80d881830114060455b8a72156a2afc5390abd15f629d857c8af714ec2bd45798a7615e22bbc53b0aed075602381d483bb011c0ee41d9808e07620edc04703b50e1e024838686531b6c194432b8db60caa196c6db06590cbe36d832e8ac314e42b046f78daa1bda37ac6d50de91bc636a86f0a40f1b6490352f380b24bca9c6c24d04923652392c72500394e2e07880f520ad4e261d6846ca1fb035c05480ab8156178a879d0fd0c4a43ca9c3cea3030e40a29c2d14d22821a6c8835383a7060a4c14b8a5aa7072c341458ac2a7030e8c29e836d0cc14be60a1804325f14dfe835915706ae44629bec18302fa0284060537b8c1a15a29bcc0ab01b14dde120834705094ca602a8059050543ae284850717a52ff6343868917f90c3e73d825f21d50c36187830c8d9719bc99446c98d9219243655375829e053436253738cde120c330430d861a02429b8cecd1bbe109c7654f0f9bce3c442138f0ea6df3c946f784271e394db673c91b3084e46b2836d06d1c5e109c8374fd39c623d5c0c88fd29fb33f647af81911c714dae30992518d9a49429b4c6690bde1b9e36686e68f1720e43c553678092130c24952a588fe13e426a52518dce4a9492847d590721f529b2c4f90df54d8e42f87b706b14c0636693010dcd4d860b7817aa6bf197c24c535d808e0acc19e82d4a6a319c49a8533d85164cf29add2a10f514d661dc92e0a6a3011c15893508f23218c3c8535186160b4a9a5c20519bd4b869708072a68b01cc97080b8a67b08bc13253378906126299ac4c30d81207634886c08fa7207442587d2a6670ae417a532f80fa020414f48139072204a994c4c3092d4c8636b86db04ee0d3a987c60d0acd1cf6421873d00e511b6236929ba53601ca95dc0732576070a986c6690bde14d416982d1037a0ccc2a386e7261720444258858a6070534048427384e60802967c7eb0ec7213c3b1483f82a24b3a323c857107e191a97dc4270946260239fc73f00e54be6972812325d71fb43acc8510eb14b961da84bea5c31d1c39d52d980ae016417e48419096210432347ef90861fba3a8c84f0ea11f9e34584ab0fce159a968c7db0e8f21443a352cf820a0242966c14f05f14b2619c8882a58f041c04852c380e6071495dc7730e751cfe39f8123105e1d7295cc4bf253301cc94c87f0a5374a6c39e52b38fde4a6e42187dc941b282c5068090a4e303f40485269a44a0d6291ac155012148be11983390639487e09d8149095920ae36a921e8ab30c742ac84da904f0db41cf47f785fa0bd408b814d0265126e10681c28927124c326849a8e5b1b6427284e30bae1cb23f2c36d06ca1242398c2c1057e14ca2e6c6d70c3e4be22acc7ad0f721ffa268c6d70d26185c38a423b846608ec0e142a38daa4ae20dcc1b905462c7c268932716e513463f28a6f06661cc45aa86d105462c7c2ac8b7509a206e42f285cd0b922db43fb84eb165a17f4970850f16be216c59e853510720a5c1ec8609105620dc31485c70b0608bc5b38add0d264be23fbc7e506661cc45aa86d105462c7c2ac8b7509a21794375885310c61fdc41383d924d1209e3988b550da20a8c58f930f26691f961518b1f0ab22dd40dc85d10b9a17241a487d1a68a1c523cac84b0fc91cc61518731163d0a8e1518b730bfe2cb43ca8b550fa20f5459e850b24691f463ca8b550b9e17343e884f526551f461518b7316da17ec5af85ff165a48bc59e84590c12179429a8a6f04661b4c2e3882710c620c4313858316ce1604415883910d2172c2e487d1071215dc33f8693256548be3ca8b5505462dcc53782330bf62d7c29a8b6d0da6179491a84f50a222dd430385c7245e4b6291ad2350f2b2d241518b730bfe2cb41eb8a6f046617ec5af853516da1b4c2f2881f16ea49c43ca8b3d0c1211642e3862725a2209a3cac5e50da60a8c5b98b6d0bf62d7c29a8a6f046617fc59683d7103e2dd42878794a4e31e5427a82a316e617fc59683d714de) (ReplayFast.packedGroup 6 0x1d34a64c123002202d2a60c06f00d6004c00b94c0a98f15c42d854c585ce0b6c33054c38e9202d2a60c0b5297f51b409154bd88760e7a2d2c5a5245d52ee0888122a97310dc1cf54b78eb2048aa5ac011016d52ce3ab874103d952c604a80cca95f027c07b80d8a487488c92f9242a95b1ecc3d8923f2446490aa55c6d32952201c3d48869248552a631d8643294f33d4a52d2410631528e33e94a185a20b54a4fc22303ad527634882f4a64b012499240198e5e01cc3b38783025e00641cb446d877203cc236549b96420cd45385499813e0302069c0d3069d525e3fa869ea92b13e4a065493a6161512a48c0e701ca412276cc0f301d238a2235c03f0086010476c446588ca01ac235548f8d2e15fa990c0fb04ee4c84678548d8eee1ceaa45c68725fe4bb44175489846e09a2917c3bf245d521e3fa8866a90b06b40e1548386760cdc52f54818bee1baaa34c2b928d151fe07c80dca8fb048c3ac8764a8f70644717547985720bdaa3bc241287951d6108872ea8e70d2c12085cd0caa0cc2a38c2b906925144a29546f85720d24195546d8e961d72a35c085054951a61a3946784820cc2a30c72f28c1519696784bca8c71a0437f47d186961f42a30c7f10979511e3489446a8bf1a2437f545d8bea1baaa2dc22f28554efe18593bea8b321ac42e92e70dfe16dc31986e4a8af057ca275455846e48a2a29c69506921c52a28c5d90661513e19b8856a89b0ae433054478ce2511a381c6130e05512e30992e6a77f0ac49df48378d2a187c41b5449846e210aa23c30b0d895116158830b059d510e07580b8a86b17d4a1a54418bde17dc55853358d1a4cd2a1fc61f06961c6aa1ec33d252550ce19e94328e6b0f6430a84348b8f1cd42e3543b8d1a1c5aa1cc68f0afd50de3098b06a86b17dc543543385660caaa18d3190dfd479630a91e4a85f16042bc542d87b20f5c5da542b81961854134542987b2032c30a8430a84f066c3b787fea84b16042ad47d18c3e09043e854238cfa1252a10c495092619e41c3541f8b8a136aa0ec37d0921506e15982d0a833142498f54178eb21ce2a0ac33f0ded34de0b48d36a8270cd4a08c2330639503e31085e2a5370acc3304469a53611a2a06c6810cca48daa05c5ef0cd21b92054c0a901bd50261229407848e4c521f1c3e326554b4e2d192d2a80b1a4c30b8712a80717dc19d86e6a46f48dc26985b90b7e1b942ae86faa803490437f53ff902615129fec581071215da9e0c3e30bfa0e149e0851508294fee25a869ca7f3120c24853f78aba1b9a9fac0fd05094fce1b2839ea7e306142565245856a491424c53ef8dce486418d53ed8c2e1a4c2bf8577043e16d29f5c1851f4d4fa61c38490a7cf045c09953e58f720de29f1d2ad09a54f861ba87c100e54f7e427869d27bb1f7c42253dba13a423c2518f64a7b30bfc16753bb8bf64eea9ebc0a701ad4f5695b8846a7a7032c74453d18cd64e529e7c22b0b5d4f3633385850d3d4f2e11585b2a7930cf419748218cde1b023f4c3d908fe206c41092ad0fae1fa426d8435032212ca9e3c73b0ef207a2376c2410651135e37684d68f5b1eb49c853c5814e037a969c5fd25a540f681e856521351bb695386eca7870fa499553c189060e1424853bf8ce20b429dec67924b14eee3399258a77311c49dbc3df268317f49a053b5814e18aa9d9c0a701b14ec61198558a75f11c41ef8448a75b187c9d5c68d0e254ea61f184e0a74f187c38c53a58bea1b9297bc5fd25ed4e8e2ff82a2a74317ec151539f8cca4e762fa84eb27124a9c372539b81fa03729ccc7d50ff54e5e2ff86f4a72b17fc378538988fe13ac9bdc3d709a54dce30e850f0e254d162ff8418a67f08840ee530f845216ba986c3d909a54bde33c92d3870a4962190c23706414b160c5908ea54b08a42d952a38d1a4a7630e8712a49b1e54255523b81f603728f2c22f100d112e2eb844aa1ef43dc2b291e4a45f0d941d15227825604b4392872aa443014c9c4521b807a4d1287ec6cd261915663698558903f1b3c40f47038d9e1c0a678c05521f91f9e29b87e68fef4b643fb4863851a4b4a42bc6cd247521463679226909f1a2c67847d18dae1f42425c613258910fe02d843e90931b6c90d48438da6493241fc53726f520e636c9372906f1b5c97b482f8a6e4c3a139c05904e520b6113883e904b1b3c952423b808208ea411c6d3245d126e020849a90331b3491048118c164a8a407c0572539202e08082a6863b1b4c18e45458a6a15122b3c5370acd072602081c8838b01040e241c78082071a0e1c04103850dd6021837486ef010c1bb40b5807a02d205bc03d016d02e601e80b8825f013c09740cd809a03320f5c05103d507b602881ec83d301440f441f180a207c2093c03f024d0de60218378839701040e541ef80a207ba092c03f0249048e01f81228733014c1cc439780a60e5a1cdc05307351bfe36786fe8ad314dc2b4478790ae1e1a404c857101d1f7e43188188ed3218c3b4423d905e08f23dfc82f0f7d1dd641787748e9720bc3a547c5905e1f7a3dec82f0f891ca642187288f73210c3de477d90861df23adc8430eb51e3e3dc878e8edf1ee43b74115901604523f4c80b0fd11f3640587cc8edb202c3b6480790724cfa400c839106d1fd642588488fc3212c40847af8f5e201a3e0c7af0f81)))) (q (q (ReplayFast.packedGroup 6 0x8ac04856318906139ab17c401222558b687f82e321b158ae2e78452ac5354ac099562782aa4a02174c2e905de1982b12c6bf0d724dfab11c41f08cd58861e1839eac27584c88a85172231587e1fd8374ac2f0b8416c8660ac27585cb099044ac3b089493f561383120634b0e47438e8e1d0cb09561d9eea57d47f6561b8906138ab0cc61d0e31585e2929118ac2b08ac18a561388060dd400a80b6ac23014ca77560f8042009c048560d803e009404842cb85960b14330560b880602dab04c04f026e57e2b03d52b2a4d58161b38386ac070f34a5c54b58fba1f6c3ad8747296a048aa65c05306c64f820e2c07104965304a6581c4ac030d94917839f2bff18642bc40a5827e52ea051c0a3014a178aafec73d0016048aafdc555070d563610c958cabf300fc39f55f7807e050c1dc873eabeb053c9f355f3808a03fc04855f182120a9aaf7c61d0e3557b633286e684f708cc921427184e209ec2f155eb82225482af4c7570245096e045808d0ae616ca128c2510b76096aa67c3cb299d579e2a982d6abc706b43bc87772bc557960d680510e721cec3b987792bc7070c14581e8abc301441d885650e761de40f655df808204f402783bd28e9577608895db8286576609192eb0975575e08d8132abab11049bc55d3888a0e7aae8c205035a071aae7c44527651ef63de872f000e0e5aae6c3bf088a4fca933c10924cd36c602183b50e5d343e6d483531b6134066808d0e99ff5734672835719fd57361a9835519c534061a98d00ab87029c9714d19ab863462ae5c0e518c557263128cbcab8f0ff407780b8ab8b159459c55c386a6341a9a5c5390a762d6c5af858916b933461a98c7a999b33349a58cd0ab8303dc04f80d6ab7f03acadec097016956ee07a80e718c54afe95f8b66999b08441058ccca57706b495d55b1ab621ce2a64c73d0e721d243ac94c8ab631d640934c878ba6176c22495b1190d56e60268c5aab6f027c06d4cdfab6a33cc1038cdeab6b08541058cd4ab670f0cad055b18a7632246418c7918ee189464084250aca2f82ad7c087010a0c52ad6c08d011e0c52a96c5e72a594b3e96784baab572d742c28b64ab531eec25f55978a7214fcacb55a780a6013c64b55a5887a52baad1c5390a764f3c9878d0a8eff1dfc39d55a18a7614f41d1559f85fe0d62acec3c7070d566e432923f06355666683835719e5565e11181d89a173324685835719f15656046808b0b5d564e33986f682c7059c0b18038ab23181c3408cf4a68f0f149a35465862a1a64a32812eab1f013cac78e10a5334a6425d558f80a2392c1758e7aa68f087c9a3558d836a0752ac5c66915ad562615f8245065155062b0822524b142fe33395409b6736cc85f824b22291aa635486b10cc1561e07c93d6ab0b11fc26d558386924842ac0c22303b955fe1a986a0aafb136c399886b255d55ee9fb86fa909f14dc4275579829604caabbc65f09ba1c9c19852a7a54e1362abac80125dd55cea0192d725dd4f5637293d50d3955c634a944c8ee308443b853df8c1214dc2c493deaadf4f5435053658d124d92ab6c691289955ae2c9869ca89b1b6ca26556990ce1fd434e52498cf24922ab3c5830c0a4bbaab2d53f0d39558e34e93dd0acd558634f87f51069557e14b8252a5df17b4977555d87f2095aaadd48719e955662879404aaaf14343895555844a0772aa9c653090a1b04aa8c3cb070d553e30394aaaa9b0e54957850310d21f54217554b8dae1a54aa4c2b10cc1551e14b8358aa8b160497b55438e3a0a8aa96c6070d02164ca968cf4a80f197ca929407065d4f66434886710261fd42a3869f037a4f62a9bd53710d120264048832a92f525c43355418b261512a9fc809108d4ffe9ff884caa7b1e3c41e553b856e0b42a9cc483284554de4008628aa6b194c36352918d220c2c9485533a5aa1beaa98c169240d54be1c28498aa5b4b5431346b3aa4e046408d86ab8d661aac330552380de01c41829523024554ae08d81190cc154a630d8280aa3354643955527829e04ca20ec5af287216d220bc41d0b9e105aa92c2bf048a0cbaa91c7a10ebd54861d58363024653dc1ba551f8aca07aaa8ec02f0181546e07987dd08ce107ca57478381d600f409f81270eba1d2c3978009016d1e063c18780aa331d040f4825d01ad545e01e80ef0e5554562a6840d070d544e2b883a2aa2303ac01e804f021e1cfaa87c15101f24c92a78c3d129e1543633d856088a30d8c1ba444b88961142a85c6170e354b0e41b82a48ee3014402081ad258607ac3a087710e5616540e254dda9ba1dc2a84c3750f821d3a87bd0f7241151ae045946aaa0f20dc1505505852e02d2a81d19b06a245daa80c749016d53fe3248653092953f634a8712a9f717242eb8418a9f31a5494e54f78f821d82a7ac143297553ce34a8716a58701042c58583258553c635f85b2a9df0ec439e54ed85625272a75c6970c3607fc2bc54e990021ed2a73c6770ded0bee20484110bc50bce17d865505e5539611583d10d7e16d2a71c143021e128c0974067835a019c03487790f421ddc0f683050b0a071aa70c48d091e1982a6fc031018153763a081eaa93303dca4c54db823a1982a6cc6190d2e15e2a6bc10f0245535635585b4a9a711d41cf54d18aa60762a67c5550b695336037806b00e2070ca65c7770ebe) (ReplayFast.packedGroup 6 0x3dd40a7960f02f21aaa945c0f30596043402795f882f303dc8228445222a06347ba811702f11d962b8910d078600d4a5e8131208a1aaeb1f8e4c8ae3154c00d91171dce0b2c0868053076215c488783cd0d563dd40a7928b2c1d1aae09890450ae2443c016818d2c7e4454726843d01fa03622b8c01b222e0ec40298131208a154c77382cb021a03ccafc41318aa6006c88b8ee70596009c01081530262443c1dd85711eea1aac88687650122038408696088ecb04341e4965322151aae2b88f7502a6009c01083c3012203e47268519032e44522b8c153004e00842b8910d078606a404845718036445c098910f0776054c2a98ee705960434013802100a615c488583c9251602422b8c1171fda5924af54553aca23b9a098c3cd259d031e1fe95092c79006e7738027018e006c09f8143208a154c888401bac2a04c40638ee70596043409187570eba1d043df86ab07e615c488583b508a20de41ba910d0a82006c1e293470b6243642b181ec8d57031c77387650d5600b406046ab8596043407081032bee443a2b8c10d02461d843dd87650596009c207910f2bee0ee407480e101e6393425d9325208a052c7ba84a109464454ae6910c8263031c01381312222154cb124131821a3b9c09187610f761a6406380350262442c1e584bf075e0ee4886910f2c8a103c2d1838682633b9c08681230ec21eec34c92e4818f031c09886af223104c677387651b32031cb0991110286531c08681230eba0b2c35585712c1e444407580ef01c6411488781311c99531e165810d07520f3cb2395f88d5704340a181230eba1d9416580e10ae336c488585510b69031e77396511b323b9c08680270042048c06380e101d603bc0719045221e39341e792cf01224444098c14b0ae204c488645719eea1d5c3b194e2826300d4a5e40c7821a3b9c3b282cb005a009c0108033006a339467395f90752031c1d7910d262a544cb2040c79dce04c48568d99018e1d9408682cb2bf20ea4888962f221e4b3c0c1437387e60ea42a08373070e442a063c765021a0b2cafc83a902461d743ba874b19ca339c05b8013002a025c04a8fed1c9a045c08f811d1eea198406391110d56071c2a085b4818f043416595f90752048c01f80352bee031c887910d087615c41d0455387a2592a063c3af018d04c677385531eea59443b28131208a052ca6982cb021a009c01094c72bf2442c070809124fe0f3c886910f2ca75924a905651828658523b2c03500a60144886876521b1531e2a98f75026241140a594d31dce0b2c086802719ca339ca639325221a0384b01c0532bf104c62a98f75004e0084b019651221e0f3c0988090aca3580ca6985531eea045c7f68ee728cb03cc09f82cb021a00b4afc8053009a06248868e4d28ca4452b01cee70aa63dd408b8fed027e534c165810d006a022407095f900a601340c4910d1c9a574c88a54d38aa63dd401a8ce519ce0ea4b29910d298e442c1da83b32222443c0a794d32c1d154e6728ce72ca24434a63910b0aa60ed488880350766443cb019115078a4b3c0c69044a59f054c083960e8aa7584c01991110aa60752945c0e12bf1154e94585530a823b9c6738ce52ca24434a63910b026e013c01f82cb005a008415b94d705a21d743df872f06f203841f9927f018205446cc80eb20894a2eb28910d078a3b9c09b804f025200fc165810d0066076415b94d70eae1d743b187410e5e0384b2a928b05a2158c2b9864d21b2048409781ef094203149679114acab0084070927f078a00d40a8904501e6039488794bd1c99531e1e2802d004e00840198555262a076415b867d2512198435694c6ac8f03bc88740c78946013c165802d0eae1d743e1872f072e038420f80c72c8d594e1d783ab2222594c88556519dce5944b0a565387a200b40138021006633946738555262a076415b94e10d561a5c2d85651826e0434a3e94e2ac9f04dca6b564b82a657ca165c2cb2c96593615b9288ac9700cc16590ff041e42b410181d4ac830af4330456f8ade16cab0ad613222152de25e94b70fd952e61e094b8a59f573c72642e582aa5852165c2cb215a081486c80350422445c17287658ae65912172d613221a59047ba807100da043488884a3259e04ba165d6411eea01b4086803505961a5c17290d90416445cb0991112c8a4434251812f0eca1d640918ee6ac8b0f141d142cb8596445c10590d905ba4422a32c44501b10b2ea328ce519ce121c165546599ca339c15e96411eea080c01981d90aa6198408f8fed28ca05440c29044a8cb59047ba807100da080c0868035062a168c35f85a722220e8c88684a328c959061018ce519ce591487f82e305ce43641058205222e59048565645ac8a33946738209041e085c86c90ad222e0bc4b2555e78cfa579ab25d5e72a555916b22811925115916b2591172c8a080c6728ce705c61a5c86c9641040a42b2b22d645222e592e10582172c595916773807100da080c0868ce519ce5914a95867b0ce216c41e283cf07964434887910b02461d743df84512c930fec889564781b23932b22c1192c87192417382d0ac83046c019952b05965342b1fc18b030e3dd408b8fecac7b03bc1fe80b6ac77147c88c563989761fb43a387591dce57740918fed002205c46cc80ef080202dab1bc0ef080258d604b80b6ac67)) (q (ReplayFast.packedGroup 6 0x217a9fbd3f719e9489e0279226abc71b3cb1e4003875e000aaf0c20f2bc5532e1d594caaaa7082caf0554d891a554a9efc68b27bd53561e494d488db051c23647e989fe1fa29c0c05b27014aae02a92aaa3e317a48f84bdb8bd22f6a13dc33504f50dce34083728e8703ac3a1551182725442a78c6112a9919ee33d952ea95308aca7845bd8b7a52a23d6c5010f59218e30588628ecf04f43b35347877a4d1ab29c141024d544e1e39512a58f015c9635651828252ea2b7c21f0add58061df9600ac9304fc091550f8456543a228c3af08a1535e09e94d6aa3f082ca8f53cd8d064f3299ac71f266958960809624abd30894af45515879e54521d0c3c5074152ce1e394b2a9cf0d0ca73510f867e443aa68c22529a1533e11294ceabf70f2cafd5485840a521285fc5e7217d53b618594ec909f183c42754b181c652c2b23c22103ad524607494909db303d476c54358bd250d2969c66d25a551062f49440907f1a1c41f482f8d0e20ba139c21b04e5006607b8018ac8b1c849e8558f809a563aadbc0f72b6d542e349950aac8317fc41553f3877e4fcab1fc3bf25294a36023928cac7b14dc91892fe9cc7062c0c68e62ac770d2492354db856e536aa14c4ff285158e692f8318ac5f07d437d54a78b6e16eca535235844e48d2b16c61b0af5537ea6f8386ac4b088415356158cf2157a3dec3c1086e0e923b3c4a3022604ba00cc09f295e188406b400380a6128c00c87bd00061d9ab09c04f027a1cf2b04c0fd087a4ecab01c5cf089d57a62aa81d8abb3052439e534782924d1a1bac0430f721cf40078374ab275304a6641c5a7da16aa037c06f00d60712a89c0490206103c048802b070d499e07e80da887308a493340af815e02b42f143a18ada10e41d052f982064be2a6dc2b50071534e12594cca96710342ab8386a8cb028c06052c782964b1a94dc6db25354a2e0b2816125c547c614b940317e74b5c3164bdb852618a25eacbdb17aa13fc5f94bdb8a0a13ec5ed51e18dae187c38986510bc5445e3058268895f12ac0c984ae8b47168ca7551118bf6564a887d2930cee44362e886f6a21721b49734e979d2e128c74450d98196379a856c0cb1c9d411615c86ec9dcf3b9c0cd4f7581f24eca773c76d10d5154e0658e9486e71994abd42cb9d2e47c421391e083ef172438d4131872a16143f3401bac2a04c41b9801b221a127c88a855300a63b9c08682cb2bf24a2cb1d9044803700d47ba801b011e0e8c0fb801b011e00d41d186971c993dd601a801b011e0e8c2b185531dce0b2c086821f044a436485681ad2966048a6ccc7472c690dceb0991110262154c773810d2bb105e6337952a826304c488b83bd2c2904c601a81791eea046c08c8131221e01ac2a98ee7022e3fb400d8087021a00b410f822521b242b4b09911102461d743a587752ba20dccb1a83b51b32442c97cc40f018105e6a328178a1ff1dfc2cf417982f25852726c39f2bfe0e8a08fc11f29b505e697c804f0036023c1658035094612848869115073e05e4ae984371c9a443c1dc94d31fda3b9c01f873d0e9258fc87f9044aa131004a3ec09528f9534e97c84a1222a128c88680350036023cae981911c99531e2d592498bfa4922a3ec0e3016d4be697c9465827a585297ccee7021a51f4086812ea1ff444c0b88d990802025405b47678ece04ba673c1ad03d1339602183b30e5d1aae1e1809082630ea41dd83ad222e44346728ce707660ee48859111091e544c330401b8596043401380211dce006c88b8553026244441de86ab21fe4be40a59465221e041c04883c12c064432a5bc3f32c69519635592f9029643fc00d9117026244441de85531dce0b2c0868027004257e40918053009a003c3ae910d1c9a1efc07c8091077e442cb248374a5f343fc355801b222e04c488883bd0aa63b9c165810d208a519488592f92bf21a6c028962ca8cb045c7f683bd05960434afc8053009a06248868e4d2b9a4452945c0f301ca03ac8878e4d2b4a366287fd28b221a0384355801b222e04c488883bd0aa63b9c086802700425194048814d029643fc822869b01e6039407594b7221e39346cc849f2b4a4452a32d28b221a006c09891110aa6531c887946501e6127c822963b2229531e945910d0d56006c88b813122220ef42a98ee7021a0f1c88583632bd21f0ca6383990aca436417190ff0d364be2a63c02d1dce154c09891110036445c1de86ab022e3fb4945910d06c6531c6cc849f222a569472680e50a3a4112a63c0e101c652ec726875701b21f0c20f843d072e127c88a5465a22e44441de910f01e64114b1c9112a517154c773810d02460384355801b222e04c488883bd0aa6009c01087610f764a2c88583bf0122053487f93478d3612fa945c0e10d56045c7f6801b222e04c488883bd1dce00d4945904528ca03948878e4d259f0f04a5e528b8ec21eec3ae87bf0f8a1aac070801b222e04c488883bd0aa6052cb0783c1221e03bc0748d991c9a4b94b2494af06f2107c2c984648d57006c88b813122220ef42a98ee70596043401a8f75009e57e435584a109464454886817982f20f0488780ef01d236647268765888a52ba355c1230eae1d8c097457184fe4f5a0bcc39f086e574c88780e91c9904c600d91170eca443c1dd8131208a15c488683c30aa63b9c01a839f2516) (q (ReplayFast.packedGroup 6 0x5e6e3698613046e201a33bc6770de55e6636982330bda201abcbd0bf2ad60dc425a8490aad7199cab5579587921262bc9c6670be2151ab2dd3912482596a5f8c50717e15e463d3886d0f561ccc23f84f90df65e3e2df84daaf1b162442754dd835a53740e3578b8c2213f437d545b851a516a1f2c0bd07ca1062bc4c0cb0e695e1ea5393f6af0b08bc1468254af075e0c37857438a6a427a209c51107d2104cba146e58bd21b9292cc415079e4962bc1c64d09c14ff61ea862727fa10baab2c5932aca42fabc0c6d30466427e1ea909eaeff16242b3577d8d024d0abbdc1f526c95de63039364aeef4a3417c571f8d2e5c7a9f8c50727e15dd61468628aee7030c143570387b25c0a926d24d10cd13a632f966507da13a2b35d6672cd613820b3c16707de13a2bb8c6112edf142437d576d8c1a15aa9b5c339046617dc9b5576ba08a5624100576982fa060c050816eaecf03e406c566585765992bb2d1a123561a6c8ab576384f61e12babc2332ead5d862fc9756858f0b1c330571ba47e5c6c916575fa54250aabaec5e109cd5d6e340974aaeb3011c16a57578c220f54a5557558c1a578aba9d0471eee062c727575190ba4e92ba7c28b28b55d3643281570ff14aa62f692a8ae97184c67a5749a44656422e1c16928d116f62e185bcae8f0cf482257458bee0cec9fb57438a224a729d8c3d9066a4ec2ba0c1690e4d5cfe34a8714ae7b46a473681971f391bb6159833d0dd95cee1ec815f09fe1562b9ccab10b0a2ae2b9bc1a102f55cd61a090448ddb0d2c376573385620c2416845778c2e15dab4bc2932d2d5b7e33b83432dbd20f64198831107a48fc3c897318f6e5bf2b97c6732e5b17ec2b0572b8526182c316462b8092011c2b0416b8c5607e40b556cd8bee500c145822f2d9a216ab94c75b0fb95c9e92f971aae4b0ef4a30572388e214aab90c60916815c7e30c8576ae3b536c330571b8b86190c18c57198b0219c23a6c3050e9a02dab8bc12903be0bf2338c6910ce20c2c3635715808a05eab89d2d1016d5c463369680aa6b1934a9a53c985664f22b87c3bb0e795c362d693e6ae170eec233474d8f421d32b84c64f0caa1b1ab83d6b915f15c161ea8806ae07185440357018b2a1cba3cfc79f06095bfe02c805b0afd5bf6149860b2dba52240c3835cad4b1814b5256fb95b60a2c53656f995520a2c57c56f7ad722b72b7ac15728d14b469688466ade706d417c56f1836a08022b4c6050b121a0c2b456ef847e06eab76c33d1a6d551ea01931b2a8d5bae0ab819ea0e70d5c83956e9834a0d7ab73c5890d061a7aa28c2b906925144ac156e588b2298aaa3c33b2a8d5a261a49688adc71824314566d857659b2b70c3e90a161392a22c67128895b7e15882ceadbb08dc18e56db8be6204c3c596db04ae0dc40598416adb717cc2a25665857a00e2310c62107d2142c245823f2cc95b6634b857cad971824b6556d7a9d659dc90a56d58bfe539ab69c2dd05095b461a8835720d15b3e046808b0b695b363c58256ad971164313542f8c164a844008811285e4bba132d2a110020994314942f83be50bab64c6170d2615e2b63c61d2d455b160af8558ad8759e43d456c18e7a546a3f4c3950fd2213ab5fc50f2bdd5af68528e3d032e3d8ab51c3df2d455aee11f81fb03755ae630f834d24215ade1fa862cad6b063c72756b388e20f7c20c56b1806a05bab57c11f02dd5ab608080c0a13f17e44034f539c5a3d4c0cb90669f170d547004e399c723d7c0cb909e9cd70d4c700ce6b1f32063c7004e6b831a062c7354e639bfe41747a881971c5537fe7318f8b031e37fa769cea71da6065c6ef4d879b0e350c0cb8d66ad5706147c356a987b2136a92bc60924ad5a9e0c6818f1bf95a962c48628ad4711c422756a1a206396416f818b1f010cb61a5824106595a7e27184e50cbe17841974c25986a30942c28c2c9863164c61844138ca613a2205c40b0826178aa33c34b28cd5a76400862ca29f453c880835520a55a6e2f38593217e202431456998b92175c20a510da21a0cbab4bc60b0c515a563478578a08b0d1c822569380e65a3e3cd8466961f2c3cb478ac4a1ff0eec87f5691843a0802a94c1ff2a512c3e14b828b161d5996b3284e0a57b4af42f084e4ad1f0a4c52e462b850218ac143568d8062036292cd5410b664962b45c1d50ab55a2692385d924215a1e2f68256ad0b183c1ca87e90ad54bd697a855b24721582b41c0fb054d5a062b0954103a94b6e28392daacff140437f567d8a024b9a9f1d36508fe13e49f18864acf74bbc96fd2df106159e62c985e710261e2c40090bf04ae0ff4318567784560f142da567583fe596417e82f5006a59ce0a68132ace31604314566f852654da2e3c615051608bc2e3566d847e07e40dd4bdb8c162f6a245d66702c6138c272848b2cd70fbc01c566983fa06eab33c48907da1382b32c65b0bc549be23c926eacc7179c2c98813100242fc1fd8626acc354dc34083512cbd171e1ec85c72855597e2c99497a92e5642b2ec22b0b6954de30385e72b22164ca9b563ba8a61764b1d52178c3653ac0ff8581242d58e642985c12c71596e280815f25ce1bfc2e085bf0c7a1562b2cd21529d6595e1e2839ea4bb0a4c92e4ee78c2614240658ee70df5135e1eb84eb09ad5586ab08628acab521cac8563d8f1e) (ReplayFast.packedGroup 6 0x1bbca128628ac73028401c54a78c8a18f431b8337294e5e1cb1c86e683eb07d4a0c4c298cfa011c1694729a51a15fc61485788263183c098405f8eb61ca402f8122afe7399c7c7818b20c14aee02892ba86431b4c190526b88fe057c26d52198672208c90c9368864313fc0af83d92c5e1ea43fd83208ed7057c1ec926b0ed64ab491f832189b6191419055638d0a0e543079562a637500c98d9356afd70ccc82251e58a6a4792bf2c29d0e715f8e2f08414afc344bc2a190b8acab1a04b2a956aaac71614ab15749ae92214a5d1c80117455f6619b8b7caebb5d742908523214d5d768ff85252129598eb3193e2a3cb17cc8f2571782d25d749e452f18c0e4bc2a43c6812efa521cab557038aba4b9ab57c22f245958ceb8b84b2ac5f08dcb81557f90d2512a9fdc6890e054f5630392e6a22f0a3488b53a98b06213a3f4c68b0fd1499627d9388a3e30cdc91550fb866e5b7490c95ec98530f1411285b4974f1ffc39987a710ba515a5d2c05300a25db25d1c3510c512e8634185e90b124f52412c4f92c5e20925ccc3352cb52bbe304860b15dd1dfe2c48583185116863bf85a0972318742244b898c0e2e0628386890df52de61e183a296370a4c92b4a7b87d2144427049418cea126249fc0af2d5d12a608282a685a351b4b2741f1814e05ba0cec19d174207c45d2871d0e422e9c5d18a7b052e54dc5cc85fb29ce2c6a0f8c1f1172212a45d081f11722498c5c0860909061b740ce86990cca1c8c9d48b7908b247c453d41f183e213ec5c441f1833a07c45d3871f17460b445bc939f17110b460ce81f1174e1c7c5d190fb2afe20cc3d98665174217a458d8853265a216c3c5819d0e3e2e8c2668ba1127e250433e8b8908fe1a149fd865f090e0b441998a7b052e58ccbec80b302f649940ab845509b616fc31657d984ae09442e081bd0c5249242c98b98a4cb05ec20b8157091a49942955633866606841ae42d18cfa0b541689769044614940d381a901220e04249557f97461994bf050fb8cca5f8a0f8cba10c0e59f42ea97eb16f10676bf98ba5033a2e440f8850d174e2e249318b81255e5f6443292b72fca57b4254cba31636130ca9c419d971212a45d381f1033a055c93288532fe62e9426684f525b6144c2ea8b79277258ca571c669280512a641b81f1033a055c5c4847f09ea143c5c083d909b61ffc3b790fb0ff61f549328853108a5fcc5d28ae3278a032ca148735033e38fc22a84a9094614c426197d917461994abf95eca1f7143c5c084f5034220dc9358ae2833b5fcc5d281f109ea43ec42d88530faa488c3b497f9034214640d48b8925b62e9c2878b81106e2b8c06e80cb0e6a06742518e98aff307c487d8853265a13d4bf98ba52ff22de49c48b88aff343ec42992232fe62e940be8b8902f60ccc0598a7b25b62e9cbfa84c317461994b66883715c55fd6298840f09255f662fb8a7aa1f75fcc5d297d92fea2de40be8a7b0bee43eabfac5f509d61bac199817cafb35fcc5d281f10a325fd45bc84eb2fb15fd624983852c672e6433497e0a4cb13d4996922324ca136c23f8b88a4cb16fc1ec8b810a1e2e249b28ba6a1f70ccc9b495ed17322e8c3bdc4c32f8d07c60f88ba70ef61a5441b929d15c62e845c080cb05263a8491d914a927b0f3cb19477b8ef62e042828b888ef7498c5c484fb172107c637c97f3174a24fc49e89412fea2e44b3392632c362e04284861123824b9c1a7886710d609743fa876d091606ac0fc90fb03e21dec3ac97f924ca14b48538b89074e2e8c25a81a3034a1a248f686652aa61a72bfcc15703420664b278f36afef3a840c58fcaafeb1404bf98ba5241613ac5bc8ba12fd7181cb3e886910ca200495b97f517325fac97b57f5963619a49b483332cc24efc5d157f38cee2c6abf4c5812fd15fc696a97ecafdf1c849d0521da43a0a8abf6c29724ad5fae2c092ef14f55fa617f97e78d221b1abf2c33b14f54fee42d885910261fd49fd57e3a56e5f86a018a7aafbf13dc9ce57dd89f24e72bedc6810df54feebcb93fb1731550e38e87130b92550abecc81914f55f5ea439364afab184442a88690faa10d295dc20525755f4e33586f0ae830f24024805501f648d29ffd3cd0b0a4ffa39fc14302221cfa424d74110915f3ebe784daafa319f416a57cf82ae4f22be6c4fb27395f2e07795f6a8370cf433e941aa81f0904a0757c9837a0942ba8c7332ea14c3623f84f726195f1e1c28492af8b124c2428386af87043cafc57c187ae201abd8c5bb0dcd537610294dca78319e49e0576d8d0e5db2b34c2bb2cd1543e02a950ea66b19bc99a57838e3a5e0a424c34102d20cbc32797b1109154660289518a7b3199c9ec52458c9e4912af2c0412bc954fe2c2953f27995efe09f95f8af071434bdf86f12f0619242eb9556af7f14342e485cf2aae194c27057bd8bae13822bbc6930aed5eee22a8418a75314349d457b981963a72bdbc5890b0a2d7233bc3430ced5ed638e93a0af6717ec31557b18b9e1bdabd7d23f2f5b08dc18c52578bd6495abc9d32b0b9e20aaa9fd53f2f255eae1b28386af53181c313509f8c22427a9fdc67925ee0e142c093fb09215e9e0ab817ea5bb19e424c849507064b72bd2c47d28455e8e24a849909820e1ab82c5f52e094f069e083e2af430e1c24c579f82ae481abcec5d70835))))) (q (q (q (ReplayFast.packedGroup 6 0x2e844aa892d125e112c22a8521211224bc931893509f224ca496c947125a01d403d841f08f61164098805500ae3edc7488fb903165d725d0c953128e24b403a807b096a3f640ce8deb174224bc23d845924a21c7c4a6866527be24ca928c05b00aa48c674a842d23bd2e867ec819d128e24b4098805b00aa12d422588c70a4224d495184eb129a19945d04deb9fb206744a3892d026201d402d805900aa01e403d8deb125e112c4638521126a13ac9054deb883e116423d91db21de47fc2b2871f1bd5427e8ff91ed084e3a82844d7f72eb93ede28189329bd716cc8fe48c787d2602a2a9c3d529e109ae30897da826313d425a85150a32145c135892f026224d428689551266130c4a6855312a64e846f545538c221a2433286fb10ce1fd434e85811bd6016c02b93c1125a0f542a9819d072a5f549628fb28aa7016c02c80552c5a251c46384590aa520961ca819c826309ac49788250a2e13d4261894d00b6016403c807b096a24cc23f87e712a64e84151893b0b6a1724098857b03391f9e23f84eb125a3edc4aa8fd9033a0e5430781310fce551449d4fd98c2e1a4cb7f4fb78cca1a14308936510ce1fd434e858125ee37ae4a39487127509ae41285170a32145401380250a1624d40b784c304d6067402a807900f625344a385b30b124e1c854426b80b6015430c844d04d6173c49682a309d6254a412c5170a32145427a805b00aa12d46f5892f0a16143c499893512aa11fc412819d0c325bfc226868f0b9e2534151940d12a537ae28a8fb70a2e146402d805900aa3f647438933072a06746f5948e9fb3062c844842721253ede02d805500ae3eb47db84271c1537ae02a861b2f72231a412c68b09ea009c012805500ae142c287816f126a25547ec860d0df62094433879527e137a6852856521152e8e61b86650bd2181c3409591292e2e8c4344c378bd25d24af64c358bee5aba615c0472c39304e6f592951bd11c061178700975326544c9803896db2ea45b6816918265b84611c5070a122f3a609cc030a0a498c5f54bff88e2105a5d4cba916d92f9e0b496e097530d245d44b0b96161c4a5d4cb6d09ea4b025b6cb8b0a0a498c5c14b0b8bae4caa560c3db09b51c5634888388d57016c355438f83be5dca136c14d27cd08e611c838f182609b45d4815f0e2909b65b68ac1186a0cfc1364ac184722db4a0d833d17fe0bfc822868916162b0419d8850978711c4294426d847241145858613071e304c28086d1105659048888ac10bca2f0c611822f2dea0f5c29a923084d70f7c238844c847330dc1368ba9069208e2131c26b0b82098a136cc37071e304c34a8239069a2c2c136937317ce1dac23f8bfe8ed713fc3b583d9046e057cb9d84db06aa5d7c3fd4a298c264942513c6892f21289630682330bf2578a38ac7150f4e21b4b7a84f917fd1cd627593a4871f289461a838f186e1cd42858be70c222ffc3448a29144e21245d4976f10d22db436796d515822f0c11983350b7a427a512c38f186e1cd42858be70c222ffc34484f5090628945d4976f10d20cdc91e85bd02ae49545e1978115812896241971716d91cd6b0d8157071e05a45d48bff186e141c34486ff10ca48fc38ad41315810e3e28696670e2a120c5148a270d2a0e3a38ac50d2655180e28293d284db28a4513870f0e3a30d41368c130906599c270838fae3a2db2136c337046e51543d3885f26d2602461184eb17864ee45f38bff08fe5cea11cc6950df22894b5f92ab17ce1fec3ff8bff25421f543d2876f0c0649645d482b928de077c3748c2b03fe542c58584f50a1a185460980cb285209ac39a826d05220a3c1d6838f045a08e411a92272dd60cc2301c6f90d2a4aac3fd87d517fe5afc5f388370e2e1c542688b0b09ea14343018c2b18260e5406583d90869496637c92ab0e6621743ff87a70e3a30d492c83372e0a215aa37c6f90d2a4aac399885d0dae0ae417a82fd0fee0534a38946f066204cc38e83330bba54ac61a9369301d6026c0486eab0231434245580f8cf2308a986c3d9261a4e6421a580d890629eac05c61d08a560262fb8ac0adeb1bfc3448bfea55730dc9558ba92dea4964b82c50d02be304a92cc6d3186e5afc5f387172a161c6c38e8c2b0b92175c301861f186a14dc5858337046e602442d88532e0a497c5e197ad07c6496431c8c13184617bcb175809846e30ac29b86d326d2308c92c8bc30bea5c1437387a90c725eb2b7ad2ab17521b4c61b96bf17ce602438b950b0e361c7461585c90bae180c30f8c350a6e2c2c19b82372dba1ea43d3970510be2f0c9b48c2324b319e41c2925925ed4aae61b96f516165afc5f380cb15820a841458e4f101e4aaab7ad43f2dea602627a850d2d7e2ffc6098be72d5311fcb545807a5fe4bb441f58058c721b9a374c68b0dd15c7633e86d90bb60fbcb8e58038ca6137438958018c2e5c9e0fe948ea6b708dca15935b245159ee2f6967aac5f1b4c373885b10a65c9cb1747fd8a6a17bc3fe9368afff14ec29c85b0a94b08cc19c9251a4a25ffc31c94a4afff33d43199250affb17a4373431f8c720c7a1b5c57f0af20dacb2b42bf844a075a122c2bf048a0cc27c8c341065e17444154e699cd2418c0c58f90aff739ac38797f99f3a062c736578f86fe1262bc3d223265a11fc27c978f26c91ba630786e8a84b) (ReplayFast.packedGroup 6 0x14fc15f96ae96ff0fcc65e8cc5077603d423787dd15231d6c09244f1abc64f7c29184f08e8b10ecb1f44f1930a174c2ed85cb0a76106428c922f089213c237bc53b257e4d2a278d4af18d511a6af1846909e2578c626865b0c96125429d841f2c7e606c28c8d2e89e314ec20f963f1976109c65e85390a7a0f1c1c383f32c063104a3e87490eb6196c3258c73092a05ecb2795f5192511a6af184f108d216c6c108cba88d3313423445878a764fc2234c65b0c9616c4af184690186176c2e9844d0a72177432e853f0c961bdc15f817102ee51bc93a8d11065e330a234c7450186174c2ed85dd0cba14e429d882d089a349c64086f7130a0fcc0b8817728de329c688832f0b0e11a45f1819d06722a422c3cbdf151e0ce45bf4469807e0eec074804d0b06161c23481431a42065428c8d2496731d2c05a482d8cb6192c2d847458cb6192c68f85b1ab661252278d5e309e216c43a28c4d1a620ec41c48d1d1906176c2e980c3089a197429d853f0c9632e41399705105a4e1c1698b38905b14ec4c88049255620b265ccd31009a030c67595bb042a32e43a982df193132e66988215007e340c0a080730f7634cc29293471a55313632d864b0a4612523a9c1372f851d161c483cb0e8a038c07387532c06329462247458a7214f41e5838707e60e243a2874928fa32e43a9c0c318991d163ad838901861d140088095189a580c0928c3c8e8b030c1c487450a7214f41e5838707e603343a98747016e313465cc6510a7214ec32585270a4616ac9e786c4989b174c2ed844d189a177432e85390a7e192c0b8946f02ee0afc19782d51986344a3a2c5390a7a0f2c1c3825d28aa1d1466d825f19d608a42ed85cb083203fc14f474584ba51541e59603194a1d1401e8c4304be3112652c5390a764c3a3a2c74504ba51541e5804d19aa32e466b8213194a148c66e4cb98a7214ec9e747458eb6097c3a24ca5875e57623a2c539079614ec9e7930f19c6594c63c45b18a7214ec29e8cbd078e580c1c38c4107e600f404a80e3016e1d243a28751019a09742d894551962097c9878cb28b631d6c0268cc5076231ccb278c930b6232d40a082170e7916c616f8cb889e313c466084f12bc6176c1c485d30186115422686f70bba197429c853f0c9605c4a378177065e3454a508cc289e3176c1c485d30186115422683ad2bc6177432e85390a7e13c42d886f702e251bc0bb832f194a528c661cb13167e0ce45314cb7842257e24c2c65b0a7214f468b46f78bb614e42e5853d08324aac1c345b1993a16c40748c41012a1004b8945b18bb6174c0618455089a01242e5853f0a7a192cb1c817519261bdc2d8899f02c6065c6618cb919921c3c28945b1ac72324c63985db0ba6030c22a844d01d214fc29e8cc90b62058c4c284eb2c9e5ca423345b18bb6174c061844d0a7214ec03d807900b24bec4c896f50d7216c24c2c175196e261494597d889e313c432d853d0a720fcc68bc64b252a0e1a278c5db02ae0e242e980c308aa11341d680e90bba19742e5864b08ce1f6c3aa8d1706660cbc37b84f1066e0cec53b44f189e2057c5c34d1781d2119c0ca87db0eaa1f743ad80c308aa4f7c2ed85390b9614f41e48387083213b40ad8d1702ee5d2465c8c7302460b7cc114d17996e146468b5823828232d2c10c53b245d33e669d8cf91a65580e29c853d078e580a697cd2f084e3492c0fc14b27cd58e602b81172c71607635c85aaa5f732f465f80c30ba6176c02b805b1926113497d8cbab03710a42168d1eb0335e045ee56398a7e14f40229638a5e7086c13a92f2b02f09dc1505815812e03b405a5813812a02d2c07c27727ad602e1249484b013100405c525184561afc92857db80a2082c39c57d5802602d2bdcc24f29095e4610481e8af0316142c18238aee7062c62a5749ae925dbe0c2818718a54b5e31492d72ff95d7e6148926ae93324c0c88c56ae0b5c1468f56f5adea32eab82cd310aca336ab7accb10aca3312975d2eb097d570e2ee865d2b855b3629c853b04565b32b75c5390a7616aab66c3cb0b615abe6208cb3049632ba651cca119460d5c64e562d843e0802b15c0c1030158760818090ac07103c1c355e38cb6192c24c55c986765b329b1d36326d1570e945832ea92f0cc41a24be58c0a18245f2549581ee0242a37c5cb0c9605dc37b5455843e4bca9f8c4712c7d4f7e32d864b09294f4eacc8cc499f3189467c53a58ca2197413b827505e94e1e29c853f2c8d4b1666295c919654aae32d864b252b0f2424a52718022592292cc1172b8549461e797fea43b0f3493851f78bd2494a7dbc5f72bd937ae1499128974344fc867824b1b9925562e49602925b0a2c14b88de91db0cdc37547e788fe5252098c7e7026201d402d805500f623b4b22872112662554496892e92ab1c84335895491db1f9c098805b00aa19d4476892f089614844aac6f112771724b1548ed8fce01ec499813100ea016c02a841f11da4e8c496d21d08f624d427b909e91db1f9c4a38933129a12d438e89550a06521c49d9111068623b23f3cdeb00aa016c098892d174224bc4a984b512663edc49a84f7098625343f39089a3ee3a6c21391e69f6f04c41f1892c9bd7015402d8131125a2e844978deb0a0a24ca6f5c52108aa0154098805721112e86238844a925b04c402d805500ae)) (q (ReplayFast.packedGroup 6 0x11a2033c3b10022578c9ef8c79042a580c61e846900a603c44c283f3034201240aa806718a2015490e822318ea092c90d817b027249646374067abc64f7c1e4815500924a0463b8565187a004463c898507e6174c2ee853b018651f412f82830e9223743be80912a3e088c0d68c748023578c9ef8985079201242ed85cb00ce10640848ca5002232242c38c8109e2085c1058c7b2c4e31da278c4690022578c9ef84f118f605140338c3d01d600f41e485cb130a176c20c8ca5191204241f996110e9251f4b1a8c7f18a2603c63844f188d2019caf193df002230f4075803d0792172c4c285db08323294644810907e60124ba0923518a2015c025805b28fa31bc6408749027253ba008d5e327be0f240338ca508d21974325801101d603946278c3b2e824e1c16984c309e1004600887490eb611a42d0c13f024d161eaf185cb130a176c0338587083100462e595e3130a176c03384190a76311c621801127e2312a008cc47188627dc234813f2bc64f7c1e485cb130a176c0338419194a0fcc02488ab28fa02dc0498009002257e462a818d0b42015cad092e3022e329a2d0c53b0b421d146294c55a7be578c29d8c590e8a31546534c59ab66318262ac53b0e8a58246924c47abc64f7c1e485cb130a176c0338419194a0fcc2348049189e22aca3e8cab18d20154b0492591a6a063464d4c4380a611a409f803f076256c44fbc5cb2bc64f7c4c285db00ce106408483c90092085c108820b13ee311cb138c4293ef578c9ef83c9130a32941f9947d270e33349798c58915703ac05286f7a8da58d2033c8ab02ea040429f85392c8e578cb0193df079211a4024865b0cba1bdc07989f71906333c6548055013e4bccba080a525c6336c681875f0242053c048822900ce34c237bc8ab02ea11a462a8c710dee061c62846f78a7e14e4b2395e327be315463a960319061bdc4c283f3079211a4979974118ee31ec0288205028a568464083ad2d81315608095e327be315404f9741274a035a62ac8ab02ea040429f85392c8e578cb0193df079211a40248c5b246a317c62a8187192214fc29c96472bc64f7c0808049079248d445581752c0632a432e864b05a6174c2ed853b029e5684048844d0452086c64f8ca71956109cae24c5588d204fcaf193df0792317462a8c6318b2083cad08c6100a60eb46584c5f88d204a462f4c5b88d2015c62d8c5faede5dca62dc46918a6061c64848ab820214fc29c96472bc6580c9ef83c90092174c2ed865d0c960b5463e88ab2e8248d402b805900b611346608c5b192e314c21388f698b711a4af1898507e6593c3ae876103161dd43d78c6518b2316c62f9485198b0cec2794cc188d2318c0c58c98997f0eb43974cbd87621cba455d5e308d2580c45580f3197922aeaf193df18fa11a409f853f0a72591c09387590eb6580c1e4853b1a0209cc65e930f115532f668183531a2522ae2348d192bc61bdc4c283f307765f6c455951b2b7131f6af193df02020f24234804918fa32f402b923519a132f62348c7d18de334423495e327be5d040c58c509977080c29c853f03ae333265cc0fb301d32d66cc8738996749c405b4be397c60b8cad34cb1822257e2657c22b264932762e985dd0a7614fc10e820125020b7408493f49927128c25d4c738772119c95984ba98af0d5c6234c4d81e203ac6224c4189464a625f1c05300a233625bfc70f2d7e52ba509c66727fd27de07995ca915714ec29f8739199a34041398cfe8def00fc0208c748ca333ac1ab8d028b43326c1d88c968a7b027c053818089e314ec9a586f72f02164c5b2446989e211a429293de88d313c423495e30cb6192c62b85a1079632942d8853d17c612522d8c6bb2d9914f6af184f108d2315c2d083cb0cb6192c29e97ff0d72125229eccb5196631cc0a0853d0a720f2c1c380550092176c2e5853f043e08946588caf0832027c01c810d024657843af45a18b42196c3258521092916866628cbd077631cc2d88c4101de19442d08141028632d4ba08cbe8b43168465792f3196206b40288cc50422010439c8759115652ec64e48aba5e632c407d80a72a31194665e85b1188203bc6398cc507761684657821100aa012496296af115605ec92c8753192516c66398055009214e429f853d013e00e408685b10282050c65a8cbf07925d041c38cb3258a2dfa2d8c0550a7a14fc024809f007204346398cbd198a1684657865101ea32cc9798cb1035a570412e81230eae1d04a8f85b08ca333142d08caf042232f41dd865100aa14f429f8049013e00e408695f918e5194602985b08b43331402a80490bb614e42e5853b0a7e14f46268cbd077632e465a821718e64e1c4c2803f028232cc962841901ea03dc04f8039021a194465f85a10d3257e4509978113ed16861e48cbd196603d49628cc50776012429d8cc1098e48bc0488cbb0432014cb7a85a08ca332d466286510c9612d434d86c719834b1411c4cb98a7214fca4f4c6b80aa01242ed85390b9614f41e48155070e525420c4c4d80aa012432d83c701fa3134111959701220554a114c4d8a761d1465d83b12c06310401e8539196a4e1c9468cb3196203b46398141024e1d64bed44f188d213c46644be3ac060f1c6528be3188232cc07685390a7a0e1c1f9925118e632d40a080b90e921d6c0934be38a72) (q (ReplayFast.packedGroup 6 0x21de40f85f1108a283444a887692bf241c2c98910912b22e427587e71129228652289db1746279a44dca030b2628b243bc89b189e19f444148478cce1a04a43956b09f2211c95b87351389207e43b8c51113621dc0248493096a020404188ab0b6a17c440f88a090ef012424984b50cea126423e8081010622ac2da8c51141a17c4340884500fa01142fc82a712be0f5c40f887713ea26bc4c486072efa0a5c9f1886910ce20043ca92ef0c5a12b42cd859d0802118c3a98d58903f28343408667103e26e427c94eb14221614ab48854903f283403f807d0102020c40f495f941a01fc03e80810106274c4ed881f8bb6521a2f8c845141a01244df85f113fa22ac33c8a39093208e4241860710c227822f8c9bf108a283402280490a6a17c44af8a390cea314424c823913c211f430383d7103e13e49b28865255a136c0ab88b1030208cc1a0894a92bf21142a089bf07e62834334895f2fba27824afc02309065e8c33e891890c30f5c27593e2908b2834022804700920204041884512de492443089fc908b28340238049108a25644b188ab2c2a19e44ba858112d21994303895d8d0201242498499096a2574241869d2fae257a4acc6f900fe01f4022803b0046011c024808101064924249841708aa148428a84710b6a27d44d7839f1306375cbae920f1e6e474c8f6813f01d61674a654845941a011402380490102020c2a0884510c3124c20b85210a2a11c42da83e30e8a218490747458df21d144bf4845941a1a0462b84b512b22114ab5896892b325745069223255e256493189850dfd315e0248492939b0bfc4e64c558cfa19d44904c43a8d20ae40ff86970fed286e501858529d6286a522c9db0b26274a506c0470102020c6219367147e28cc5068a4512f649242da89ed808a012424984170a42145423883e313da1d149074a459886249c4168c430092249c33e8a45266e27b2522cc4314664d9c51f8a450cca283403f807d0102020c1eb84eb0e6a216442987f5265a315431e85db09a53156493867d00921a7434f84b505fe125c32f975e941b01fc03e80470092020404185810b2658545064c51890601244a04c4b849a42d2621c0491886124c6258c5118a71434b5c4c51808a008400f9360989f012499b4c4d8bd21baa625c5192d71135e2fa84d6989306540c88f60988f38ec0c98df6988b0d140c14c438092124c62185cd0a2e50fa621c049187f192461ec653093130ee1eb926c97c73f44a3d8f5493ef051478049cd856230a24d1c5ef0bee22824c4c9af09f2274a4c2c95d09f2257a4c1ca0d0a0626224bfc9a70a06260a3a2c74509f213dc4d14745939a13f44bf45db8bb6024427a96b90e8a26144d1850513992616283850912fd1d169318744915719ccbd9482d86861df633e82b12eb11d162ed809109ea5ae43a285010a0e269a3a2c9ed09f627322edc4f52d72015402d85db0e8a269493083e913de13ec4e7474589ea5ae42ed85ca8ca3016402b865f0ca60bf2325c05900aa17842eb82868bb7176c2eec5070a1226022edc05b00aa13d493083e90a0e14044d545cb8a0a273a2d8d47d084e4b422c3c3bf2f5514fe260852f02f65c54b0e44f18d2a4dca234c4692396109c8e34469885a10a48e2410988e25262033c27701ad004623495e30212580c0088c4d00ce26141f984f10eb21064b27853f187e0b7c62444f188d2019c09f95e327be0424b018011189a20b42788581007e0f24024858702aa327466f8be30e720ec42908d288b0f04249ef8469034200442908d0a8a7f00442348c57188913c623493df0022068429c853b09e214fcc0e8d0a8a7f13c423480112b3113c69ef810924a2148469d44198e8e1d6465941098022578c4c285db0b96106408485870a7e13c46988cf30bba084c68344f18a7e004427885b1042e085467144f18a7e0eec27845b18a7e174c2e580112bc64f7c4c285db083211a40d0853b1a1616c4029804d0a2e48bc22494af18c116c603395e3021211a429f85cb130a176c20c813f00220fcc0d085b119621d4c32888ab194514fe2e585870212578c4c285db0832192c29f877d0bbb1d1402983ad13ed14fe00893df2bc6174c2ee853b0a7e080c66f8c6b2da608024fbc46900ce04fc6588753195658e464d477d8c961df41d6805327be05542e580110b0e0424af189850bb610642348067027e0fcc1e48049017e4a0465d8cb10ea6194465088abac7232523bec64b27be05542e580110b0e0424af189850bb610642348067027e0fcc1e480490a761d1405f92812b6a19449178ce88e8b578c9ef83c92b42349a328c03f0776189423787dd0eb657f2325d3df02aa172c00885872bc626142ed84190792012429d8ceb1a62085405f928119b601442d883b1245e347a2d8c4692bc604242e589850bb61064033813f19621d4c65496391931161eaf193df08d20f240d085390a7616ac35c95a289e311a400886508213004423480f301e233aa033d5e30a7648bcaf193df130a0fcc2348c851902019c641801118f203c41d6810908de1f6c3aa84f30dba172c2ed8419079201241ab8c7b18fe32340aa85b10d7a1c8c05f870f2502321a084c01127be31e429c853b0c4a3234c0e8c8880cf11a400893df18f2019c644925106ae31ea033d5e3130a042463d847900cd04260088c7906ae) (ReplayFast.packedGroup 6 0x4f8201dc50f073d007e03f882d0be200ec4628337003e0ac461482ff26a2238c02288d701064d8a022c07f105a17c401d88c5066e007c02380492a1a179404187450f0e57b201dc03b105a18ac444403b8c56007c01d9351116100ee022862b10de00ea022c07f003e011c02485e52a1a268a01dc07f0cca0cdc11b862b003e011401d80472bda43ec42c885310be1e1c3fa925f0f6e0a441478319055218fc15582ad18520bfc1ad869f0d420ef40a3872f0e761ce43ae87770e8e048c0e195bf1aad18ae315828b00fe0cec416801f110624e44e69362910718ac117828b00fe0cec2fb801f0f0e57b49b4935113f91e1e00f885310be497c3db831906b20aa417f8c288c57220c0238049003e19f42af858111d608bc145807f067617dc41686cd128a24ac305862b2ae620cc31a92b70f0e30d4aae86ea9107007c145807f067617dc441889b0dce217c15887b72b3e30a244dc01f00fe19949a882389107011c024801f0cfa157c2c0828b00fe0cec305862b2ae620cc31c97ae905b254400f477d90b61baa041c5f1125a20b4454407f803e0ac461482ff01061df419985f111ca19f445c828b145a182c03f862b010353a41ac407f810617c447282930106280c2f385f111ca182c00f93671472199c44d82b118520bfcab08685138901f6216913080471a3438f937280431a541a496be803f24442f888c1052601f404082a50046249c00f80d7004201fc47a80cb1cba1c3c72c850511f501fe00f85f100fa035c01189270c3a143cb5188ef00fe220c94e407f91f6020c4908023124e1c7c48c9263120613ec9cf40218be2230400f807d01ae24441498081054a008c493807f0042393c06588f502663ddc0cb850f2249220e0118695124d21f634a83492665218688c8da7049e42e2416c5f1125a0a4c43e47458be208dc119887c88d311a473f8e81084a39f2041d3671156008c2f8807d008a020404187450e3a239c5058a3f14660a942da860b0526164cb4d89ed228a3694201897a8e8b17c433b88c10be24cbc33b88ab0102020c48c8883051616d44af914c80474d9c01143f986660fde33587210de5008e01183f7105a24421fbc74507ee59bc01188ab07f10fde3a283f72e961a244df43f780460fdc4a58919067e1df21fbc2390e8a0a4c01188ab13fa17c403e8081054a011c02485e710d22004b4b97e10f1614d411b979b12321df445883330dde0fdc12b48478bce184c92e92d525fd008e0118a2d0e8a0a4c011884726a22482423c02314721a040118a2d0e8a184cb37974b14062484434867d100218ae02380490c56157c2f29670903f100489547e78cfa496a1fcc82d120d0fde1e980450092106c3f383f907ee207a3f3c34311dd1d163a2877d004617c447283430e8b17c446046cb866e25a2011c0450076008c02380490102020c36587e7189e124c9b38745108e492420b85b508aa11c429085152eba0e7c90790d31bae3cdc8e9813f23da084407594ca908f012424984b50d961f9c627874526ce237c303804712de19944ae94870b0258544b147e78fce19bc33e86cb11be012424984b50e8a246433c866f290e25644b14745808a01244c28bff0e891f9e33c866f11be01249318493096a211c42987e7244624c2423c67d0cc62284bfe46cb91be211c36586630cfa19bc33c97fd0e6a2184450c333008a06040b4948290c31b7445089e08d97211c46f85e90c0e012462786cb10c22334bfe83330932197cbac8902919b19949b389e08d97313c02489a709d61cd43758665066626fc47d86cb2eb1211e429922300924d9c4668679108e23449318493096a1f9c498c9bf255e26623f3c853244621643fa88df0df201fc03e808101061a04bbe956b0fcd211e9b388cd0cf2237c30388610dba012424984b5137e211c4d748cda6ce214c91188df0c0e17c462788d110c22334bad89be91a3214c91185f111a25d6c4f048df937217c446f861312621b3c43089db189e498c33c899313ea0f5495788a923ca21a2365c65f0d9525a611b8a28926322a42f88047122219f446f8969249227d4334936b128a496c159833318520a2c49849518cfa4d72498c2ff26c523ae02380490bfa158244ad26925cd21de3038628908b09041a39528903f012489647fd8c0e4bba35fc69129d607fc35f952705f11d4e02787528fcf260c4d745f1a6ce207c62a8877108a17e440f86630cfa1f9c44a8853244619e42f887fd24c6240a44ac6e7067223aa3feca0d0d9e225430883d5255e24c44d7823325921ff244aca0d00fe01f401180810106176cb2c8855131d1f9e40f867d0be2240c0228049092605a40bd85192c3517c640f8a0d0be2211427587e70cfa23ea40fca0d0be21a044228895103e19944ba84eb0e6a1f9c42c87f512a21a7c17f82b9185223ea4a8ca0d0cca1a0403f807d0102020c2ed895092eb17c440f866510ee25d4a01495189d64e7491b94a71261207e6278877103e28344f38989173225424c4c81f189e279c42283d70be2271423f8a0d09f21a04a34815712ff136c399886b2cfd25d66278a0d0be201fc03e80810106214c91185db2efa276a44ac049008e1604b0a8c4f0be222544e9858529d6275a44ac049008e1604b0a881f141a17c4422889509f24e7c50d48958092011c2c096150be226bc2c294eb1369)))) (q (q (ReplayFast.packedGroup 6 0x95618f825504b222bc1fc94e7122d0fe62fd8239101227ea12cc2590e4259149d088a7113e223430287cf101a205491187cd080a223c0119263117a22649b2889284b30fe445b85f909861c84335803d00825fbc3c489f32646152440b878f04b208cc1a089428a93010402185490b0220723c4c03d00820a5c12887890f0a1e343f087cd0f9e10149118605130e008c504868704f65d2c49b973511a922de3909645007a01044b383f9052e09449d0878912c21f843e74255946e130c51b831f007a01044b280231486498c4f288b7138613e423f8a2b052e17b442a886910ca1e2c956825104aa0cd411685c5129e5f3c48f48098f9e2024ab347cf8bce1f3a4b2c99d063e25944e189b50d22275433686c10e3e290c51592af10d21f2c20292f712e5275650085831455101601e804307aa17ac22c8404936b16044b2c99d063e259452189c3131b26d442749658e3e511c48f490b8f524a84a4448db872a141474448a5a7124ad4203c03d00860f5c27584068f9f010402185830a910c7e18f8a1900861f3c888932313e22294507871d07ee288450b8607052e5a6a3e7c31f14320d0c48545c38f16094218fcbff0b8627544b2885b0f1622942fb831f131a00f40208259046608bc0ce88db1216310c37692531441170e4b2885b0f1622942fb803d00821f3c12c8233045e06742e188da92cb22942fb890b12ca2754a9c87cf0dce19942618a1692cb22942fb8c4f033a0ce461a86eb0dce27c4275866512ca1dec50b4c4f914a242c40c8c43867a2294021803f09d6259419d8c351e0e0e144f84c358bde4da49858878985314341f1477d8f961df218fc31f141d21e602080430cd2152a3e7c33310f20ce4514819c863f0c7c4b287cf24c6275218fc5e907be30d40ce8c2913aa229401e8041067208cc12c87850f16497c42d831f02ae58c261acc4310b630d4a0188a4986b0f7c2f480110cd227c42fe898f114a236c61a953d1881310e1ef80111002310c33489f10bfa30d44c788da98871e2c40983df0bd2010c00880410a9627c42fe898f11b62294620c03d00825e1261ac60b0bd24bdc2c0977511492ffe19d88a48f9f30a40ce85e9007a010402184eb07ae101c3e487cf0f964cb43c7885b17fe1cd4199863709b2242c0ab82b3065e2294116824104aa0a3446d4c2998520ce44524c29941e17a401e8041114a08cc12c878b10b62ffe9b486eb13e213ac9dc8964974700dc0db840b070d2e66970981496ff52143ba875d2c9d007e00f921c95df007cc084ac1803e5c72355c01f0d55291600f96ec9093007c4244a3f803e4b7251cc01f2cc928ce00f966a89d3007c2744a2d803e49ba310c01f0c41122e00f848a9453007c69b4a1b803e4b1a508c01f29b5058e00f81628873007c21c4a0d803e55da505c01f2811280e00f940693fb007c92249f5803e4df2186c01f06191c9e00f872693db007c9824533803e14ca4f3c01f2629278600f928093b7007c93f4039803e00e2048c01f0121275e09e8c40903f275c40f913907fa44b240fc403103d275e6d08d9d07f6366a4e9c9eb1392267c3f48a1e939b092c4cc49c59b6a092c86049bf803e570c4ba49b98dd226d697692ae935f5c0cbfe42018c3e185c10049a7827a128c2138c7280bf00fc02f493180a624c2473c18f11cd0c7e2fb831e883303ac20c49a389ee4c324ccc0412575264e33395629183014c460474588b21d124c7c6db281d24e63838b7e86d7175c1b547e98c1e1fa2454c66712710fae07e88a881630fac05842ab8cfa0aaa4c4c33b1f6d019e07d8066930b0d1c62148c7840a339a240c4811581144628888c69307181c577497b8cfa5cca4bac67d253525be33e954a859f19f416749698cfa53424b1c67d27b1257e10695e48b8f1b442e3495d8d2e59d24acc67d21f925463339564929717b4aaf4945a0e6448a49ec6672cc124e6340965e800704f400143758086532a023c64d2a9900561fe83750e9202dc0048015008d24c60798cbe925b41e48e0818f1cf50fa617e82f5023659ca0b6c67d06160cf4b99953b02664a420b5c01f02da175c1f4816a92573f1c74e818b2145249e1a09110889b17242e7844c9243016c02a80571bee109c7ac4919821e244609b9520920f361484983fd20fd240e0ea90ae91f717eca7348f5867e4442477c147028a1a82475c6812ad25dc2473c05b00ae062c472cfaf084e3ee2471c05b00aa425471d84272115237e23893af08960064a7d4447803e02fc04881a72fe90c7e1198339063e1b9a220c4470882178a041c01f00b60e7c982808285a719f416948d7829a575ca6248d191a2371c1d78dbc91a30eb41dc8dbe8faf1f5c41d48cd849a6052462c01f127923061d882ac917300f465a48b19b5e376434d8dd086ef0d8c1d5837691570d8cb0f48a9887603623e9c089010e16ca217c5670fa610ba450c4830929226e0d3817a911319bc24a488387660eec8e4486f807e00f46aa482d8a06521a3c3c60910021f5422c93fc8e8b0f54304842e8e63007c32c873119dd18ae1198335063117c683c82d586ae459a156c04128e9035633e82b705a902c612180d501610aae19f925a85234cb492f911c84e7007c048923504521b0a041c39f1c9a0e8c2b6844e80ff0bdc13982f88093007c02b9302808f010c1fe80458766) (ReplayFast.packedGroup 6 0xae44768aa7113e2ad42238ab7153a11fc27c92db10ca21e434b89011416180c5344901a56e4ab415c924706620ccc0ab8900926f21c453c816d82da29a2480c4db0b721b9a476c1690e4e0cc2438c89f156a111c55b8871154e0cdcb2d487191da111c4388ab691db111c55b889f156a0cdc91e815714d222de33e84832c62481c1f697a2913f227c1a18a68914b0fb41f78038913f22dc991882b0b9e17449238a790f5a1c8455947ad888e2adc55886070d02564443292ad10e2227c55383d70f5a057c45284db14d2145cbd2489fa656145ca9c8a688ed30ad40eb4447888e2ac43b48aaf0e3e2acc2c4889f0e3a2ad433286952d7e2a3c47696e7109a1e944278a9c91db1a5444f88ec8ed3227c37c950b0a1a1da4553489f92022a9c1a48a7902be0d2453c84470e3a2ad438f8ab30cca5104387889f0dce214c92f96dd069a294a480c4470e1e1c24451932b09060fb45608a6891db0bfc53482b105ea4a341694893890625ba223c83714a6224c559844714f20d242688ab1054216ac4768aae888f20dc5298447156a13c4bc18a8f154e2a74464c47f0ed5111e22384f10a1a2a744648aa691272ac441b8a530d2a0a4c1508893069229e44808ab5066e510488c883d2d2e0d142c086c38cfa0c2c3614901906e24040118a8e9203294c20f80cb1cba037c06e802f010e29a40eb830b2dbd224e41b889314a5111e2238699280a2abcb5c8a53156216ac15088ed8b120a4c8a648d5869253ca223cab3275a50ec9518ab114a62a3c44f8447069229e2223c293046e50ac9ad8793154e48fc95b97832f5a111c55a4769956e185c46a8ab511da2a3c011850f15661994a20889f0dce2a7442c885308fe13ec342939f0f2a1da454293af2d4611c41c480c3095612d429581a12b06066c0af8a7891db2adc46a8ab5083e232454e48d58e3a2a7423f9559151e134441b834914a61dac53c48c9951e232452980cb0c2a0f6427f88d50ff61f54400843507120e5455785770b022f6c55848d588fe2a3c1ec84ff09b6055c0af8a79069250cc53448c988fe2a3c1ec84ff1192136c0ab815f28d229e2464c8c915661994399885d15622264bfe97eb14f1232638f8836917b0f5c26d48b7ac822a12453c3ed1581229619b8ab514d25b54542833307ee539c5598ab10b92173c2f286812b22181c4348867254220043fa88a514a6229cbd4887708aa11641a88a8f0d46112425a85870925229e2c0858929d62aba452c2932e56522492b84550186113c547489f913e29e419b8ab514d21c7433b489f86665a2244cc337288257b2449c25d15620a846f5488f8616506a446d41b111a0c2c559488d8566528c28097d1251a54940ab8681111a2ad4b6a8a8507ae25fa446c6810a02506c17f8037281a13ac37f8a8510ce1fd434f86a11562160425a8589092653fc55783811c9a15f243ccaaf1562219c3fa86652dce0bfca0d8a6890e7004433048718a0214245539263151d017e02f942290770ac418582d2903b199c3f087f50a8e1a7c0de82ff059d205eb4e8868902b181c1198297066a09ec36294ab10625ada406c85311d92026112822b05a5017e19e8a02801f5e5424a400d8c1a181ca1b400b801e0034005800900be530a3efc3870cf212523e7c03d01da1cba3e6c5eb10025adc40347cb81de58d23e4c3d70c0e4d94b3188688f0308ccbcc87a90639192e14b828b15cd05ae1209469068e192c0b5477d8a7219b433046e58c8a0c6a362c2330c0e0a5cbb196868b530f5c39a84eb254d169e87d85f7153d111e31c97fc880b0864b78439793ce198218fc65328450c3642d885310be4a8492f973084b31b44be042558bda3102002c255080a00143be406589d65172003c1a70121001618f8005000e27cc2f7866910f21f8442c9403114d001e12c877b12cd001618f82590bd2130c002880d0f0a21e4003830d080e0192186c33b00cb124c1c2888c800f001c19d889e800f101c44f4005863e010c01f8007000a1c7c99a8063279e0f2c78b4005a446181400293651412202445e4005939600142c189ac800f488c3028259000e4cd497b897926ca256a003c7df04b21604002800700c6008c38f85a70b5216042618043007a0194427887112ae0e1418680bf1b7501964ad803d00860e146dd8873088d0016302800480c719bc261871f0d1a1b12003c9792772272c42789a0800b1f7c9118007000a019403186872f164d94ba5883f105e0e5c3c081e8880f00f4020829704a1096612c86050bea101c3e484eb0f96216c37283d7265a18dc269850109ea1f3441d87cf13961c7c0119335275a1604b4b862708b223223e7c5f5080e1f24996926484b3096419d88a68f1f040c23d478d878e11ea3bec40504aa1df43c4c4c3090622223bec4c30efa508c480477d9202130c3be89d10bde19a443c87e110b2500c44c477d8926197c18586710aaa0b4a301c33d137d170eb338ac08a930e5428291ec880b095445785f7063e10144ef85490cd227ec4de84fb0b8622944b645c3a7724bdc4cb85810fd1152612a88af067600f402082392ffa0a5c2e1885a880b0954457833b0bee0c7c9318483132e101434393012ee218e44328917247e5c5c3158948880b498c4cb831f007e28f428689bd2cce0e5428283a71e390fe61ca860284b317d4275877d080d)) (q (ReplayFast.packedGroup 6 0x1c8c3c6861d28c922ce33e94230932148428a840f214e3f7ca4c81951c7d22be33e928902fa197c05092f909311fc6b6a911129bd1e8603c81d68acf00444b742fb86ae001c312867d05f653fc363875f053a159a3afc2fb1d9e3cbc2938f228acf08540a483bd0d364d1c3f88297115e12de459872e85f70bec29185251e510bee76685211dad0bb66b28d5d0a42357a003c00705da12dc82f8f0301e204fc093875d0e960a5c149829b22ca0bec7c68567030a40022b3c17522fa36b40c682d1288645fc04a84011cca58248ba42fb9e0604fc093875d0e9603c46848d070ace4004c0a81871b5a399407b809f2932035c00c827f04fa438420582fb00a245ac8ba83b31961159e781813f024e1d5c3a081751b5a002c4bf94c105d607a487044b785da001c25b829705260a741ab8ed52c9e1d7c3d090a920ee04a41098a8f02760d0c85085671fba05ec18281910d3238f40c98723127242922b3d64f0eba1d2c3ab874102ea362405a80b92982024c04a84012f2238f484b903f04fe03f406b44b784260bb41a1800705120a5c14993d306ae41dc7b18ed50282049c3af87a12152331c33e82b105de0c14330869909061c8c1a6927914a213ec52742ed800e0bb482f835522a90bb6b6880078ace01641768f03072e05dc0b98dad200245f40768111012e04943ae874b2b7a58d4b05824b080245ac9399175020e0f1c003439785624a22176c56700b219f41098aaf02760ac41699289036a05dc0b98011052e0a7455b964f021e1d4c3ab875d2a461d8c3a5812f156612dc1768ac105a256f40498cad072d2b066ec85251b9d2ade75f8f39156b064c28f8f34955f159c158928902ee05cc5578141024e1d7414b874b15660bac54e4ab39b7260548074aaf8cfa00446458eb505e2259a54ecd73302a3d222b3c289153a159c09482b105f24a2432981732846400429181930a3227ea2b3ca9d02520a2451e813b155e593c08787570ebe1d8c3a087a1052e0a4c14e83510ea62acc097830503de1a2c1c684b70c0a159ca4587a5109a1a7433282b105f24a2434a834315952ace872817702e6365c7f4809705a12ac62929422955f2a7409482b105f24a24348869506861c8c79c4a9d95623ad46458c8905622abca4e8aa7153a3ce2558c289147a2ac40a08351024e0a5c149829d0eae1d743af87590e821d2c3d083050d322acc36b8aa7156a00445574ab5807e3dc47cd805103d205dc39c94c11ae52ace1589289068605dc0b987231bb256f48144ab19a0e34248b28f8d155f19f41778966954f1a5415882f495232a443a44a9d8e460d0cb269578951f3b543a98f62950b28243a44a7987f657aa063c3b306c6031a534d05d209a0d448334a5380a201347134a4380a6014481d4a3d947a290c10a820721c1290e51e90d70416441251ec209042e084c86d4a37a1c6081c8834a21876602540634a198aae519226fc5e309be24fa50bd4f706ed283e0a786aa9413085cb8749fba20645cc312917e93e74854b2c93f3006e5a024f8c3d72d89279679f8fd1031638624efcbe3030e0614701496193aa25840c281891c1927564ea8961188d27567098f3b032e3f6a168c2d1016927460a095f89397272c4e88dd307f636ea4e8c3fd080247424e5d1cf1b9a100c8fd49c5a13e10a42128e8c9387083c10990b8937b0ecc00a486190c24e344e249b5aa0644fa4d6c3512335268e6f98ec103223ada4d0c37d0071157e1bf855e86730ce411985f7300a0c624cec15f265a497ca0f92288a7719f429d86972a91231629685290e63054408388c489ab11fc27d84d48cbb197439842c78cfa0b1a00fc055003d1ee6b27875d0e961dd40e581c900d25f523a3c3bd042e1a6ca30400187f60ecc07784670fba1f6c3dc87470002582a4cbc1b703a91246327865f0921261e0a1814702923b1a142c0a7015a0a124bfc03f29910e6e251813d00a600f4077951728c248843e18589073525e607c95d3088a5a324b9c555251925b61cf93f3090a125a4b3d52b2af1259633e9414895b487c1ad8139028e12b24b0c1871891256e950945a92af385c7e7818b1e79253e83e84031b0125261dc84be928703ec0484937926e35740768eee926f03bc07a8d589203015c02c82f2916f016410f80909147181c3098a56913f182c304860515d1226623a8473012122362e785c900aa016c22948799b6621e4124824f1b4521e66258d908f5b3fec80f86252051180e1ca89a28087010c020803d1b1d111e7a3818b1c4105b654e87ad154e21e455a816d0c0629e402f8323088e2adc23f8a69111a19949df8ab290f305b43018a7900be0c8c0ab8447156e228c42483f7154e2acc34085012cfe21949569641150a0f5c26d847f153921c633e82b3067e443202fc60314f20ae402f8f9115691b7e2dc86370dbe134a02fc447156e1eb455385012882180c53c82b910e2111c55b816d068e294c30988a306e62acc261805f14d121c63018a7906665494a518a688f5b180c53c88a3148a29a2301cab10c06219495b887115661eb444c8ab48f5b29a433b96d50f5a539a438c871156a2ac4301886514d24adc91f9457289e2a9c0ab88b690e31c8433b8a688f5b173c3d68a848c07111c55b860717022a720b6c60310e229e444f8ab50cca05b45594603926e2acc451887114f2) (q (ReplayFast.packedGroup 6 0x31447514c7785da0b7478a4c758a7e0c4400382d505920cf4a9c94230926121424383c727e61e341c380e101fa040c2a0817b0bb62adc62181270eba317c81a8f631b12092c3dc4c5f988600fc10a81eb210e31547ac4ab7827e049c14b829b0eba05bc3a587750126072c05a8d69031635122edc455159608545ff8c5f156e146c75b8f2f1e42176c76f4ab798822ffc10a8c73156e3cac0c78dec956f013c55b803d13ae4a642508f1c98e73acc0c78dda956f355c6ad8d530bb701044eb453f8622001c16a82c300ae05342ed83cd0a42145423d808705c60b9c16f87f70a7d176e0a68477abae508a188c00705aa0b2422a867d07e64bdc23c84770bb60bec18884b50a4205544f0840d05da2adc63580ed1b1531ae8158c6b18e3423c7b28c6f87621d4a635d02b151e40d46c4903f035a534a55bc0f1027e31ac09382970eba37643a5944285db0bb476b440da7e60e7c1b6c36d09310bb60788f391e423adc76f82ed1dca0ec409c89cc8623001c23c84770bb605ec17d92f707e619f400882d505920cf41a1953929fe508c249896d0cae121c2068311053a00fc55b821518d6310c093875d03d6421c7ac95df205d31ae10a803f027e049c14b875d02da1d2c0f5859528861d4c6b64ab798d640d47b1908d2136083455b4c6b827e049c14b829b0eba1d2ca218c699b9e370c6b98ab7875e1d4a188c31101e203b46aa431195962ffc10a847908aa19f462f8311156e3c846b28eb71e5e319601e89d6956f2adc391431188ee11e4188831318c758340b74ab7a7662ada62fc86f0ebe3a9c76589d7809e275a55bcab718b730d46f34acb9daa3ad47968d631e3e3b740788c41009e00f41d784a3041a4a622edc47708f24bdc00382d505860b2433e8175017a103c249849908d614840aa85150ca612144f0839f05f6317c06d85db2b1e316c0788aca98b7085462d813f024e0a5c3ae970100bd316e83d8c5a81b7015406d96ef13cd176e0038155067a24b463085db0e26187c183887f0a7d176e1a783070bb531864b0902498bf3b5c75b81851d81317675f81851d69316e3a98f6498b33f340c58ea298af01ac02e8c4698ab0ef43a94c51831e062c7e44c4f942200e40da97d09897063c0c58eb2989302540c7818b1ae1311e62181270eba1cbc3e780e71a85310e0a181371eb9310609c81471d6130d60c58eac97ff0ef41d88f1a937f05bcac489e7137d2f8e941909b211a0ebc5474ae983163e92565c0e71c7d2b0675b818b1be52abe71e80e7151d0b5600382d513f6060408381510a46607ca9c94ff2846124c32f8487078e5f444f082232c1a024417e816f068e21fe14b829310fd27ee08381510a46508c249865f078e5f441118575ac1a4be216ac00705aa0b1c0aa818302060f344f0851505f615d44578215052e0a744fd90411eca2dfc3a990370762088c355908e93f70d547ce89ad831a46a2457d0a906aa46aa2bac2d51dae0d5478642fb860e012216ac521058f060c0be80a125f2124a0f5c0531979001e33e801105f6001c312828905aa45c48bb8d0503d62ac428f865f0ca627ec944896702e63e240c98ffe83d7001c31282fb1dfe34148bb82150512415c9c5813f024e1d5c3ae87410e961dd414b829306aa45444578dab0016510c05a897f0806004c1de83b10b1645a424d81eb22de45b424690bb21be48bc2ba82c6915f0d0c33e81751ffe061c0c48e6113f624e428b97e70e450b5633e801105f6001c16a85270a4614746868f0529fe45ec8c08967077a3e3c2b8c10f0942576a16ac2fb000e08544d6817b155e22bc8308f051b5e04fc09387570eba1d043a5829705260b5400580b512fe004c04a858b03d6399c87180fd0ae122be17d8007135a2abc0bd88af068619f400882152836148428d953929fe508c24986c70cae197c242872305a652cc14b8ac115962ba482c800982860ef4093897f0eba002459c4ae9801604fc4bf83bd0b3645e455084fb15552b2e55b8efa958336a455bc70d127d2abe07880ed1af926b645781751166418480181871cce526423894ae91670d0c33e852129fe508c32b865f090a2abc16948af915e060a1dbc625051237348cd88cd0f590bee1db82fb0282049c3ae874b000e18941448ab715822b2c6e680ed135a05cc45987ac935b18944d64acb8282049c3b087bb268e1d743a586251562149432f8dc7251203b40b988b320312b0600382fb076e2adc31281772512197c55889ac956f050409387610f764d1c3ae874b0a4e148ca11865f251205dc0b98dd1204603b4459c2972b790ede17d8141024e1d843d787bb0eba1d2c1ab8007042a18949a383b7212249ec84984c30a2e5d74459834315661c8c6c080ed0ace1234943907d0f9e0024b054ab382ea3f5c26784ed07e652640ca8e34916718941a89064876f0bec0a081270ec21eec00393470eba1d2c1ab8625076e22cca1184931b06197c24283c701da0b4c559838703a20a5c05a8093012a279c02a8e36956703b41f98297017122ce0a081270eba1d2c10a85211b1603b414b80b50126002404a87cf1c7e0ec41f5908e876f049c3b087af042a19f4457834302ea22cc32b865f0ca612141698aaf214642747ef8515091a0444bae9083099e0edc27683f32932563c71f80e72bf12abe08180110a42124c363840f2966) (ReplayFast.packedGroup 6 0x3b347ad903101da14fc3a947b9800e036c0e4893b2bea273410a862501e2060c1648517155e04fc09382970eba1d2c3ba8ac10ea606342ca8dc90f72432a560cd6f1ece02d4009849a955f1894757818d1e492736078893b0392036c28b95f5139a2abc09f8127052e0a6c3ae874b15761d4c0c684612886375255dcd7330123f12557ceb5031a3cd24e6d1fd031a3eea49dc00701b6072449d89cd0c4a05d40aa84c10a2e5d745578f5b032e38d402a80f7295e02449e1822301aa1f9cbb44aaf81b6189400382df20dd27364e68f631daa593c3ae877502ea41a40aa84c10a2e42940cb8e3d00aa03dc04889e1044640fcc0590349487088cbe849cd85be41da49dc1750392036c49d8625139a145c1aa8f95031a465a4e6c26d000d24ee0ba81c9000e09b428b83551f3606348d348af877a54423f8c93b18fa3b52311c8af062718941aa919a85db0a743a941c9aa72036c003828929fe14ac29894230926121424381c90c4a0854311826d0626060c1a1833d059207c408587f1158258043af803f05da4a3c5218c468ebf2ffc3af47f1842a0a241d483bf0ebe00fc1768f5b009e311a3afc9371aba3c8c7578c651e31188ea118487092614c4295817d06860b24b3982150c460bb47ad928f21223f5c3a995dd01ce128c71a95cd21090bb6078813f024e0bb43ae90c31f42577c8d846239d7a3b340c28eae862705d4050826d053258043118313042a03c41aa919518aa3e52311cecd06aa3c22189cf5b210a4a3c848810f0946576a0e4d423090e124c06d85310a5653fca9c8007051224ec0e4818302f60d0c19e82c904da07c40858313158258043af862286270ea41df8acb05360bb43a98fa48393036c49d9423090e121424994ff000e0724164817d01420a64b00826d17c60c4c01f8ab7027e1d7414d8355233224c48c8431386aa3c2a16ac2c90cae004403b80850626279c3f8872303a21c2c5d1429980b2313a0e4c0db2846197c32b8493002214c429580072fa20d0c0e4808907060e0430094650e160a620e4d4230cbe5f440ba834301b6121c298852b000e0c240e481330ebe0b5249dc0f101ea425a3afcab70eba1dd414b82ed21d2521486242ed8e1e0a6216acc5d1da90a6618587228393001c06d852b0a62508c32f97d102ea0c2424284932a7201644f080bf017603dc1c389e70a8206ac1718299156e1d743ba82ed05aa0a5c20f81c918ea390404e8fe285db4a3c81a820d155d0b5614b851303921c3c86242999daa3afc0c38df081b70bb429182d505da508ca7f8493020e001c0a883c713c2580417d817302ee068416182c908aa19f4293851d0d821d7c14c89990eba1d2c14e8215078e2784b00857d05f6121433e87711276015406d8471070e156c2e881bb13ce024ca824999824e593c0a18fc092770f1c4cc878d070e24ec2ad4999a5ee2664125816d0b26160c55d49999ed6390c0c88fe48ee335d46378dc485330f1c4f082fb156e1d743ba877101da0a646c994851b2d1dc61e382fb156e1d743a5803f0cfa2784b0084850ee2015404882031332036c23883870ab617440dd89e7012602d412590d481b711ec06d83f3012602da4cccd731b9e370c4cc89d68ee32adc3ae8775139a0fcc3b88387041a15040e595d10496365a55bc1272c9e050c7df49cd8eba1d2c3b889cd041a31a24e6c24b017126666e783af1b851dc67208f6903223f8a3afc62317fe1d7c75b8edf1aca3b9409e80ed1399188e75a8f2d1ac63b747718f1f027a03b412583af1331176e2ca897e88e70a5c0b6443798c225840c68f488623013470342ed8622001c16a82c9067a0d0c19984550cfa11d4931847108e610dc25a852102aa130c28a89e105f62adc0bd82ed0c46176c21d829d18d5188e01f8157027e049c14b829b0eba1dd431180a702de00d424397a30a82072c7b5818d21a5188e078958f18f21cbc311859b15122a845558a7f158e13ac27d8c3a85db115476b82ed01e210ec62f8d651d6e37cc76f8ee50272092c12f8770956f11cc23a815508e20304183960c8bb75d747b28453832e38fa21bc31108e611c49318475000e0b5416182c9067a19f4a118493090a121c1c385410ab6174417d845302f6176c21b803f156e31cc0348c5698e7310c093875d0eea31f410a8c730ea60ef46c1806f206531ce6b38f4d0496072a55bc0f1156d10de21b886f1d863a9c7678d551daa084412581cb009e0ef409e80ed2919176e02a80a713ce2b040dd4437988203c42ed843718be0854639804f031637b469f8def077a00f4250929898bf3ad40c58df088a7001c188847508e6508c17d82d5059219f42498471090a0e1c2ad85cf0b921504a7f841f02ea0304a4c809308a631d462181270eba1dd463b821518be039c14c81cb1c49317e62f843713a931ee71b8df72bbe389263bcfdd1ec6064471e4c7581e204fc093829705260a6c3ab875d0ea21dd406681cb1c2a06146fc445388a63b5c75c851b12c1114e239847508a65804560c30913c1114e229851b158131c6087812e8a7f16540374311800e0b5416484550cfa0c4429f8c75096a0f3429084c30a2a103423d80e101fa040c63b8c7b18fa08546384c7da06a3d8c6c4820d0496564c3a94c7b807e04fc0938297053624b43ae958f05ba0b84397857d18f2166c2c58aba98f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1a1817500220ac416988090012195c052849307a21ae439185b50b66185c0e8854f1fb2028c4f340a590120b4c2c085550796075c2d78ba30c364e0c4ac805f852e017a005c00725120b3432f80098cfa508c24c86b9299d001e144800701b6029400487ad001606ac3128f291b9a044407681250eba1d2c1db95bd05922e820d5cdd91e7203b408881250eba1d2cade88cd0496435416491aa8017036c052828900121eb4003800b02a205dc07f81ab0c4a0854794803f022204943ae8775036a3ef409b81c90492088c355843723bd09268cd867d2fa2092486741c98356189400480db1e5206d47de804f007e085405282890f5a47d41de829d0e7d06d60d586250012036c29f80068357002c07f817701b6029414480090f5a001c0a88f39022204943ae87750f7e06ac0da920101ea48347e6829504461aac8f783ad11561d4c8ea82070792072214ad1ab0cfa5f4486a82498cbe0924a42800f0393278487941b58356036c0048f39014a0a243d68111024a1d743df8775001603fc0bb800700ae06d490681c9052a088cb258a0f079247bc45591d4852b46ac86a8249290a0b8c87941c987520bea0dac0db001248020d5c0db00123ce405282890f5a044409287610f76002c07f8177000e0544a1184930cbe5f4411183130356480490491ef1f9a050c1dc8c928357002c168942280df06ac0f44009839206d40058007014a036c0c082c915620b4429282150c4a002414a82ed077a16546e3806f21910a560278215051224dc75e8d5d1e463b6c01e83bd027a092c5cc4009842a3abc6b78f6701da092c00441c9801614940058007039203fc0bb81b5042a1894052815101b6508c249865f2fa2088c1898295053200fc09b964f0eba0dec8eb8437853a07aa1bdd64f0ec21eec09b83bd0a3e12ec25184a123b50a6675e851f03263c9214ac0070016054407f849302ee508c32f97d104460c4c10a8625014a036c7578f451f6a3eac01f8143077a53d402987592fc906d60da82990016001c052818105922ac4168852501ea0dec55b875d0e9610dc23b8753041a0a547f198151b2511de1dc84611b9e1f2c8104437953a35cc1258f6886f703d46b18f311d6a3b747968401009e0834125813d0772486a168c4872af106d60058525000e002c052829905a2072407f817701ea0544a1184930cbe5f44111831306f610dc038820708ee06d487a4477821e147caed84a3094247aa21bc10f009e1d4cafb83ad23c50dee18980f51e923efc0888fb100a6126a189c05b077e0242168c1c91d6a2ad475f4299814a036c003901d1e4e0444092875d0e960a646e580ed119a56f48cc824b0592433214cc29d01b6001c00581c91f7605dc07f81510a4a3c9ca1194ff092647cc32f97d105321d4c10390f1036b27840da838329450a661d483af13c258048ee41c98a4a054423b40a5800e002c0a880db02e605c405281c90c4a08547948dcd233603b4126981f1f7a1d4c16883a90762165404a91df00de3a5402d90cf01f2088c04841c99bb23ce40769201241a46ac200824d01721d243ad964f303e3f32052c00b0a4a072405286250016607c0b8817301b6508ca7f8493090a121c14e821505320024b2787530eba0ef41d8874b1b8e475c05a805b2c02024c62740099f6a00246b74299842a0a643a983bd232a09346e342999ade09347ca41c9814a0854312800b303e05c40b980db05123c246ae824d0a4a05c46ae803d1d5e24dc0b9942329fe124c7918485090e0ef4b098749016a024c14c96010ebd02960058525000e036c00581c901ea0294c0f817102e6508c55b8485090e1d743a58313009e043c1bd84371b9e126e14d95f6886f03d416880b90126100423082990ea6081c87c437b81ea0a54afb8dcf049a467a189c0f51f3635cc1268aba839302940b8817302a219f46e5919923f2607c076824d1f76593c168875d0126004c04a874b0eea126c74980b9219a015407c8403044602448e683a9001e0dec3a98487189e081c87840a582e205cc14489371ac63cc47858f27049a100405c87490e9e1fbc3cd981f1d6a14942498f2d027a0ee425d84670946107c9f98f1e8017036c0e4828900161eb493e80f1000e10dc31282151e5202943ae877506260b24867853f1f7a1d4c2ca81cb852e072a29fc2df23690c4e06d81c924fa002c0038313086f0a243d6927d0cfa34ec0c28d3d11ae3f32005c0db039249f407880070512188c21b8625042a3ca46e6813f024e1d743ba81830592433c5d081cb0016176a21bd27d086e0b2429f462381b607240ba84368a7f03c46ec8f39027e0a5c14d800b12fe564c86a44378c4649f20e4c53f02f614fc0e480db127610dc4e686251d9a3d6cb2787610f5e145c0be975d1566424a4e6c437127614fc0e48f631fba145c0c990a4896f062c7a2443781e224ec29f81c9000e1af40aa80db0cfa00440be834305920b0c39184c10a2e1b5c21b8625042a273401f813f024e0a5c3ae8aaf0e125384b0a816d0b2a164c25b4aafa01206147d049cd9d5e061475e44378dae10dc07b809f2932278406c88df2d924e049178c3c927714fc0e480070d7a00440be834305861c8c36b87b88fe31b5c09987092a551ee633e82df05c60b9c1f494c48a7f072406d8007127657d43dc818305921fc431282151b02) (ReplayFast.packedGroup 6 0x1c8a041c0830016035416480d10162028c150800703965394246854120a23be485c813f024e1d743ba87bf225e57441bb90dd0ae644d20e5c33d01a2121411584930a620f2ca8a85b52f8e072a041c00b0106034611594a92472124a041c0d506861c8c00582c90162121c2428653045619f47ec8617052a0f44a728155091a148428b80910ac248442e882dd2cd2523c01c840d01a2020a14ac0d506861c8c30b833d0162120c3298657001608ac33e801109260a541e5817b0b6a153449f42498c6216dc31740d58162197c05182a1001608ac00381b52fa2060c1e8815501aa092417d80cf012102c605182a100160044003942329ca52a447d896f0a761c8c67e400b8146004400380b106860a8400586570cbe194c242848710120b4ca67849307a216d42d985410a9e07442b681730aeb19f400880070a3214942b7c967053115b62ba8723220e3be48978141024e1d743df8377226a016c2b6856e8aeb3f6430b856f8cf600e229fd125208e06347bb447595da2bcc57d87e916110df62f4866525ad033e02a80bb9cba41440c58f848147160433e80a307a211d432f8653090a123440485b50b6623ec30d843706fa1584be882d32d7649242e885e506660bfc0aa89e7012202ec06781ff2cb20a1c44c834d0e46001c4e583590f6a1ecc40092b710ee2f24af68bca86fb194c21b865f10120f442a781d10d72279c0a9837c88eb028c1e8825d0cfa004424c94cf001659749e5854111f6158c4b7853b03fe1c8c67094dd19a50a667fd8f850497064c8a541ab9cba41440c38ffa816319f494482cd0cbe092a051c0112846124c32b865f090a0f2ca6788090b6a16cc14c854d2d76186c4f380a3015e02c4b2c400783560c2c00340d3852e0a4c5284009820615d2003c007035608ac06986530a7e0f44a5481550ebe034c29f848d000e06aca72815507a252a4242865304560024144867d0ade0cf4164873f0ac202442e8966913ce02ec0bd80a70216145423a94052cb20d3c496456f81a614fc00381ab29ca05541e894a90906194c32f822b001219dc2c097d1030605f42a781d10492055c35c89f5014a278404893b913060dac9a084550cb615bc41886268cb717a42f688ba8adf15bc14688cf11a65e1c474456f912e22fcbc3889c8a7f034c3298007035608ac24992390a7e054439f81a9264914fe249800703560f2cb2e854d036a5f1c19e822b2472034c00481cb8926120c32d86530cae19f429685310396040c23a817b0a26185c49f41cb8f1a186449f946502f5034e15881ab03960544003867d28461264069887f035232ba0e5c007284606aca7285412952002433e8499299e14ec6478ccb19a604fc10681270eba1dd40e540d3800e06aca72837f299e52a430d815507a20a24be8853f067a0a64657853b03fe177c141828101a6596214cc05b242906ae14c84c30356197c00388090ca60a641e885b30ade054c3afc1a901221cfe21b887e8adf06ac32f82d3000e202414c83d10b6a07442a785b30cb6194c32b86b910fe279c39f817b014602ec2b792cd01211cfe1e895f5015e15bc17c46b98cb6194c32b861b086e279c33dc0a3015e05ea311d3690cd2524a2edc297052629622d4c2970526293229fc67d101249dc2d9400b8cfa002c24c449b8526292a161c075142106ae0038299058606aa23bc0db29310f2614483c888e7474c8f68ea123fe375c1b18a20886f186cb7f43c9a6fe0d541dbc35120c10b0e33e84c30497533c24c400ba99e06aa004c007051219f400580090d7608ac1258343067a0b0c39183b707a252a40aa85250a4249dc052817b0216121c24181f0876f001c00486bb04960d0c39182c305920cf4115800b2a72508c24994ff08fa0f2c91c965d249215341db93830792226c0bd81a901490f260ab8297052629645258a510cca16a21dbc6171fb219f400886d72d7624fc4f3889b02f60df60d4960c8497002c176800704960022176c5250305092e35d81b48013002c003858105120e5c1a1829907a21ae439185250a42145c36b801102f60024176865f05a6202412585b30a9e07447ec8617015e279a176c3970686001c14c86b9002225bc39140098cfa0d0c00887230dae506c30f80090cbe194c24182d3101224fc2a785b480130d0c391861f0cfa004436b941b001212641698655056e0ad4176837b127e122c99585e126510dee2a6860085db19ec1f1837d0b6a07140b7821f014e020a168c13f1885090e6ee8eb903163a92055c24301560a0a14cc3970686001c2c0828929fe508c249865f090a121c1e582d31012155494681d70b5e06dc125861b05061074ae694bd0a5655e417c424ba7062564239400b800e19f400586bb0456092c1a182c905861c8c00886d7052a0f44a7294a902aa145c7ec86930c2e49dc052921129c202ec16e856113ce17440dd42958dae00440bb822b2846124c1e592392cba3f6430b97c70a9a5194051810313ce14acb93850f27e5092e00380d5001509260448075017659740e889e68393039c71a40d58d7606d4a7294a901aa00240e886530a4214940be80a113ce01d4b7f89f50bae4d0206ac67d2fa20354924865f056a1264558837f02fa028401c807513e906d6a1184930cbe533cbe841ab85620b4a06dc2b70cbe02f44fe40a58b663f64048400b800e)) (q (ReplayFast.packedGroup 6 0xb56762810b9dea063475440cf898a130416a86310216024402b80cf09821314085960f2c1a130c3918011112605ba318c4c305420a9c070856d2bea16dc31782c92b1e18c47b290a9213240dc09b810f077632da318d58f027e049c62c875d0e96189c1dd82ad1b2a390ca8490d08c5f563c3178f65215242648308137021e085c1dd95f88c5f563c01f813f024e5fcc62c875d042e1cbc1dd86279d2a062c7de45b79be63b5c0c58eb68adb145cb5c872289bf00fc7158e351bee38f40a0804f2c9e085c1dd9416819b00fc09f81271cc61d5c3ae8751019a137c2db818d1a9a3a6c2b68e9e8b6f35047058e0f0adb100410b83bb0f05137e704818d1d2103360268c511892063c0c58217019a3ee422e872e88ef3b4c6258ddb031a37ba239c14502723aaa16ac5210a2a57c40dad0511cba063c8a540ad901601fc00580070982131416a80ad036a11cc0ba81aa88e7001c005807f015a06d426284c105aa202c0be95f5017506d626184c50562130416a880b0022145c0da834302ea1c8c36b87b9058506d628b84c3098a0ac426082d5101600440da8091017e11cc391896f2d12121c241976888e70ac4be8851705fe19f488894a3251a00dcbd1865308ee0bf4239855688ef57d40be40ad80fe130426282d50986202c005867d0022001c056834302ea06ac163c517058e1c8a16ac05501ee0242163c2b5058725844ab42bf9d7637940ca8ef4856b1b5c09987f10d2a4a5a056c17d014202b20e5c0e51d290356a488ed91ca5034602a8476815b19f416692890cbe0ad424c81d725ee0dfc16189f480ff002c338807e8107034485c407fa846197c03f80930102022c2498007015a14c4296808302f658249f380ba810705d404140ada846197c03f8081067a0d0c24395390016001c39180ad02f607c4003800b00fe508c32f808106861c8c056817b01260cf4101808b090e121432b84932a720044099816f039614ac18387230126080c16994b3015e1c3477480d5208d072e28d870f0a1e4fcc0e582019de63bbc6ac8401057d072e06a928f1c523d3ca48875281ab0b5472d8e551a8e22bc6fe40ad892602b449c809f25f214aa056d4230cbe02040ba80930116121c09981cb0a560c1c45940938442089c169408194864a2203fc08100fe508c24384932a72001c29882c700120cf40bd95f127ce07c405d408180fe508c24395390016001c040818302f60cf42d681f1026a450477c914d01760ef4093814d0ec24e14ad440818926001c04081750b5a020e29892f9013e06aa040c0852846197c0058007058e4a24be889f5029a58941f9905122823be48a6913f01760ef44cc875b2a3501fea118487092654e4005800701060d0c19e872301aa01fc049817b03e2001c00584932846121c04183430e46035403f809302f60cf4242865f0cae53fca9c867d002204cc0b780ad010214ac085870b09be58341c183810c010206012802f0e460ccc33e84550a360f1c44c8a2d2c1a4fcc1c380e10aee080417f82c90ab65ae42f2889f010218b2100c67d05a652cc49f82010e1a3ba42b682d51bfa15d60c68e588adb00fc529904b1e9e413c821904d188612843a342959dea37942168eec812705d4004852b0e1e04cc14a4009878e002203fc33d09260dc4a1184870cbe53fca9c867d054257c415380fb04ba14ac04480e1020204cc387850f02f625b40b78577005e024c03f82c90ada4a3c43785751886049c3ab875d0ea216dc63d8e3c8b6f41b4066456d8ada04fc09387570eba1d443b185b70c4e18bc087812f1cea128c738462f9bf2383c4608e068c4f062ca588f9f084e3e822dbc8d10b6e353c6a288c11a9116de0268ae9055a36322b6cc351be237b46f08c131bb62ffc020856c8b5f049c460875c8aeb3b547618ecf1d4e3b2c2b6c21113ad035618480d48aaf38a47a78197209911ceb5396a085ab062c7bb42bf9de23bbc49b8ea91bca269c77640d58016020c06a817b00ee02341a18723067a508c24384850cbe195ca7f84932a72004416982bf070e155c0e88039015e080438687f6857f4bdc0eb802f02dd03562d68085011a0d0c391849329fe002c003867d02ea035417f82c9029a0afca4c94df0ab617240e5871b13aa255c0c496a083971c3c0e542bf8b5a1c8c2498007081e14ac38782959272072a115d04f1cb6061c7fc41cb93be255a06ac0852846197c32b8493002222cc169852b0e1e1c2c553928d25ee2862041d4230cbe124c0c1817d2fa2028404181b501aa02241c089f4836b00a403a94a325ee27d206ac4850122279c05f81d1070d020e0be81830142508c32f97d125120b1c249808d05aa14aa005c00b0616020a068d5d121b9020e00584c30cfa0044a11849329fe195c32f82d30aaa4a34041896705f102c67f58ff31fce3aec7f88f3d1aee0144104810f2f95028e0d381a90121020e008800b283654e424994230cae121c242865f05a657ec2aa928d079620242d782bf005e06dc0418063069e53b2041c61b08164d82005c00b010608ac0a880b10ca6195c05182a10352034419e81730aea124c1e58caf014a0d3c32840d18016020c0a8822b0352276c00880b10cbe195c3dc80d10ca6028c1508007036a123429185750a3205c4ac38e5d1f0a065c23940d1845605440d48525092606d41e58343014a) (q (ReplayFast.packedGroup 6 0x197c249800b000e080c0408173036a07341b3875d0e96020c10e82232c02050c10c9635035608fe0e98f7a84333f847fc8f3d2bbe3fca0e9c1ab08023dfa041c3670eba1d2c04782d30432074c0588387028652da03fc1252846197c249801f000603e40058177293201fc1c08082840344f48588f7b2bbe44da0a1c0ef02863fc2092c01f000603e402a8153024a13040484125819a000c02a801f000e01fc29285191b4e049429e81810102284415b82b32cce05ba092c0070016033477c801f02e61eb408881250eba1d2c06d41ab807e04dc3a984610cf5050e0778f7b032644ea085c83709e251fa06dd13f2c6e451a066c01f000603e439f82a6813f027c90083b123bd027e1dd83ad23dd000e04f801f01b612a4066800314360f1c1e684928007041c00580070a46124c1e3810b034e149c28e80a3062601640a18ef11d523bdc6f28eed1dc20a54071820b0005050e1b387570ec645047c294e32269042e00385271b4d033600f80db0952027c00580070cfa03340c0823f303e06ac21d820106ce1d743b0874b0f76050c085851f05f5042e0858f7b032e44ea100c43b09263bc47778ef31bca08041dc84012a120efc4b6874f083e5a3a0a1ce551ca6396c6fe83b902861d4c2ce8948835735646d28d9d1b3e06ac1b383bb02861674975423f813e03340c0801f01b612a400382ed303e3be411f8da68877038c0778e52847f0bec3a4875b2c9e3e120d4c3bb042e1d4a085d5091efe065c8a140cd803e036c254809f0cfa00440038173034e06a40669423092653fc32b831312ce08041b3875d0e9606d40858e171ca6395c200823e8217042c7f881911ef506d66d3851f03690d9eb27812702863df2085c75d0e9654247bf81911fe9036e00f810b06ce036c0404367803e042c049867d0022001c0b985270a461474a1194ff0cae15ba0e6cebb1d52064c77a41b59aee368c0c98d6a8127036c049410b82160ac4040410b8406027c00f800b0cfa004400381730216508c24994ff0cae197c242809312ce06ac0da87ad1df20444092875d0e960bea0dac203012606ac047851f057e06d408881250eba1d2c11f83f3070e074c18382d2835707346ac410b803e05cc04f800b000e149428c810b03550bee72e913f05ab54248a3410b840619f400882a10442089c10d809304ba196432a865f12ce1264b0089a305aa042c08881250eae1d4417d8e1103263a8217dd4b1032a427a16acdcd1aa23764074877083571eb477c913f1cba369c8a3811115225422085cfe52006405c814810b035508fea3e87cb1ca507366a38da51b3a35ac07484de836b385c7fc8f3d1fe235dc07184de835705042d7410b81c603bc70f409f803e05dc04f89fb2512036e291865f2845027e03f801f01fe05dc00581a701b6508c249865f013d036e00f81a7095203fc0b88007019b149428c84c10122015c14c409f81060e0c1c0951d2945020e048960d0052030497b94a280ff007c07f817102ee002c003867d011e01e4040865f01b61264a6f854103a60b3410e822715621eb477c8111024a1d743ba8082803f002c003867d00fe007c0478203013e060c0bd8343019a029cafa81ab036a582429081cd047e042c01f813f024e1d7416a80eb05f606347c181eb1ef10bee8a481eb22650b566b5818d1b4508fe21d840c839b001c82841b58016007c04f8183068603340bd80a7035601fcafa8203000e08fc0da81cd1df106d6261818302f657d41a185170e4606d4384853e847f08fc07580f31b3908fe6bd80ef209106d636b84e0835701e433e80110542088404986590cbe0adc4fe8a110932157c1b3860104e1033604f817b00fe57d403f8007019a14843a385150369033604f8183003e002c00380cd0b6e034410181ab039b18c432841ab81a2089c31740d181a207340d540cd803e080c03f800b000e145c066822701aa08fc16a40cd80fe145c23b807f0a2e007c101800b000e033406a823f819e1942066c09f00fe145c00582a104ba033406881cd2eba3d6c0cb8e34839b03bc0748d42835736040718e3481a303ac07980e51a95027e00f808700f2023c33e81ab013e034411f85df25f212644f382fb039a0b4a2efc23f003e06ac068809329320fcc35c817500fe002c00385df0f5a3be408881250eb641448a6913f0776546a2efc6b9068600442618723060e19f404587f105a6086455342c7899e13b211fc01f03560344a4c809f0d7205d404380790cfa004416381cd05a608740dd85d10bbe176411f8cf0858f279c24c8121134106ae00f86b902ea01fc3a3800703560d0c045867d0022130c18382c68e8f007c39fc2b101251b0e7ef8e3f03223d92121c96104851ae604380790102036c4fa467ba27a07ac898465b8d221b0a328d049209e3d3c26fc3bb0ea5033606684df1b0e38e47318141024e1d743a595091eb6065c84a45c3809a00fc6b38f631ebe3d44a848141150915d6a8483bb009e04ec10b92e0819f033c07dc18b0ae9033e6fe80ad831e3e0200fc0ad03060cf41a1817b00fe002c00384c1098a033c02a95f5003e024407080fb0b863be48288631827e049c3ae813f227e45346d38f850776013ca8882ad042e42e416491068b87130c0c183430a2e1c8c36b818302f61a54270c0a700aa0cf433e8011023e05bc24185c309c1) (ReplayFast.packedGroup 6 0x61c73d45b7a3f6451c312920c88c33f4c2308187030a38122d7c6c30b5e388c0c58f4a8b5f061c0c28e108b373d6c71a81911fad072e0e58ffa8b1b1d4c7e6458ba8e20d122bad27d20a115be1ef93448a73314429c8e0e8adb40540c68f428ac30284060436ba4924d04ac6836a8a874fcc1c293ec80fb01f4729453f8a7e4a221b7c53313420dba29fc769059902b602780ac8a73063474f44e1acce0bb226fc94522c10b6e0a782da845348bc61f406d845201b20e9c1d320dd1266241966707c65e8223ac3fd23110b6e36b81330d2a54aa07dc9e705b5025607d809487e30f0c1d243e78d4618cc35243a381262cf21bdd12506ae41d2192d6e514c10b963038be48087149402142db8cf25e3c01c42b5ac1e318a115c61f0505088e1a49478843b0a5c1498a4881275edc2c98b5a8087000c15a80430d7a0b8c0a787970dae12d429084c10a2e56bc172831505b61a5416f96b924225b2410182232bde175c2e983a526565384b0a821d026657d406e810d02aa024c788911f053a57e409f906e8127024c115829306490dbe01c89e706dd0ad628b82b483a7074c8ae42bfa0de447c1ab915c856b0ad43868043029e000c38e8133022e05f4ac1834481273b640498625057e0f9c09f95f900a6013472843278b262cb215ac2b5187e1c6c2ec84730086000c38e95f5292e05f2192c47515ae2b4456c899315a50ad60218011091e053c15a43118efe30c4610415580a601440268e448087000c2618043062205541118314836b00bc0da43118086000c270958d05e50a561e88d38847f4eec1e883be8087145c021421d8932137c8ee83ab2399074e1a991848353062c73940ad80a60c4204ac0951d4e04ec7634073a24e0d5c8b2404383a602b426184e12a1616ac290853e802b01cc021823f00290346068821d0352425c82b82170529087610e8ecc85db00c4b5841f788960f0c1d140ad89c219e40568561187e07da056c0ad02f60bb438e84c109c2542c92486790a72130c36b848d06fe15bc960816502c20c9c19286610e0a150c1bd85b325ea178c03c81bb13da0fc22a1c5210ada14fe2a1853e8adb15b4150456f8e3a157e00183448a87150c2af8625236606347d0455fa37e06347d24543a0ee189483744e18e3a02b400182ed040205ea26fc3ad110512662ca859b0b16307a23bd0851d9a41f44888f5a88e7193c9af41b5806605ba05ac5d12fc502b628b84c3000606d4ad681552b5e27843cb82e5062a5b24101852108760e8c1d2847302ea02d400187971f1602b2239c00328a21c74161c34502f906d616180bf036a11ccb5c93d688e705d410c8472856f049c77582b71df911ce0ba83f30006398c71c8f531da6025409387610f5e13cca419339054211ca0dac1b508775ae4ae041d3ad720a820dac00313aa1c740da81d304310b0ea4c843b02ea08641614087810e1f4c2da86930c2e15fc33c840c858710ec0ba82c31cc63d4c239c3510aad0a1e027828688c3386c0c58f40889f063c6fa443b858606d44ea43e79f9e38a40ca904c877f16cc2d582252e590e8e30e844f08960f9c1d142c380065ab4050871d03a608644ea40d581e203520dac1b505850d9e0e480d4816b02d414e80d4816b0d9c05a41b586ae398a07dc13f08e502b60da80fb01590d9e1b390851eb63b34637909686cf18941b341c981ea07221c1c22901490d9e54783ad21190bee05780388593083c10b90b6856f0d4478342ad869a0bca14ad0810ea63d6a143c051009a37ea11fc13b0559050e3b981c680e7013c0a1404388aa420482d8d7d20be0a1c816905508021d242a193e4802b010c22a80d1210201cc39e87c10e9208fc16482b7052a00546bc42c99b0a005483f4295852a0ade6bf95091c610ab622a84171ebe359c7b18f4d1eae10042a18b28852b150c1fd83788437016410d8090843b0874768886f1bbe3a9c6aa8ec70aea3b5210ec0e901e6377a0d4c45501a20874b27875d0e9608fc0d48287a0b635f4a848e2a847f428471e95091b11087622a80d10b8637da10cce6b1bfd0806191834483a70a8440583450c3e086c120834b050d07369f38ffa839741440c28f84836b37f407d870f1c9d06ae73d907903163e9a0a1c04d1bed049607780e31d29036e01f95b0819b261c4fb40b59d8a40e4827820b0ca102c607981ca812b050409f81371ea1024e2ce85970b1a307a041cdcd30263a5203fd5c7016a0254741406d80aa250a00fd60d0181002e4ef89e4800f414488c8353220d000e005801f0006015433e8011000e01b4a11849329fe195c32f83c70a4e14740518967012602040b9829880db002c291801e8017007c00180f900aa002c33e8011000e033409295392846124ca7f8657090e01b433b81a70a5201fc4b395d51b4e02c404883830702180404195871eea263c0f840839df20d9c3ae874b0106369a058c00700163be41b3875d0e96508c32f808102e6020e06d87ac80db0494a1184870cbe195ca7f84932a72033400f800301f20154005867d0022001c0d3851f12ce01fc041809106260ea41c1806d0a7a060406b816f068e26fa036c173036a07340a183670eba1d2c05882c9043258d410081d3080201840369145055a42ca058c3670eba1d2c169928d147a02c43a9823f2c69020e33e80112846195ca7f8967090a)))) (q (q (ReplayFast.packedGroup 6 0x2ac291840f187e00449d183612bea19f406840ab8182010c00a940501561b0c04f814f0dae33e409981190d2a02b2068c8d505850306007804301820f34278878e8183010c00a852f013e549c007802d01fe0302055c09f029e010c00a86d70d1a4eac09985d302f1027e090800f0156027c021801501f614bc204841105424e9c13791e0819f063c0c68e108157048405583cd0086005400784c3013e0804a0283f1295e11ec06783f30d86103c15b8277042a03c406840fb80860054007809f040202ac1e6847a81a303440ba8f8b04ed0346121896113aa118409f83750ad902ae04f804301f5027e0219507013e148c0218015280a1b5c05594a919f253cc34a82d9015b1c4ca7096988157027c007852302e2010c00a940509861b0c16d9405253a08a446f409f801e03fc02180ab013e089c961409f808613c4021800f02a60054a0280ab2952148c2ef817107e252bc1c1809f0986000c14c83150c4a03d4101858c8157148c0218015039e02aca02821f2c3102ae0218015001e073ca0283f103b6054c07f817702e20344b1282cd0a46130432c809f03ee007c10180ab0436195a055c0ad134602ac3a981111e95086e2318b2483ef2714918909e81a31a349d684c901a2086c32782f8839f003c00a8043039e148ca02949903ed073e00780ff02a605c429184c3295e010c00a940507e21b5c16d83d12dd622dc0e7861f04561744a3242db801e52bc0218015280a0fc42ef83830f5a044414c82db0c4a084c8c142db807e02b404f86b907060b6c23195f8864b05d400342db938a5a4c139c0e901ea3972100c1030a5d003e00a80430dae003c10095270d2a046438985d329c20d9a100c00f04e60054021852f08e211e40bd93b32746060c0018201035509ce0218015001e09cca7e42b78a725af213bcf6508a6429a10fd81703ed076e32893a724750486021801529f1003e0078043002a000c0c1817b02424e8433a95430682194c27097a28243060c46a834481f70054297400f89e6010c278800e81db03b4077913e81571d4c4e88f8e801f010c00a940507e2003c261852300060604afa8f75073e0a54a5489b510c20c92007c4c30a46010c00a94050022000c0b9800f09824a9407d93a1054619d4aa185c905b60a8461f871904ee48bc0fb8383138a0e8c05540fb801e010c00181730c6102ae751902903223f32007c0150086003c37e82a2801f00542618173000600442918043280a1b5c00783d10b661f4c2d5821f0cf20b6c0ed929d0c3a07dc32a8653187e0484917854d089233c405585e101f5076e0b9852300860054a0283f1056e076ca3f42b7839e076e9a48344839f0a6415b8656801f05cc008852300860054a0281db253a18740fb86490caa194c61f805505b60484007922f014611242e7960513da073c2ad41db808620dca3f8043002a50141f885230bbe05cc3d68111000600441cf82db29e60b7c24781da873f16dc3178383138a100459243839f7a47fc0cb8e9486c31b5cb0342b7938a16a2143c5e917e65ff2067c0cf0aad09ce29194fa83b7076c4e591771e52477c8e781412a41076e4e589c5164904062168e8e81a3132c2648272812b093c1fe90c6810f10041fd8d7e808b5fe483540158086005435280430b16130c08083d10a320054afa808707e61b0c3498175017e000c2878515098a150c1b580a5116e0344aaa94e504060e7c1b0838301aa02542358287136a076c1db8045056d0ede3ae8ce50e35076e83583b720a102864cb85e2810f162c00a80a12d5a130c021858b02020f4428c8015014203040ba87d30a1e134404382dd000d071650897d08203071402184c1098a145428c850f0a1a162c00a95f50aea040410d80032d920fc40d58711054215d408082a7044e080c97b933f02ea4e8c00883f30dae09bc3e8840b2ed204341e48476838b145428c858b002a0284afa96ad008615d200ac58b002a010c2878768802b162c00a85190086060c3af83232746157a00ac4c30b1617c4286850f05da58840da87052f6a034400a8055014e279c33a97a281a30f440e240158b1657d426185150a1a143c28c85f10e0a5ed402182ed2c4219dc0da81db0dba131426083870aea1e5c06880ad2fe6189c62c871b042e00543a84769906e4f12382c5f10a321c122f8c5190a1e130c2c5804303060c8c19e875f27664ed4ad781bb8be244a207dc3d10b66071414a8079043e06ec07d475f8a32010c2c595f503551d466e990a31f8e3ccc04f951088ef11ac04a80ad02ea420476b847702461d74397845f01d2330c71645758aea316405d86250c4d0f261e497f28e8f09fc9e2473f81ca03ac6a8471b9d06062c7d446278c4e4262382c00318891b0e1e885b3044a531a35cc13702823e3a2cdc59b22991a9641b95c08d4703d41ba467b9f9a3e143128fbc8b3743742b2913486cf1724bce40d581aa0d9a25bc59b0cf6061c25b467b9c3e0614704458b8b1614640be465982020e0a139c27300f20a9232bce95203e06447de465184ee48ea1e4c3532ff5001e1e4800689e7010ca834015802a5fcc0a284f28c630a84a3983448c5f369c6ec86251b9918069f590108bbf177c77c44f381e633941fd880509e5162e2c586750a320044021850f05b605eca5785ae8bbf3ce43128f288b17000c021858a8b87) (ReplayFast.packedGroup 6 0x24ee5ea89a70a022f5249bc6131129192e19d8a6681a7034cb7c449b8c96126c49b4643846e512432182588943128449d894e87071a2c1c1498f8a0e263a4d3c509134d02860af926c802300440504277802209da330c0110cc11ae600886b88c470044311462180221882354c0110d510bee00882fa84df004413749e5802258a24b3c01112cd2786008946491af004446b440b8022102a220c01108811c560088714927f004449f40af802202ba4bac01112e909c60088270823f004408f49df8022585a4ebc0112a552756008944c939b0044ab646b380221aca4e5c01129c1271600893209073004441c49bf80224a5a1ccc39508a50d8e1b18398937b181c3068c2c85230cdc14849af802255c21bfc37f03ad26864d089ae936b305c27d8c02935f302427d8c1a93271bfca2594631325269e2838bcc93470ac417c49998cd22ca2455c5010ce51a0e4558682901b181cb818c4c8d071a0c4cc4291852220324d0c50117e12666302977e932f53ac0ce49938d122bca4c7c50917a10ba600882e8904f0f1441345e389f2178a29fc6130a7d244630989109107484c44146fd8dfa4af20b3c65f02cd15d62428574930f0cdc91e46c5866a1b121f4c65307d119ce27585d5268618cc1eb863d2ea2134a1b5d3b706d50e6e1d6839a812b100404a423f8ce608fa4b7c3fb08dd25b6a41949a88a3535ca7b84508ea3279c24a42fd8ea228da17bc2fd05ed1da69d187688fa7120ca1047698cea4e849f443a393ce0e8a2edc6812ab61a820f5c20b03d5125e2ff96b287470e1433c8496861f0c3c89442d187460b422b9c5db0471005600a842508523a1a168c2d10ed204f4753425b84b615cc3e94959a0961a6c82740cd819a261c4ac905892c310a42128e5092b305040a28ece92af16242c98afc92a30874b7d494fa33a128c7cc4949ab5608e2050d555044a17f40504945a6aa4894ba5480b8cbe11f41ca868b0f2a4b2c405453f8a7e5eb24a1d40b02d924ee24f84a71f2d178e23f85e2927311fc9c7405f8bb642fc02f49378c962a1a496c28b153d2446ba5929f2679241e2c097e691d31a2c3428c32919b08bc12c44f38cca2d221cec6972e3e57fc1ce84f28c1f5fc4957438f8c1e0e543ea87a5086a0e3c3744815872a216c40a88589183130c29548b981de5a4a459c5ed051a08bc12b48af846608dc52b48aba7ba5b9a452d54f0c5a02cc1e997ba86230c44612489f8d0a254244dc6650d39226634086891719224e10381e891074a141d244a1a31e46342508f9283f7186c0fd857e90df4abc5be485d82ae519a40ac7a50f2a202a3f8c5fd0fe1202eb1986e890131864b4a48058e662174a2e47f1870a19e4b4042fdad220bf23e8d1a11f3a12848d447c18c361e1e2f587868aa711642a94383872a0e0a3dcd2b70f5b4da437385f702d91e3e2c4837c8f1b1154124477f8db21dfa3c1c12909651dfe241853a853f090414f477381d25a4a3b8d59b25cd1a9ea00941285931a9c5344277a9c2106a106c2c904ee42f4106910486db2de4917836c8d4f1a9c8a983572229132648084c88ed30e8c1688ece8ebf00fca0b96508ea3082410990dc836f06dc4b4471b8426039c4e8470585721c1212dc3c504b622da13bc21504ed1c1650583308dfb283427346f7af8a4c5a352c6a520e11b0e4f08e4c8507563414143c789260f1ca1046b98d22188235ac3cb116d1abe8af907106ae4482356c3eb00624b3a353c35506a6440a330c6b50d5a19822c5c58b20c51a9680581871ce9196673c8fa3031641d232ac59312c5193e1b4959c8c9b11fc1ec957c8c6340f48434627821e5efa311c6af0d4e1982141c9970505026604d8099100d188633e95488be3003497345ef8cce1a7a2f1c6072ef6136a2e9c2b10616511434897768b6f17a430394a48b6317dca5245a5a47e4adc19c458d8c9a194c360458ba29e0d4482345758cde50722b6c6692af5156e1ec938f2f15155e39984da8a97152c0b645439f663f342b28f7285f706d4176811705f514fe3d3910a8a73015402d844a89e707f401c4279acb62d4a137c26f04f2178a15bce39056e3f0c0c58e9a85eb193c17a44e99cf63e9c0c89010889f4fbc5414447888e38cc7ac81911fa9111e2238e1d03163d0a223c187030a381a16bc46b13aa111c0c6844e84ef084410b8a3d05ae42aa0b3c16709d1033e13b80cf2fed0edeb2787570ec60eda264ca3905ed12c607789bc891f181c4d743e98cbe0fa21b3c3ad06cd11e67008f5288ef03bcc0440cd827e0332235c15712c111862f7862288a713fcbc4442f8bd620521e6c68b2d090f2628796c6876f04dc63842238d2a088a164c2130591072607881c8874704fc62042658c1609921cfc67328490e0e307842e86f703ac45c436781de16c21b0c6d90c410b6e0ce8583173d0ade0c6818f1c150a6689296b5208d0a0648c912e84873ebc7e485651edd08ae9e88344845303bc37b42218cf254ba10fc37b22c5086e88d92d510ed08062d28586810f021c48341db8b9217441404087810e253a0e7d19722e60d4c84a4179aa7a18a2090c293052e293a080c0f301ca3a4207dc6890df64c1c258409f8442027a068c8a52c6103061fd84011b6d02b6a99862c8157179c2f6816c813f14fc0ee401582024762007c4f3013e003c02180150182)) (q (ReplayFast.packedGroup 6 0x25ac4248bbd09f20d0437f88670d9e11fc1fb82390cce21041548865255a259443885e502ae05940b0896309b616042c2942d073a2f020e7c17f039e0d0c0bc86890daa08fc12494e711f6179413c85070dfd09e65438233066a2efc4338865247e0c64154897b103a253c11c4249839e19dc39094e711f608e45df80870b0a53fc99d8a0f178108fe0bf8003039f05e43448b2b223621a440081cf02f22cac344911b10da1edc432923f10d220043c588f114c2074e30385ed066a08cc36282972826252c1ac862d06ba083c1dd814506f5073e3fe8a6082ff2c440018b7a82f32edc0018b2681f711fc27d899c81832a4c1458aea812b17dc37340878b8e1c7404380c106862dc406083430682130c04385c70e3a145c29084c101f605e404a8b1c82f30d0c33a92f7276e4d041c287f1077e10342eb9726812b021c06083430666025459585f91486498c13c40fb86860d0419987130cea1262060c0950986021c2e3871d0a4a145c29084b52f26030407d8b1d066a1c4a07dc4c30b8e148428b85250e3a021c04a91112f2612d4060817d056206d4a5140c190561744bc991112c825cd415c82a1065e03044d382c92b0256bc2b08878818320ac2e882b9065e055c92397350b925e4c8889641047219d436a941b03060aac17f82e113be52640de872908fa255449d80c10be2003443285db255a199c5df88bd181903065e38c272a7e30ba04ac4c3010e08e42e3871d0a4a145c54f8ac501825e4c554847f09f20252060c34314d90256b208a8707ae518cba6817c810f171c38e85170a42130c25a800301f6021c52f834110565e4c53985d10b9e1724493816d0c0e025422483892caa2aac0fd8aa0812b0d0415c86f3065e521c0ab8aab1542288454a408781f6000c2e3871d0a4a145c29084c5098605e4591829700060d04493964110565e4c59880871682116449d913b0f2e073a043c5cf0b92255422494990b0e05fc043881f19721e5c99f81d31a1e030404a847482f303ec00185c70a2e148426184b5047e0e241248341124e590441597930b92173c0bc84490d120b94433974b2ef25cd456a42e58fea1a2430381b92ad62d3c59b8b292fe24d92124c23f071203ec00185c70a2e130c25a824907c605e446f82e510d220043fe858125ee2c7c589882d16310b96bbc886e8493130c07d88990c0e0a5c00185c70e3a12d4124926302f2446c434878b10022c7c3e48b11162e2c641eb93e322220ccc506424980062c54589860f162108fe07d80030b8e145c29086750982130c25a823f07c6586c9e18169081a2c545898b110a0611648ed423f8c0e000c0bc81fb16aa2c5c4939655169d07ee344936509f211fc926417980062d240018b15124e59545a240fb8006130c25a82e502f2181c0fd83350bda0a5c11986c5085e09ecaa794ad007a1e14418809b06b20d7412987fd0c5a083c0758145016e1d243a78a092c221e6c027970b08420f6407d89a883f729bcb2a959102da299c4329111247e0ccc9c841798006171c38e8a730986171c29085170e3a0b940bc8003096a08fc12481fb082a21345b18b4d0d0a55aa20ac24903f608cc14b83350f165a1c059856f0de109261198297066a1ea43c59687016615bc3788b74847f130c2e385210a2e1c74172817900064ee411f8233052e0cd45ac8b4d166211fc1eb839f0f521eac3c588010e665a1c124840102be13621cfc233066a48a211fc233052e17b419a8581215e06f4ac682530f0a497c0fd858929b22daa0fdc233066a48a460c4179800619d453983350bda0a5c119839f0ca612142469621082a17ecb40823f2e5e4ef40fd81bd0b02260c0bc8252882b000c5398233066a1b4c5ba86f116c617fc20a85350b260f4c5a086092cf50e7e0018a73073e2dd414b800312820dc45b197212d351bc65088b62873f08cc2f686d3000608845ac8b4d16622d041eb84592fda13dc3048d2d25bd0b9600185c70e3a145c33a86d50982130c241932b2c364f0cbc985cf07a6055c19984990de229cc11982970bda0ccc18e87a90f16200412981bd073e0b944f989828de3181c2de87810de21bce283850915191bc630393d50ee221a415487a510e629bc5328a632f1a1a5c53545c78cea130c25a93a1274619dc37986f106660d042e785e50b8e120c99592632c625e0c27a815712820dc45258a53146e294444f82970466504c0dc96c31661227e25a8ac9113e2a92529cb1916462946a4381b894972c745b88a43965629b4bab8b3a8b8f19d437886f306820ccc33b93a32742130c2e34a11896a284251bca3d02d9171e2f285c90b8e1c4c51b816d163228f6594842f16c51f265888b1716461f2458a4a37896a06e4b2a8a11966229cc5a6868514211c4e58e827916e1171e0078a370a6a1a5441b84f10e2613d451e8b9314fa2b942e38b82947b2d4ca1688af02be156423f8b46946f30345cd816d17ea057c27d823308fe15641eb8bbe9423164c14b956b142221342e0957494430f642f14a19929606f41cf4a11aad659e44264a0f8b9217ec37787292fa128362f6862d073e1004be449fd84e603bcae08da693f7488c96d49f78006562a4dac33b28060a5c98e495792ae5e0458385931611255e580895715fd269e4d389b493db13ec2828bd8934f14042838bee929f1a4433e89e50ba5) (q (ReplayFast.packedGroup 6 0x2de1528006814f15041bb40838772052439d403188864fca00cc0e3007a4d64a844007a252001c0188f8505be3be40a09106800f006400391410a32452c0188f85228e015c67e981f1ff6133cabc80330236122c894819505d2397433e810b00d32d0c2838b58800f3be400c8007096a00c47c2805700d2452c29488c5229a0ef408380311f0a607c7fd95dd093e44d41e0814d2af200d417386c280d300c47c28007007e33f428e88d7227e0ee40538ffb29ea04443ab875901061d046d382df2af200cc17190dd00a201a4afc97db040a45344b490b880d3437467e806913fa09cc12e81db295e1d9446381ef088242e40db859a814f00c47c2826d000f049c00c9107000e369c3b087bb268e45343ae877500623e140a580ff014e02dc1e78a1b116e080c11290dd21720144ae88db10a8244bc20794de816f029c0188f85220e001c6d387610f764d1c8a6875d0f8a00fc25a8cfd227e14a41dc981f2af23fec01a80b72b1e1cbc17e89c305d6579c17889be816f451ca578765083e44d4233805314f21d7c1f9912f2bf6270a053d107000e369c07f80311f0a052c8a387610f764d1c8a687af0eae1d0425a981f1ff6029c89f852904e61d94ae091352af205dc12e8a7900660e5c89795e90d6a42e446390dc814f451c28e914b058e0fcca4c81951cb9001e3b087bb268e1ebc3ae87750e96020c003806b01d6038c25d90511cba1474356914b093e44d2003d14d079e451c05980311f0a001c828814b0a3a041c50d80a7116e452c1128ffb21ba133c85c82c72b7a13bcae88403049e1182053c3cf0296041c50d88b7044a437485c948502e62182041c75d0e9612d48a380311f0a44fc298840102961f2c0e6403180323be40538ffb228e04dc0898031227e048c3ae874b016e450429483b92bb6128c89a80bb225e0fec3e58da701fe1d941398125010502eeae681911cb902de0538ffb0a32092a053cef9228e00c489f80b71cba04dc08780a6816f00c489f81711eea369c20f80ed1df204dc08780b7226a0eb48a3840108ce5ca409140b781f23be40878137006205c46d38f75031202dc897804f088a02ec076913f0a52054c3558123040608043ae872f0776453205dcda7227e0fcc8a381230eba1d840b9874b0f5e44646628476816f3be40878137006244fc05b81711b4e00048a340b7883e3dd472e9147014f029c04cd4bf2a1100c628e85232296450404c912f076a00c2053c1711b4d026628e914b0a46450467e809906ca3be40c985711ff60ef48a69515074202bc0cb83eb1cb9026628e914b0a46450489a83af006315c477c4019a0a2001e8a380311f0a3be408780191b4e001c17f81a1017606348a581cb2c1244fc06b80a70ade33ec67b818306660d643da8401083259243ed875d08ce11bc3a5860908ee02dc2f68098803300c47c2818d2296068405d9129039633f407b80192b82573c13e8ef9226a15841f9840b0501001e0d080310396001c09f81751b4d04fe0188f85031a452c0d080bb039644a477c810f228e582489f80d7014e15bc027813f08025efc17e8747296a588a0c4c03f1df1035e1d683b3226a5734897403186f200c48a5818f031239747fd9129022e0b7c0d08007064607c4270932b2786124c24183e326f202243ef4031834200c489f80d72c1256940bd40d786f24504018913f064a0764099814d1df2563c72e80e522520bac17e80d6864b0ed41d7912f226a0b561b294b881af00fc09f806f8e5e1d742d0403183b204cc0a68379228204fc0d083b900de00c401b80d72b1e39740c38ffb22520bac17e82d481af03cc0a68ef9007e021409f81a101ae0364222832505d606ea192d13500a6485412e91410772022c04690dd05fa1cec3bc81ef118e166c85c95950b6615542a794472e2101be894837922820ee407981d90266053477c803f010a015c09f81a105d6437417e80510e761cbc3bc875d00de39740c38ffb05ab0c940798ef9007e1cf43a482d51b4d01be77c813f00de029ca5d8ffa80df035c01c825d00dd07661bc9141027e00b408b8ffb030e3974894856f06f610f4222913f226a0ee402982df05de441c77c811b021a00cc67e89d70c4219e4afc820303b2270a1bdc1171ff6061c72e81a1005a0de406c80fd0a610de609f837909f244a488395f52a4e3fec01a802d021a0bac0c38ef921ba0bf472e80510ade1664a5780d92c42369c07e9135227e0eb41bd8401228d166621e8445227e44d41d689d08adf038407980d9087a44fa27cc14f229606240e6437985be44a209fc13f1df1049603b808b011a028a041c137021e1d4c09182030eba1d844ed83130f7e1eec8a6912f06f21664972407f824a020c092807e851b23947064265845e0a3413244d9800608e224cc99b13821fa44f1448d8a02066223acf1d1ac23c941b38dee88271874209980314f511760018a6e889350ac1ec87f90f2510562c48583173910369ba89e4861b0cdc18697fc87ef23bc181835a877f17dc04a963d04a50e7648597ac864f10c43ea957e85cb117c22e92b883a710bc0e942c9a4be057c372899c855717b414b82798f16200450c42498bd65b2a11fc6050f1d073e14b800314c105860bc8689039e058488d8869124e0d04400800314c22ca41fb83270ff905860e781791656249c5df85350d12) (ReplayFast.packedGroup 6 0x25b4b5c8b6f167e2cbc56f883d163506e63098b80835b2c6c3eb860907aa116421841a98a121844065832682d71a245a54043808604e45b981b9054504e60d48b7525fa06b40b58b5502722c7c28581ca835b05ac5aa8139163e261c0ab961a835305ac5aa80430a1a104cb33940516920e9c59e854916cd05ae0b58b2d09d617d409c8291163d05ae09c8b1f066e057c98982c910a6515c9b487ab16be1ccc9dc8b492d522cf209cc1b9008607345b98a6f03522dd409c8b5502d22f9c5a48b3d25b621a4950974f2c6205ac56e41398372010c0e68b7303522dd409c8a6f066606b4280886910ca175440092b7165a4da45af92f70b021ff411c4139923a28a45aa81b9008607345b981a916ea140409c88650baa4adc5968a6f067646a49b48b5f2772144a0e6c3410de906a602181a916aa071e28688d48353010cb1d804328e20ccc02181b902ea0c8c2688b4916ce065459696b3167a220c1ca91ae832b49942758804808729bc11c8043038e073438e8b7306760a5c40c8853265a06541509112832b065458f81a916aa0cb45a4815709a9073602181b910561c8a021c195163e0d0439181c700860ccc5b9829703aa06840e981c70666065458f834116e65204429932d035207345aa41d5a63a52020e6cb2d24ca2d220e3c5ed052e071c38e8b73067606a45aa84eb165a0734021835d0342074e0ea81d316790756287972283a71c745b9833b032a2c7c0d48b55037224741ec84ff03a620cc41892ad256e1e44bfe945b0c6e2b7426d861f0cba21720e9c609052e1c745b9833b0bda07341ae81a503420d640a28043122e246c08396e30c5a0eec22a82e501b614ac3878f12839b1ed43d98801256e4da45af92f727721604b718b3c838f1c8c0ca8737163d06560e68b73038e065459641c7839a2dcc38e8b75038e08e20e6c337039a1b7418b81a916aa06e4b2d815f16ea1b5c11c8a6f068a0a5c4119219200a3fb492f8b5f0e1a1c3c3848829138a16b43d8867913ca08641ae41cd83522d540ab81cd09ea261c5ba850f167a08e409fc3d9027d073618b81a916aa06d4b2d8b75047206a45aa85e903aa0a4433484eb16be1fc459641a983522dcc0e681d316ea08e4931932b2c362cf41e9815702d2182458f833703aa18d43c08a6e83ab0c34b7b41d3839a074c8d18b1e83a706a45b981d3165a17d448e81b90d962b741b081cb83962cf20e9c3e3039b14345ba850b167a2d249578869254206a45b981cb163e05a4537974f28d22b720e5c6110b6229ba0d4c91d10922c7c11c978316ea06a459681c7885e29ba0dbc4c5092506b6280965b02722c7a0d4c6f90e46065653781b90e3a08e45ba81890f322c7a0c4c6070bda0a5c119827b066a1b1441888a4827f0cdc0af82c910a6513cbfe87ab0c6e155a09cd44b10aa2b744c28b66824b41bc0d48fa0821759048888386820f084c10b862881ef41e42e1901081c7411c72781871fdd035e11782aa817702149d940a7a48201fe30381d325dd007e1eb85e2801337cc03f801f001239b402d8e8d00ae384408785af03560c8c0988e9909460ebcaed407f80b63a340048e6d02e6388c02b8e1100fe37ca00fc0091cda016c74680571c22007c0b98df31c4601fe0c98ea10a3a146474a8e99075a128caee401f80ae384471f8139062e01dc03a807900f616bc06781ab034a0ad426e8df3007e02ec733805b1d1a016472580571c2201dc03c8c6d2b1e0b8416c89df0c420c5434c86610d6e3a8c74c820b09465c92004c0a7066e029c19d801f001238fc03f817100ea01e444593c9053e0904003887f1159029e0048e3f00fe007c33b817100ea01e4053895327920a7c12080b1a706001a053c335003e19dc45d401f9be6016472580571c2200a403c801f16fe035a00fc07f066601dc03a807900f6007c9cb833b124901fe6a88df300fe015c70880591c9637cc0538e43005201e40eb8df300ae3844b27875d00b2392c0538e43026e002471f805b1d1a01e4ac785551d46082c1d887cf0952001a03fc0571c2201647258d51014e002471f807500f201fc12682a7000d01fe02d8e8d1d060eac02b8e11026e354405d964f0eae1d743b087c30e961efc3dd807f0a463a642518451097a0d8ca9f8376814f093c5bf40418a82285c0914009805201e405380d700ae384409c805b1d1a0164725807700f2010410280b11d06038c6f9964f0eba00244988e9481c7016472580571c2235441278b7f1be502c602c8e4b040a015c708813900b63a34ac783ab0162354439f824f2436100c74e40b19be6015c708805b1d1a01dc03a807900f6007c1f98918814f016c74680571c2201dc03a807900f637cc053873f0162002400f83f312323a0a053c0571c2237ccb27875d0f7e1d6401f81390176399c02d8e8d00b2392c014958f03d63a8c0718e43058a03dc39c8207000e041c74180a700521e82083c5552c8d03de02d8e8d00f231b41d583af1d063a642aa94d51395038e02b8e111be6593c3ae8775007e04e402d8e8d00b2392c03b80792b1e08140d697b9038e24c43978d510a823a541d595131d0502ee02b8e1101760edc6f940d783aa390a05dc0571c22016c74684a71d42128c74c80591c960824ac780bb1d2a0eb428c8e3f0162189c6f940bb80ae384402d8e8d094e3a8425185151d31))))) (q (q (q (ReplayFast.packedGroup 6 0xc3fe8886840328ec02188fb116a559c4ff41fb802a006404e9353020313d442a88650ac6147c0138025005200ac34c8721000a04045188219175207ec4ee89bb072a08040ab8169130e251a0fdc69910aa219c3ca88690f4a1f54306868700960f644dd898d08fe0e5437494f103f612cc21a820b077604f407492b884334adc95684f50a1627744dd938912d64edc4fc8ae31159040627a885510d2200408082190ffa22ea10cc5810b06281c336821912ee000c4e482430aa6267a121c05b0052015403c844d2d1508662c19545140d04062f484f510aa21a4400860d020218a4001824c8203016c02a85810b060404151844d000600a403c89090cda5a2a080c4f50202044e00188fe8203160c2c0885510d21f541ca87450006242497b88f2813b027438f82e2813b005400c809d0202291c12789288203158c38e850f0a1a28ec518858913a5027603c80190ac6005403d85b30a3e145c02a805726621c3c287850d013a266c11c8499024a5e0422c89ff25ee25c204ec0790ac601ec2d98027004a00a40158665013a2ea44ee89bb2fbe1fa44b5978125ee27e204ec6650c0a162404e805b00aa015c8dc907715d2383c2518e8a813b55cc44b4019813a005427a81010e3e1c84089801900b6016413e868f0afe15f430c8581132a267c4658bdb25aa4f52089c05b00b2269451186192871040604e801500b601640898fd9020208f44d24101802a016c02c82190486266c51d82390c32181c080857a8487016c02c8027004a00a40158243047a2ea2121c4f52efa21a4400802900f2090c4cf824b0b02164c4c588fb1205092e3fe88908487016c02c823d8c32523a10ccfd92661044e02d80551322143c22681132662287a089d4e71219027600c805b00b2523c00a807909ea02747ec8723022601ec2da807711f60c54493861b069e2402089c05b00b25b62080c23900f201ec2c085b5124e22d44a680a584f620c43fe409d9fb2016c02c872104fa1a3c2be85810d760b8c02c805705f20ac498f88691002249448a8bdb1185005604e8fd9002a006650a80031219005602a805b08960274155807700ea01e403d871f014a0164025810102260a0414f8e8921da476c1058219059604f40c5819111c640540b880150032370210cc05500b6112c04e82ab00ee01d403c807b0e3e02940898281053e3a2429288e72115044e03b807500f2027403d871f014a015402d844b055604040cb805500b6112c155850500aa016c225809d055601dc03a807900f61c7c0528113084a3a2c4dd85891381044e02d805900aa09cc72385651d09040602d805900aa015c1218101085a1094704410180b6015402b8fab0852381a04ec24b02020b84162809d139e13f495881790226238c29588c1096a2704332868104d6219c43287f5256e1a8434e858125ee26cc1a993688227016c02a89cf09fa18440d0967d10ca21b49b6923f256e1edca2b8933068e233c9ab8896813b092c08082e1058a0f64368805b00b2015402b84f708fe0a3400a84eb05c61844957868910ca4ab4ac2811305ca149416584a31d12348c8768219013a128437086e3066e0cec323922d03660abc130823c85cb015402d8057051a061447142e3946a000c49442e180aa016c02b82c5148e13f414689c909fa0f6402d805500ae4abc23f8865255a136c23581910a4a3a5a080c24b058a016c02c805500ae040452389eb26560b8c2eb85250a12238c4e4828d03163a24a478131872a287a080c2c50d9a016c02c805500ae04c44f7887513564abc344850310ce2194146923f256e04ac170893505ca14ac47184b5098604040c589e318ce3924744866511d61294aa981b310810b9602a805b00ae140c14685250596128c9b68e89068e032c46942e186722272098c2c507c60b8c29284c30262216442987f5244612d402d804b00aa015ca0c897d139e2904342850505c21994350889b051a238c22b845b042e189c9b74131ac3605a4171813109860f8c172897d23e22902172d61b05c6016c02a844b0bba0b62171c48307c600ac03d942085c3015402d8057051a3a448ed88e709465d7416542d982ae05a44c38130858b015402d844b05572654151c00311ed0a7e02c80550aca392421390ee8503016c02a91eb1d3e109c8fe427d8d1e10da139c05b00aa47742168e92849f00a4015807b068623ec08584732945093644382971229092e390871d010e092a0edc1db2265092e02a805b089614ac12585dd0b962692125c05b00ae0154225824b1376273c4c089c1051a0934a968e911366064488881732035093622c81792daa23fa125c24b00aa016c2258027004a00a40158057146a2ea495782cb051a219424e84a3255a3a248ed8191084619d426d88a113b9092e02a805b0896092c4d2899b049a0d0c47b424d80b6015c88884a1127a262a125c07500b6015402b807900f60054165828d0946476c22c8219222216d48f58625054e44ca10cc05b23b60154744813d02ee11d46e0810f0131081618589a28403016c02a8057088d02de03a807904ba0a4c05b41ef8c2216c20f5c6751141005600a908883b73964213913a835b032c0d641d985422c3c00341d7925a2bc2008c3df00064bdc008924883ab15cc0e9c2a1000d073628684e509c6175c329955683972c8428683e324c6) (ReplayFast.packedGroup 6 0x590c4f240d78666035a0fdd42b08a6032c22f82352aa6098a0fbc1a3243e0d7a0f7c6891221029630380a483d31a54b5f41e38bd21994bc6839510364b2c34192b7106a5ff41a896a483930ee41de91dc838b131400f41b18526001a004c0090e6106a600483a2831300243a8416780121c120b1c0090df904f600482fa826300240b340d180120342097c0090389049e004836e81470024051411580122312089c00911d9042e0048aee8203002445340c98012291205bc009109102b60048a3e813b002451c4091801228ca03dc009145901e6004836080ef00242454075801228a202dc0092be50166004816280af002421c40558012282a01cc009140500ae00487268053002429940278012279a012c0090071007e0048090803319bcbf34017831a38ba00ac607015900260128915003e009451880190012005403a807b1376027411c8665002e25ac23d97dd2dc2277200bc025002e007c5188019002a11c44ca81ef1159005e00b802580060064303801508aa00945c488fe804b21a440092a9110d005e05b80190df2007c391800900ea01e41538007002e04bc0019469128d007e0048019002a1154043801f004a009c445894d128e0a5c2f68607102e5642013c24f0032005422a8887049a245419a82330bda181c9219308804b19d4015807b068244340858490803f021c39080c8803b17fc0c4401790fe22b414588e08013005c004801d002a021c03a807b0a5a05cc37a93970279005e00b81131375005e02c81570032005402a8169004a11c400b89eb1462007c4bb4017804e005c4ee402789d625ac00188f2804b01540b4815700321be40138025005200ac49d805705462ea202bc019255e21a440080570032184400a84550b720f644ee862d052e227202bc019255e2194956801508aa016cac294f10352276490a88d280ab0064344815700aa01dc02b8953133e5dc4432923f282622ea02bc009003217740ab86f9002a016c02b898705b224bc95788690f4a04041a79215033a049c4dc884f072a16048f68faf0a4e062c6f4410180b6015c8d68fa3094646da03bd26300ab01dc03a807900f60ad2004c0150a2a146c0ab802b00f604040b484dd0a161da400a85150a3a146c27a80190df2016c02a8057022a06ac00493db069e062c90a8fb30262261c412892e826304c44cf41159266261c4e4410180b2005428e851b00ee01d402a805700f201ec15a9327020206ac1918115135627242758178822b015c00a851b0a3a015402280090356145403a805b00f24f6c0c583551f0a0d1c1524101802a006437c84710a25016602c80150a3a016400a805500ae146c495405980aa015c15b8019002a148c2938059241614042ee92631355016602d80570a0e3f0c8f384a32405007600a852100ee016402b80790e42093c18a94ff26760be200cc2e3003a005428d807500b6015403d80190a220f8c23d4019803a006400a851b0a4e009c012805500ae05bc16b401d803a01d40138025005200ac02a8079054e20dc278810111c204545d4409d8d22027209ec88d08f5032602d8059005601e403d97d327421da42e4841d0b19007651a807500f20a9c45f8297000d005600a801d0192000c097c07500f20a9c12680068193032451886771229032651a80c9132a14e44dd92db04322192064c055146a016c0fb84f5016e08e41358865256e262445640b78d22027448a404b92b621a200ec015003a04bc00c804a803b00740138025005200ac5d4800f1fb200744c8802b005200940138ba9016e266c2c4807900f616cc4c0805b00b2015c8f790f70946150a05bc01d004e0094014802b01922ea441b80b71195032600c8fd9025e143409e89bb136e24cc4d5853701920c842f285e92fa6272209ec019025e143402a813d022a032209ecfd9033a276423f88370ed62372097c05b00aa07da093c05b00aa236a064c0190192049c46740c980320324093c04b2759032634688e1001e03243f488d30a1a14a200cc6950692006208ac0cb0011040643f8006819316042c186c10cda2362050c4eb0141027602c80570409012e02a800900ee01d402d805700f201ec28682b50cae109c7d98191202d0076287853880330ae496c40178006241200ac015003202740808201047207ec100805b00aa005c2268a3129ce245200bc201132a090c00a8517002e0bfc02c805705620c7c17c40178032005427a809d10aa219c3fa820110f6040443687b710d21e9443586870a3e06c4417883f109e1a7c1f3838b072218dc31c8017028e12ec3f68759024e051c25d87bb0ac6012c0d2929903c604bc0c581870192045400e412f80aa01e403d85b31be1005e0e4813d09761fcc3f587790ec604bc3b380171dce224c1af41c980ae07a20d8c5810032005427a809d10aa21b43db851f0a2e015412581b103925ba2125c05b00b2015c0d18631027a07a64908f5a8363027400a851f0032080443d85910b1e13d442a88690faa183402d804b00aa1cf439d872f0fba1de43ae81b12c9e07a40c5937083d307a4219843507aa11ba0f4c05900aa15946f141b180b2015402b81b10aca3db42138dfa83631e9430686cf0a6e016c02a80572eda3eac7038fad08de108c06583ff03d206c44034243922a08060fd80150032027408084f510aa21a440082010b12)) (q (ReplayFast.packedGroup 6 0xbdcb4888d7029a01243318133040605ec08680b300ae02d41b8804501c64e0cbfe885b102606a402f404581aa1c7438f823901c605549c1805b0d4a049c25c80452bf23c3a0a8c1370e3e20a41a481470e16099c13689512ea5052e34a86d727e64fb42bb854d0aa202bc4d7811f06d200920a4c0d32706065402d4147826e1c7ca288349004256bc9d9871f10525ae44a8829882835ae401093c4826f04dc19e87e6827f397c0c58f86826f0acc1a4867d026e49dc02a943c826f0d243768405026e1c1c1f48974826f50f42ec9582824f2a4cae48aea824302f4093411b81962e0a08cc157130d044e0018b1880131a4c36b834d03fe53acb6b82ad00125b3c1464111866205d4194410f8cde1aa434886230d8d007e1838309003d042633b95ad020b4e849d186f681ff147c28e86c9116218bc11c40f987c61f4a07ac64f092503c6348882081d72db44d3409381262522072c2b9022503862838178818f48348fd91e91f8e48141cd8dd280c3269c0018060816302c42808507153502c655684fb154902862f9856c813f4b4c15b4099a84e561204bc26b0ff61ffc3d3864280e320dc15080b080df0d144b6800080db15fcb2b857880d709bc15040698cfa277c1cb40678bea0f5c05040618df201a202ec4ff027d016e09081d680af17441574045875e072201fc6db04c500d63458814805b194c4054013809a1c6a004c64905e900060168f9d0012000483582e11359000600480e1000246840168f9d00261f442519193006a39b4ae78765030100d6000802d00261f4415580098012004e0168f9d076e3c32004c001234200b47ce8f0d021e04dc02787d10946464c091875d001257dc6d88035233500260168f9d1e1a043c09b81230ec21eec3ae87c50002468425191930fa201c425f8699002641ac00491572eca082412d90e6801301c41018151001246ac10a859d22320414189851d2316466c4b791a4801305440168f9d1e1a043c09b8009078a466c4bc805b1cda36d404c91a48027068400091a1005a3e7425191930fa201140c28445200e461c02e93c4800300048358057005a3e74786804f008a061480391871972001c0338627000241ac0168f9d030a401c030919b031a46a402283ad0766464cae6918a800300b47ce8f0d026e00fc02781530a4614648cd91a9234a5cf40c980f9200e461cac381711eea32e413f8db5083e001c87380ef08020004103969323160eb41dd91932356543c6159157218221840094067840e084c87382dd22ad0186835802d1f3a01140c6960923510176328827f00ba001a020c40101d612c43a187db053611ba01ac2d5231500b60208035005a41aa02bc0f3233603ac07280571b6a04247364041806a010429640579a3603c407580e5223236d473694992b6e10242088270806b015c8d080412352607c8039579006a046c7868061234a53d43b087af078e0fcc16340618082015c294405d840e439a02bd1a5303e401c291919b1a3655e4086811900ae462c4e582ef230d015e78680412352133c1fd84ed1006461c3ad82df024605048ab404180c21464030804100ae36d407780c680af010402e805723250176030814b0eca04cc736803501d20b6202bc05723160184166915700de401c78691a1234a052453c80c680af0184166915700de01048038f0d0222468402b911929ea1d843dd814b0a3a466c07493471cda46ac1e5806c80af3c3402e806b0e3603d4736919b0a7a10f4bb34041a342015c6da806f200e3c3408882cd22ae0524033919300a60ebcafc8213041e051c88c90c12316010404f406780de401c088806101fe0b348ab814902961d94162958f2bf2080c10b89db2355015e166915723420524037900700c2052c02b9193058a04cc01a810d1e1a52e48cd822907fa462c16581472bf1015e1669157234205241d7803d00a6015c397875d00de401ca5d8f0c80af01bc8038097059a455c030814b0426085c0a391192356019c02b919a855703a4063c51d233501bec0f806080cf031c8c54061859a019c8c9906b05c2455c0a282ab23420b1417184452b9a1ab4a57918b233636d4037806109610b8e033919305564684162906b05c2563c03742ab80ce464cafa9007078641ac0c39527055639b2033d06b05c600b6afa9007059a455c0c395271cda461c016806706ae001a171d1a1075e41ac02982e100de0b3616f918680df3c3403791a0828f455c10782cc80df41ac01f814700de455c10490e705d6461a166c2cd21810b8607980eb01ca466c6da95a51cd90b161dc82c505b352e48cd42cda2ae082410b90e712e646aa165c0532b1e57348c942c5875e0ed48c98365231508a611494ba856f17f433c83852a824bdc1ef841b269a040c1e785b3003e131c24942b5806e0dfa157c5d913c1050e0a1879c855700d4ae942a784962622152d419253e5d3a009c04f041e25fcb2794cd0eba004c59c42a384660cd4bb0429f828a1d32146c9bf02650a0614b8bea84fb164c1be427387b60f74392426b89f649aa0f5c08703d5059e1a48167135d098e24382c110e501a6280806884c3120c4ef4047892a011c249424f8b0a16245cd41398cca136409c424d8cca55bca01424b8aba518a121cae500062b3211ac29703a5086616e82cc8127024c02142058c7a134a100c2b10cfa) (q (ReplayFast.packedGroup 6 0x6a008c5e70bd62d840088b2e807708e456d8b6f14da19942fb95c926360d1487d80b303425e9a01ac03500761c7c00182390ace002c00496b908fa120c0208af100922be2020c0410bee2aa43b58049179d010611b8665066e57b442d885324be01049148bd880834a8419b82372c5e034ca1540358e3e000c11c803b0cca159c00580092d72008438e848709060104b83805f177a0f2401a8aa880bf199419b85f5245643ec42f81570f6e017c0d0817b01665724554405f82920d72020c71f000608e401d800b0ace11f400496b902be0104024c15f066e13ec07d88532bda16ec024403b8006159c23e800b00125ae4010871d161a30042438483182a057c3b584fb17d2015c01d8bc480af0f24150938303e23fda01dcb0d0ace11f42418c1509f608dc4f88335158500b61eb809680170024010871d0e3e002c01680030ace5ae41218bab171604e4931848717265f345bd83c914fa00d621d81f12e6e4c6a016c00b0042002438e871f163a010cb5c82430c160a4c931861d0dae2c5c58a84fb164200b40088034805b2c8458881392739002e38f871d00420024b5c82430076002c9e2802d16262c5414980cb0a0a0a8472c403b8e3e1c7401080092d72090c00593c5000600b634a86d717162e0c08d85051cf21c3458e8567090600b2005c0210012586c0058b1d0042002438e961b00162c8400496b90e3e586c00580430e3e1c7401082430272182c149800f2c362c5c5898b152fbe2c44be38035963225b413e400b8e3e1c74010800900161c342b386950dae00b61588003090a121c11c8bab17162e4c5c1813913da4e745bd8013033a01b416e81fd05a6009c014928d017a5f1c2fe827680271fa42c092f7049d002e2b3867d2d72542c908872d07d2067420285c925ea16ac009824f201e46fc8dd8003099e2e4a004c0210e3a1c7c28b851f0e1e143c2868009001600b42b383e903be159c0be8003090e0ccc5d58b8b17262e0c0bd8493032a0f349f98b7b033a6004090402d8e3e1c7401085170a3e1c3c00482c30017143c286800b0069004e11c8b95170a10543f48b8c801713d42b383e903be000c11c8bab17162e4c5c18493273e0f349f98b7b033a5f1c1c093ec80131434385850f0e1e147c28d85170d2a008438e871f0dae0024016817d068a19f40bd94af0d4a002c4f288d70b5a017c15f80e307720d5c7e88ec91c5e0564009402d8e1e13d40ab802d006b25b41a281832ed252bc08b8e68805b159c001847d182a2fa49d88ac280131434287803502ae057c00480030585002609c833700120254554400997b2216c95080092e9e2aa2004c85917de2f6427a86950dae2be40048c11005a18845a94009acb2485400486790fc900d619b850d0a1e13d434a8057047201cc01d885324be0b24b6e831b17b22fbc57c8645055200d44ae8c10807714341768665066e143c34a86d710ae1b9c04a922b24be17943d8893f015e04f433e816f0992043417f95ad2b5e0b441ad803b2766069462d8e69024a048c0ba875d0f8a1d2c23780b911a101ce332833720123f44805900d034603cc1dc807310a6215c373922b0f5616e423787330fba1f6c3f78755097609ac2764073a4be0b24a098aa880af0cdc2f4807310b6200402b4073866e04e4bfe4057a542214c42f925f05921edcb7e831d045a17042e28003166a2b545a1838f242e2d42024c5b90ab1011619b80fb08fe5cec42997b08083169c57840218692010417f887d03be088c38f871d00420114a8581ff0a2e146c28f82a1101e0354a0d80cd12a2010c3578301057e0ee434d804900ae2cec4898adb01b6436202bc05706fa2b7c4318a7080af182c3048ad080930bfc19983530b15011602b83490e3e008402082ff0446011438580490542506c042851f0a2e022c2d582ff12b2024c039408b80820bfca0d871f0085012615c94672e1a0122042c05700820bfc43e82b90692088c022941b2b1a147c28d84f50e3e1a5436b92490cf226bc4f292f502ce11f402a85ad0bca055c194833300860d2402082ff28361c74010808516de2cfc5978459057d02161a480e50e3e008415c869502721b9c42d885310024cb4042808b016a08fc92b8bd6816b0d240728b52811705e45d880351775021626b84db07b250b411f8bb280af008402082ff0446011438582890092506c4a840498572519c9bb80bb27cd0116a28968902e60d24b5c82a10e3a010417f814101ca015a020c0410a3e51440b9968880830104b5c834900824b0438e8049008a0a8402bc29901a64e0c14c84df043e13ac27f849b079216a40604041808251a4024870b0692010413385ad008a015a020c71f0692011402485170a361c2c06e90530a1e04fc9f3808d0116021409a946b10fa02d472f916122ba457c88083b91b5210041b3804122b645641b2803a816b0ae40ba81112b125dac4fa814b0169037602480450692017e8298ffd030e397a024c0450692017c06e850f101e4f1402440dd8282514202fd6b9008a51a428793b3010a015e9f3822280933ff4b559052808b04dc38f95af0572008402280dd2766519a022c1370e3e20a40a3870b0a36008415c95af2b5a0d2436b826702a20cc4122832b048e01140bd8057016a4fcc3f893ec808b0ccc38f88290a36145c34a95af2b5a1c7436b93cb074a) (ReplayFast.packedGroup 6 0x1d437c8061067608bc03e848e8113002c02b8089160616dc19d824300ea2bdc28089f7091d022602b904529d6044c00586070b6208cc13d8335295a281461092ff0f0a20c40534087973e411458140578016015a042c68917ed015e02b8b6100ae181c0428cf50d120d0c5fb408590da1edc432923f10d220043c5805706860cf4502807f173d015e02b8333052e17b43038085050e55cc1df83bb042230dcaa39301136a167c0a287c70f460c12042c33300ae01f633286350c660a5c2f686070d9e33d410d886910da1e2c40088070f6e5a1c4a592a901360fd41ac835d01de084414f40799412540202bc00b0abe002c1178333067a2b5c303805719ea21a440085ed052e21b43db8359020e0d740d281a304364aa41dd878b080e1e944c28b5b174a5a943cf40578c661a1ca34898502d230846058501091d012e04e8714808f14dc30682588017011c00586770096001c41b89508097011c0059506808f022402b804700fa012c266807900161b5404393230cea4e8c29885290926161c08494ff020a05dc0b08967011e0ea41e5851303ba12a410680ff083e031c0428401047245dc8fa869b2401022602b804700fa01e40058087264619d49d185310a5212540d381772bae121424981050212554404783a903ba12a410680ff16e202162ef867b01da1d4a02bc67500164e5403c808701ea1252025c00b264e01e40f58047001619dc5ac8b4f00862d4c02b893d0095011e03c96450cd6002c043804681071a444f2407d801619da03cc00b274101ce15080d3000d0126121800d854206c2005c009001a0124039807900162eb203cc073001a00240018b23000600340048a7300920024001800d0bda0a5c119833500f22cc40f58b5924521ea43c588011296095c0de80b32492125c5b18b410b265b8a03cc335046617b4369807916b2498c5a0860907aa5fb4b8d883280f30f5c91487ab0e6609ac5a640738092003400487210682249c043882b0bca01cc00182b32836124ca118c2705fe0dc43298a13141e30ba039c3412c82249c05b8a7316e22cc48228ae116b22d8c305822f0da20f5c29a85932cf501263908048803b06940d181fb2d2500363908049003a01cc888800d0d021c840b6807914fa01f452b974b10ce29b44b2910f056617242f2881d0b020214b9c407da08a29f203cc00b003b01cc888800d02da01e449e801d009501e60399111001a05b4055868105621954ac8407386860d04039800d001629f202fc5810b12017a039c3410666003402580732b2221a4432886d254248fc3db8a5f2dfa2922039c6ef06660034ac88a5f2cb6299c03c8a6300e616042c494eb14d501ce434880104924f04530404b82da02ac333859311025644a9b952d2caa22a44348865053a0a6c409923f14be22142a380830eee08ec0e181af06310076ac8886d0f6e219c3fa88690f4a204c34086670bce164ca9b952d2caa0fdc2a38289053a0ee44af821d108a15a4535400d803a01cc390804b0c26003456d86970562283ca73404b803a01cc02583350b7a22bc3408cf510d2219491f941302ae01f456d94e72daa179457382a304b22bacb708af880fb0cd43408cf510ca48fca09886925420a2ca4481871289012e025801d00e61a0439082432e96244458e886903be0ac403e94e7068623ec2f28b9b12c61604bc094d9033901f6309822f0d9e2e0c47d96d517365d0c5bd4073803a002c025801d00e61a04004872101d6518c15894e7068623ec2f28b9b12c61604bc0899680e7012c00e800b1639012e00e872100965cd40398adb00e61a04ba58613122221a4433881325421fd4380834116ca077c487891322222d7433385f300fa16042a285470bde1a740e081bf06060ed40f68741018a1caa03ed4d92e9e2cea039c2b9062e1a0447a8965067e443c2e485e50bfe01cc29a807d10d2258c2c0808517820034583822f04b202dc60840858d2e15e4394821880fb1a04ba5946316da140457c407395fe3074488869703be1ca42bf85792cee0b3a025c2b9003a1a0439085370c1a5cd402588f512ca0cfc2f285ff19ea21a405b807d12c601cc57f407d8a6e158cbc0895700e72efc4668c0c8097249c30685370d025edc67a948b300e21a4433881325421fd45ae8adb0cce17cc9e68545016e1c0491981e506062d4c06283d706e9007600e91110682007488885ed052e181c3409591043621a42c085890096035c119805f932e090a00ec00300121c8402f80570039017e14b97352a6e17b414b868115ae0a94488821b166e077c2c094d90125007658c801d1479015e14b9536809717b41998278809308e400180428083305c0018b588077076c4b0807c806b0024391402d809606e2013c7bd0a6100861ca80cb1ce1006e32f82bb023a0242008c0270159002e00486990e46021c18b800b056223ec1a195392daa1bdca518089005e06d4b15400b968e1a14536833500162dc45a985070dfe498c4328b3b247e0a8ca08979f02c1002e19a965b16e1002600496b90d2a008438e871f001600d401d801100862b7c56983370bd257b442d885301f62b549e1932b18522b442eb8acf03c614143c38ad8802300ec02180110cca0c32008c60b052608dc36b8b4b03962d5c0af84fb08fe112459f861d0022006c0168b2e8037015c4b683450542)))) (q (q (ReplayFast.packedGroup 6 0x41144e68a4912a211f401c81452e562f6c0ab86890186178c1dd855b0b8a051a0a4c0f301520cec08d41478e0609a4105804c8237299c2758a6081e7223c02b40c3834604ac0cc40a980ae0ccc03a405782420cec19b8056811f000c09040838c16020a02dc00909e100c6320863d25d1009e00481cc8043022460380212e8e03cc279898517f618343439745154100860448c0700422bcc0218aa10112301c079941b05fe0cec1458936804301845f3898e80270d2c007c009106e004c007800909a207a401880a917de2be4608839501965cfca79802728fe1474010402780b60fc4013405b9d1a423c40793c50c0100c6009800f03d202a45ec4013801e016c0f4800909a2003c01884cd00262f845758b8302be046c80880c3036a46f42758bb5011e470cb1682a1061d023e2c092f7266a6062009c1e900121344007803107b2004c1218af1174e09aa009c1e90012134400780310c2a032c08d819d1716023c3f484eb0b0205fc00993350471046e0af8e7b278a4042018c0db01ba035c06380d107b20e649cc826a8043172457c8bd90042032c018843f1cee39cc73783fb1779023e121819d02362e0c3018b8a80432fbc57c8bd900423042007c00903d2003c047814701ee06ac004826d27ce51ac0dd414780121a5405484d10112051cc0f81b502e60bdc00082b10241051e004800f01121a540f4808f0dae13a44b3867d00dd02a6004850d0e2e1c6432997bc81131a5400493730b9a0d2415c963b28e202a40b982a1035609b40dd405b8d2a00242e693730112051c1a482b92c7651c405481730fee077c02d814915d62be41e68b0682930a840a48a9303760a2c13697528293032c73d405b85422bc45e7805b2159051e004861728a502a605493c50661051619d8a64828719a458c41418d8e0254360413fa04e3f2c0c88ea0827b01d4090413b822e074a00bc197002d02a612080a8809b01343b9412f83a204ba005c00b093504de19e969e8017002c0a44071801601c209ac00b21d5049e00589bc824b002c4d0412380160c42090c00b12d9047600582da822f002c9c141138016247a088c00b124500d60058034821b002c4f44109801628aa083c00b15bd041600589c681ff002c5c340f580162b1a079c00b180903be0058bae81db002c5c740e980162e5a072c00b16dd038e0058c0881bb002c60040db80162fa206bc00b161903560058bec81a7002c61c40d180162eaa066c00b1829031e0058c2c8183002c51740bd80160d1205dc00b16ed02e60058b4a816f002c5ab40b5801629c2059c00b178902be0058b2e815b002c52d40ab80162a8a053c00b152d02760058a80812f002c55e402b80162b0a012c02b048a058c19883ed07de0b0401240958d621af4450409385765bca048c0092ab1023e9cd947f0a61022e0018009001e01bca7f85cc811300240e34087800601be005806e810b20043c696da80e720dc0394053a49e1bfa027c053009e12ca00ec01d02d901f61408a9880af000c53e40518e2a0af415d80d0800b015c00e808700a2002c00240518016007402b8333010e01f43038cf5122221a4028878b04aa022203ec0570666007414b86070c7e1a24045935500fa2e3c1ce818f0a7d01f600e825d046a00d434886f900fa2f4c30c942f10d202149ea408b84ba08d401a869100fa17b43da82650c322f4a002c333108e59bc0028a1d17fa022603e82970bda181c67a821b128a214443485970b2a05143c58801116622e49544087803a01f421786cf0c0e0a5c29a80570666020c434911b0d124f5400586f9171e2f4c042cbe71341020e117878b0f9a22ca02bc00b003a01f402b825d0df20a8414b808e80fb08bc29a85ed0c0e1b3c03e972b106620c491692230f224f54215911680fb08bc29a85ed0c0e1b3c03e886927aa1084214922d0f261c0203ec22f25424794211911680af015c12e8235006a1a443038b870db60ae403e8bd30d1233d443480830d7a132c59f820105f1020e12e8235006a20043fe9719167d015e12e8235006a007442382970bda01f402b858110ee086c41a86330d121f845a58547037a511202bd4d900ad01f60ef928d122251140b54057833a1b6c5b4867d0ba619c40a78082803b17b402b800b003a10bc03e8b9f010e41141178235006a02143fe97ed0b022f7c0448c212eaa0f5c03a8c0e811320240ef81ef17ed02160058057003a10bc03e8b9f010e08bc2f686070d9e20cc4189223223618ec03a922d07ae303a03ec00b00ae0cec00080350d32007414b860700fa18cc34386892ffa0a1cab989b52a8e216c2318145042e1e2c20389b121fd01f619d82970bda181c67a93f710d22194436807d0f16200495b87b704624aa4626835906ba10040838145060a050c128401d8016015c00e8035046a000412e833b066a021a00ec00b00ae0a5c2f68607003a029404280872ae618cc10d4085852e17b400e88771062488c005808b010a5d2a00ec057052e1be42c0808904ba0a8400e808f862e0cd41a79108803b002c2c08089045e1a4402b82970bda181c0458a01140a2e7c03a8c0f054a59f45ef886910d621b495087d510021db43db8811222e4aa40ef820b01d20eecb8595ff003a5a4c3ec8c2106be04ecbaa81e7091a056c139408b8df209741508057052e0cec884834f00ae) (q (ReplayFast.packedGroup 6 0x36c06888c9019a0204069802704ba4f14065850500121434a0284e1018e0e9c988402781ba019c06986950112003c00480d1069a4dcc06b80db004e2324066406781ba141c04596e100cd01b6a09802a80cf033404580dd0d1202a40368067071208f40ef86ff00e624e2033c0a901ba022c0488865255a56141eb807303be019c11e40738b8a03740548a270162045c0394091a8be0372033c09101ba11fc34484ab096604ac09681290152289c045841f021203040598471018611943ec809900ce5614399886b0dfd019e08480c10b8a09cc0f081b301ae210c033409987721a24026846d017e02643b785bf2725030e045901b088a12dc28f901e80db0334054809101ba11fc045841f0d12042406080c7024e2154434886510d61e94956876d2b0a030c1eb80b308e201b425984ab105e15ac09484b50b02082c1de80bf2026406c21f84450bfa12dc091851f01e102fe026846d033501b606680a901ba031c42a8865255a56141eb83dd0902289c34480b101ae01b4425802a816351a4068839f005501b606e838d10aa21ac3b6810901ae07940f3806d244e03140d2819a80db022c059847101ba030c20f81090182067c036804d05423fc2054c09101ba11fc0458689021203040af815d02b60344a3480d70056045c30986ff109621a443681df25421edc3808191018a12cc9a78389075e08f406381e50726079c39281f70e55024606e86890f2a219c37f408b81b6039406e86110a061a2437d8865255a022c068809104d603343bf9207018e02cc512802a813f0ac434886b9061611f43c182f881230f541ec80b3240e0332040c61101ba140c34486fb10d24a84040408b8c22037428186890df621a4950946901ae0206ba7802a80e7035c9fd80dc80db081c073825f278d01ae33784c3006e1252034c691081a4a42033d46901a1018e28280e280af4f54a31823880ab4da45b14049835657d407b4025934e492c6118024808b04d406a403b869a003a01cc01f2ff90096601850517d500360088483001a004492586f3008a00ec00f80250092055c91e8039049629fa024c4e709c6040405e806f0a3e05f2012c00d0022492c37980450076007c0b48025068e27544c986630cf21ee443240458f12004201dc00d0022007c329867f24961bcc01d92550d221bfc43292b7008a117411c4045803e50d4af64039a6d205b401c922b14fd00ee33f86ff10ca4adc9b4816d02ae05a491e803924561a4453f4039a78229d2006c011001a2b1401c8691007200440068aa524c62a6456481e30d2e2afa01cc011001a498c54c803915162a9428281ad14ba11641ea801f00762b2491581e310b61f0455f403b954a498c54c866f09864fe40a083710b0211841c1816d0b462afa01cc011001a2a949318a990906007c9e09207288205b40ab866926d2216c42c88130f4a1fd456293a9157e00e401d88392a620aa4227403b958a2b2434290bf2ad60dc425a84928073192433f868f2f2e2b22008c011002500c619e80008023002c0088030806f51a41a3816507d207e40c440118a02007c0088037150e2034001811a806f14043398195153d0046280803702da19e41c285fd002255040db807a806f007c3349369091e214c4fd8a9e80230fcc280800b003e19e41c2924925ee17f49a093b72a82105cb4c96250b020f941f08513295e02fcb2b801103a20a0c451967d10d2219c432886d0faa20043ca92ad256e1edc01b97fd153e2a4c52b868908fe12b4234803b2852114c14786a2806f1b7c53689510c51004e554800314cd002e044800b00b6002403780030089002e01c8009001a007c01b80130542002c00340378012018c2619335022a13d401c8037003e021c53e8067150d00e6004803907be143c048937308e201545c8864906d900e60048037003e012402b8001001200e202bc00f00124cd42618063022a1c442c085750d1a2a4c54f87e915720b7403640498092011601b8a930472199454f8045011229f2024c0090092022c0ea40498bd200dc00f95ed10a6012454680fb011229da024c009006e0174044808b009101562878bc280730224001822a806f0084006cc530d2a042c2868009004e4dcc01b9405278a0e9c0068a4d149e152452a400d801a2a4c55c83f9153d00860048072803f02a400f833b0c96000c554401f803e0cec010803194e6000c56240218112015a00fc0570db60ccc366805502ae007c27e861107b20084bc5886526324ab4371958509b611f4018822d028a19f494989df283500861ec84fd0c7a07d426d401f8072015c00f86890d02008200fc0692cfe00e419d8865256e007c02186650e6a298423893b702da24f4536401f80ae01540ab8165007202a419d82b310ce1fd443488130df20ccca0d80810fce0bfc05885d528621b8c370806b096a1304350801f01462a2405f818280d706f433e849303120dc415a812f0a9501a619d8a6300062a4a02ac057066600e436d904505720cbc19585d10bc200d4035800712a21b6c02a80688073015c0448333277e00e4054833b01e6299c5398a6d0a0247dc9ea8a6310ca027c95b894281e700e4054833b14ce298453983d70a0251642ea86ff0e66081201cc33b01e6052453983f30dc60cec0548a6714da181cb3e886b0eda21a440092a10a0219bc44080570666) (ReplayFast.packedGroup 6 0xb42c082ff048600a401585172e1254d434894eb0efa0472015c013000e1be4015806e8053017c07740258052009401f4029803e004c003866300710096001801b000e004c303806f012a002427a8517120e010a009c0070006021c0908035098619bc009801b005e009400b877b0286003c24740138052596c009402f8242006c01288ab162d009614b860701d2140401240298c0e0a5c2f685b1014a09ec362842f066a08cc3d88831007a596caa7835d06b24aa4086809b0346069403c40078006001a00dc00d0139001e02b80071646006c2f4802900820a4402e815f09d62d0400b93b9005d00a60148789006900be006921916c500a6043800785720224003801f001a000401a82970db6130c0358715021e0a840208029002e1dec02a885b10be20043db835905fe54d42c08bdb00762c12014c5e90d9a13ac0ca86eb19da00a457a4007811202ea000c0070001008627a80090249006e02880030175005e02b80171662000c0054017801600bc00b801b0042005c00f8039891e00ce27a8008805f006c00b801f005e2ee433480e1091d00be00b801f0036140424780218006266200dc02109ea4f5443292b70cf2000c00d84c3002e4f5443292b70036181c530801f039e009602197e91129006e00d80168043000c00b80e127aa21a4432886d10024adc3db801b0986005c00f802108aa14ac0d081cf06b9008630392a90019006e0128038802f002c00180ae8023007c38081068013002c03980110012498c03b802f2ece00cc01a801702d2006c03a9579027e0114003800c802f00fc008c0110e2900260109263009201dc017804b24ce005c16b816900b614b4004834e80b7498c0248077005e012c93380210a42033a025d2630a5e00240248077005e008406f82d70096005a024c04924c601dc01780d901fa0166297852b098600d2024c0590042012202cc021002e1b6433e82610042033c01080772cda024c348803480930b5c0b48048804301dc01981332a4e0234010405780a2002441b800b001208d40064051801201c200bc0170cb10116022813500c5005e00b8e03031e3d52025c169069d012605e812108f1001e0378297046a001c2d6834728d205cc0258829044e5a0c0d580492bae2222025c5ad27ce0bcc13a81aa80874bc4973403f806a021a01dc297003e4da442d8669010a1704ab940298106216a013c3330279009633280428047192c05b4021acce03e200dc169026d004600d8130801f1be4030400b80b2004401080270016008c5d6806714fa06540bf802917364da442d92a1001e0d34121974f00b62e0a011c02300b20cf401f40238016004458e808916e1002e010815f00b2009c012800b007608cca09921905221e9c275885f2bda1b9c11c86370046130cb9d8493176a0e145ee402580b2004401084cd004a269c1648852807f000401bd3bf006900460108501004e00442ea86ff0c7a0142008c0110042009c02c965b02fe00a45cd936910a6488c96d8b8a802300dc43292b7004e008428085d5003e00fc013801f26d2015c032861300421404266801100da012c447813880af009c00f80210a0213344c2834700ae51dc306804b00210196573802915fd015e5e08029183900fe319806c806f0ae40108501004e512c42a967f25b6015c33f866f139a00fc5788bf90d7e00da028c4eb28b21ccc9bd40258042009c9b480650049012e01380a1010100ee0138069288100965e38029184d00860128bef004e007c010885326d230340148bbd245608e42618b530ce220ec2aa84928043488c013802125b6305a012c0270076007c0128027240e05e42fa92632c3658c40398bcf09ea0fbc1f68c03009618441b98238804b009c241815700e6300c012898702d22e2a01dc07300f600ec5d68b71004e007c24186d905621dfc35c9539185e23a411c8139096a2b1403685a50466093442987e305fe497c169862b282606f43228157095e0efcb70839500f900ee013801f0a0e4b6c43292b726d2014401d92070052055c4c38b9a80a3009c00f84830db248ac11c86b900a2046458e403b804e2dec2d2803a80f70ae438a802704720c5c075807b054e00ea040cb2b00522d7203dc2b90e2a00d40b4946903b101ce34a80090a1a2c2a036c0270dce1eb4034c0292869019e60180891715016600f802680770034013402b856219f436c80690cb61a4435c830b288e0d3c359848905f20f440f981f904fe028c02c85ae805300a492492f7044a0e1461f84930986131414a807b06d500a692481d125ee08941c285fd0442124c24383d100524d0420d81030389009e01580cd004e00ec06e8507301a034a015c02709f60372013c0e500da034c013803500e1009e03680d300ce009c039803b0dae1a5433e811f0c3a24fc2f2816f019a03449df883b066606f4164802b0f0a08cc1298289022e0d34142406d80e6033403380d1004e055c06e8a2700d901ce06e807301a61a2403380d1004e055c353802a80e7603401d4067804e019c0b480cc80cf022406980dd0d1213ec15c80270056019c06b813b109600d40ef86910fee0c8c9df80e480cf0d1ca3b80e48077009c0ab80dd01b6019c069850300761934066403b807605a40134067811200ee03380d701a2036c01d80dd004e055c06992af10ca48fc036406781ba))) (q (ReplayFast.packedGroup 4 0x1edc433879525421a642f6800900260ccc0138023208a044405c810700221a2423f82a5000a08bc38180c503ee150410590ff008e0132009c6070df200840218581052e225417f8018801f00340048035002604ea000c009098600d4007800080275fac000400f866600240068035208a04ea000c0310001003600b841f000e0034009801f052e17a4303800324c6003c2478043112a18cc10b8053002a23f447c8b43034606941dd88ab2d25005e00386f9002e144c00682970bd2001c00b800f003e123c319801508aa014c0d08058802f001c0068013001200cc00f860725ce123c4348669100200740648b3327825fb400b4013803e0a5c61b85e90c0e4b6c283868910d2219c2478043112a0054029878b0f2a18dc10b921f07760694203804f0f3d002600386070012004c2d8800c8027002400980070c0e498c09a92e710d2219c3d28795003602ac01483330242009401b813a8053001c009800924c604d400d80ab0c0e4b9c43687b710ca48fc433879510d21e9495096fd015a02d4012c0a70db2009404b921529d6209c29d40258d1226e4bc6839503be027c07a401b8c0e4b9c43687b710ca48fc433879510d220043c5862b00fe191431f804f02090026047802500360a5c00986d9000e181c9318009026a03b407f8043112a) (q (ReplayFast.packedGroup 1 0x400680b48003003400386070df200040078021008616043388113001e001c30386f9001a00840218581000219c414b92e710d2200495483bb10da) (ReplayFast.packedGroup 0 0xb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36301 : (runProg 6 (evenMask 217) (s36301,get4 s36301 0) p36301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h31 h32 h64 h74 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36301 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3743,Z7351,(R u1 Z4 1)⟩,⟨Z966,Z4685,(R Z7842 u64 64),Z966⟩,⟨Z1939,(R (R Z5812 u107 107) u120 120),Z1939,Z1939⟩,⟨(R (R Z2805 u86 86) u120 120),Z6907,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u68 Z166 68),(R (R Z4125 u26 26) u86 86),Z7466,(R u68 Z166 68)⟩,⟨Z1177,(R Z5113 u86 86),Z1177,Z1177⟩,⟨(R u57 Z2100 57),(R Z6142 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3000 57),Z7013,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4281 u26 26),(R Z7634 u31 31),(R u68 Z372 68)⟩,⟨(R u32 Z1412 32),Z5300,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u15 Z2417 15),(R Z6498 u31 31),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7123 u74 74),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4520 u107 107),(R Z7731 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u106 Z1749 106),Z5537,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2666,Z6787,Z2666,Z2666⟩,⟨Z3506,Z7235,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3791,Z7390,(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z4705,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1979,Z5855,Z1979,Z1979⟩,⟨(R u117 Z2848 117),Z6929,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4166 u86 86),(R Z7484 u110 110),(R u65 Z206 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5162 u86 86) u107 107),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2196,Z6246,Z2196,Z2196⟩,⟨(R Z3075 u64 64),(R Z7035 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4306 u26 26),(R Z7655 u31 31),(R Z436 u74 74)⟩,⟨(R Z1473 u31 31),(R Z5338 u26 26),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 Z2497 112),Z6634,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R u112 Z3302 112),(R (R Z7157 u64 64) u74 74),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z758,Z4549,(R Z7762 u64 64),Z758⟩,⟨Z1814,(R Z5577 u120 120),Z1814,Z1814⟩,⟨Z2691,(R Z6825 u110 110),Z2691,Z2691⟩,⟨Z3586,(R Z7259 u31 31),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R Z7422 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z4728,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2018,Z5970,Z2018,Z2018⟩,⟨(R u57 Z2926 57),Z6957,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4190 u26 26),(R Z7530 u64 64),(R Z277 u86 86)⟩,⟨(R u121 Z1280 121),(R (R Z5187 u86 86) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6334 u110 110),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3099,(R (R Z7067 u64 64) u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z560 4),Z4404,(R Z7681 u64 64),(R u4 Z560 4)⟩,⟨(R u78 Z1536 78),(R Z5372 u26 26),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,Z6714,Z2560,Z2560⟩,⟨Z3357,Z7180,Z3357,Z3357⟩⟩,⟨⟨Z877,(R Z4612 u107 107),(R (R Z7795 u31 31) u64 64),Z877⟩,⟨(R u68 Z1851 68),(R Z5698 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z6866,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,(R Z7286 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3880,(R Z7443 u64 64),(R u4 Z146 4)⟩,⟨Z1141,(R (R Z5076 u26 26) u86 86),Z1141,Z1141⟩,⟨Z2042,Z6074,Z2042,Z2042⟩,⟨(R u121 Z2945 121),Z6986,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z334,(R Z4240 u120 120),Z7586,Z334⟩,⟨(R u91 Z1374 91),(R Z5207 u26 26),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2342 u110 110),(R Z6448 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3177,(R Z7095 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u78 Z631 78),Z4489,(R (R Z7701 u31 31) u110 110),(R u78 Z631 78)⟩,⟨Z1659,(R Z5406 u26 26),Z1659,Z1659⟩,⟨Z2611,(R Z6745 u74 74),Z2611,Z2611⟩,⟨Z3420,Z7199,Z3420,Z3420⟩⟩,⟨⟨Z918,Z4638,Z7824,Z918⟩,⟨(R u117 Z1903 117),(R Z5743 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6887 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3696,Z7308,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z7364 u31 31),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4689,(R Z7848 u64 64),(R u4 Z978 4)⟩,⟨Z1954,(R Z5816 u107 107),Z1954,Z1954⟩,⟨(R u53 Z2809 53),Z6911,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4134 u86 86),(R Z7470 u110 110),(R u68 Z170 68)⟩,⟨Z1182,(R Z5135 u86 86),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6162 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),Z7019,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4292 u26 26),(R Z7643 u31 31),(R u68 Z379 68)⟩,⟨(R u91 Z1423 91),Z5304,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u15 Z2421 15),Z6528,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3244,(R Z7131 u74 74),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z709 15),Z4530,(R Z7744 u110 110),(R u15 Z709 15)⟩,⟨Z1765,(R Z5554 u107 107),Z1765,Z1765⟩,⟨Z2671,Z6791,Z2671,Z2671⟩,⟨Z3530,Z7242,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R Z7397 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z4712 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1986,Z5860,Z1986,Z1986⟩,⟨(R Z2881 u64 64),Z6934,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4174 u86 86) u120 120),(R Z7488 u64 64),(R u65 Z213 65)⟩,⟨Z1235,(R (R Z5168 u86 86) u120 120),Z1235,Z1235⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨Z3085,(R Z7041 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z493,(R Z4312 u26 26),(R (R Z7659 u31 31) u64 64),Z493⟩,⟨Z1495,(R Z5357 u26 26),Z1495,Z1495⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6650 u64 64),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3321,(R (R Z7162 u64 64) u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4591 u107 107),(R Z7767 u64 64),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1818,(R Z5581 u120 120),Z1818,Z1818⟩,⟨Z2707,(R Z6830 u31 31),Z2707,Z2707⟩,⟨Z3594,(R Z7271 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3860,Z7428,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R (R Z5057 u26 26) u86 86),Z1087,Z1087⟩,⟨Z2024,(R Z5994 u31 31),Z2024,Z2024⟩,⟨(R u121 Z2930 121),Z6968,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z296 15),Z4209,Z7552,(R u15 Z296 15)⟩,⟨Z1325,(R Z5191 u86 86),Z1325,Z1325⟩,⟨(R u112 Z2285 112),(R Z6346 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,(R (R Z7073 u31 31) u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u4 Z566 4),Z4409,Z7685,(R u4 Z566 4)⟩,⟨(R u91 Z1592 91),(R (R Z5387 u26 26) u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2583,Z6724,Z2583,Z2583⟩,⟨Z3375,Z7186,Z3375,Z3375⟩⟩,⟨⟨(R Z889 u26 26),(R Z4616 u107 107),Z7801,(R Z889 u26 26)⟩,⟨(R u68 Z1859 68),Z5706,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z6871,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3671,Z7290,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,Z7451,(R u4 Z153 4)⟩,⟨(R Z1153 u31 31),(R (R Z5082 u26 26) u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2053,Z6094,Z2053,Z2053⟩,⟨(R u57 Z2951 57),(R Z6992 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4252,(R Z7603 u31 31),(R u4 Z341 4)⟩,⟨(R u91 Z1379 91),Z5263,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2347,Z6466,Z2347,Z2347⟩,⟨(R Z3181 u64 64),(R (R Z7109 u31 31) u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4498 u120 120),Z7706,(R u78 Z635 78)⟩,⟨(R u65 Z1694 65),(R Z5410 u26 26),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6750,Z2635,Z2635⟩,⟨Z3460,Z7213,Z3460,Z3460⟩⟩,⟨⟨(R Z938 u27 27),Z4643,(R (R Z7829 u64 64) u110 110),(R Z938 u27 27)⟩,⟨(R u117 Z1911 117),(R Z5748 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2755 53),(R Z6893 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3722,Z7330,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R (R Z7369 u31 31) u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4694 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1966,(R Z5828 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R Z6916 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4148 u86 86),Z7474,(R u68 Z174 68)⟩,⟨(R u32 Z1190 32),(R Z5143 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6170,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7024,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4298 u26 26) u120 120),Z7647,(R u1 Z392 1)⟩,⟨Z1435,(R Z5328 u26 26),Z1435,Z1435⟩,⟨Z2441,Z6542,Z2441,Z2441⟩,⟨Z3257,(R (R Z7139 u31 31) u74 74),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z716 15),Z4536,Z7752,(R u15 Z716 15)⟩,⟨Z1777,Z5561,Z1777,Z1777⟩,⟨Z2675,Z6803,Z2675,Z2675⟩,⟨Z3536,(R Z7248 u31 31),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,Z7405,(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),(R Z4716 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2001,Z5866,Z2001,Z2001⟩,⟨(R Z2885 u64 64),Z6938,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z225,(R Z4178 u86 86),Z7506,Z225⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5179 u86 86) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2214,Z6298,Z2214,Z2214⟩,⟨Z3091,(R Z7048 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R u91 Z522 91),(R Z4386 u107 107),Z7667,(R u91 Z522 91)⟩,⟨Z1499,(R Z5362 u26 26),Z1499,Z1499⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6666,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3335,(R (R Z7168 u74 74) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),(R Z4599 u107 107),(R Z7782 u31 31),(R u1 Z823 1)⟩,⟨(R u4 Z1828 4),Z5655,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,(R Z6839 u31 31),Z2716,Z2716⟩,⟨Z3614,Z7276,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R Z7433 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,(R Z5065 u86 86),Z1097,Z1097⟩,⟨Z2028,(R Z6030 u74 74),Z2028,Z2028⟩,⟨(R u121 Z2936 121),Z6975,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z311,Z4222,(R (R Z7563 u64 64) u110 110),Z311⟩,⟨(R Z1337 u74 74),(R Z5197 u26 26),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2304,Z6394,Z2304,Z2304⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7078 u74 74) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4414,Z7691,(R u68 Z589 68)⟩,⟨(R u32 Z1617 32),(R Z5392 u26 26),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2600,(R Z6730 u64 64),Z2600,Z2600⟩,⟨Z3382,Z7191,Z3382,Z3382⟩⟩,⟨⟨Z899,Z4625,(R (R Z7814 u64 64) u110 110),Z899⟩,⟨(R u68 Z1864 68),(R Z5722 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6877 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3682,(R Z7298 u31 31),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3930,(R Z7456 u31 31),(R u4 Z157 4)⟩,⟨Z1158,(R (R Z5086 u26 26) u86 86),Z1158,Z1158⟩,⟨(R u112 Z2058 112),(R Z6106 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2976 121),(R Z7002 u31 31),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4267 u26 26),Z7621,(R u4 Z351 4)⟩,⟨(R u91 Z1387 91),(R (R Z5281 u107 107) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6482,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R Z3205 u110 110),(R Z7113 u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z680 78),Z4504,(R Z7719 u110 110),(R u78 Z680 78)⟩,⟨Z1712,(R (R Z5414 u26 26) u120 120),Z1712,Z1712⟩,⟨Z2647,Z6761,Z2647,Z2647⟩,⟨Z3488,Z7225,Z3488,Z3488⟩⟩,⟨⟨(R Z943 u27 27),Z4673,Z7834,(R Z943 u27 27)⟩,⟨Z1919,(R Z5794 u107 107),Z1919,Z1919⟩,⟨(R u53 Z2759 53),(R Z6899 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3729,Z7337,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,Z7383,(R u1 Z16 1)⟩,⟨(R u68 Z999 68),Z4701,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1974 u110 110),Z5836,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2844 117),(R Z6923 u31 31),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4157 u86 86),(R Z7478 u64 64),(R u1 Z181 1)⟩,⟨Z1198,(R Z5147 u86 86),Z1198,Z1198⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6210,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨Z3052,(R Z7030 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z427 65),(R Z4302 u26 26),(R Z7651 u64 64),(R u65 Z427 65)⟩,⟨(R Z1469 u31 31),(R Z5334 u26 26),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 Z2487 112),Z6562,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3261,(R Z7152 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4542,Z7757,(R (R u15 Z728 15) u31 31)⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨Z2681,Z6819,Z2681,Z2681⟩,⟨Z3543,Z7254,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7411,(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),Z4722,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2009,(R Z5871 u120 120),Z2009,Z2009⟩,⟨(R u57 Z2918 57),(R Z6942 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4182 u86 86),(R Z7511 u64 64),(R Z254 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5183 u86 86) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2252,(R Z6314 u31 31),Z2252,Z2252⟩,⟨Z3095,(R Z7053 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z551 4),Z4398,(R Z7674 u110 110),(R u4 Z551 4)⟩,⟨Z1509,(R Z5368 u26 26),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6706 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,(R (R Z7172 u64 64) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4606 u107 107) u120 120),(R Z7789 u31 31),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z5681,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R Z6854 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,Z7280,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,Z7439,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z5070 u86 86),Z1101,Z1101⟩,⟨Z2033,Z6046,Z2033,Z2033⟩,⟨(R u121 Z2941 121),Z6979,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4232,Z7568,(R Z329 u79 79)⟩,⟨(R u91 Z1368 91),(R Z5203 u26 26),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2320,Z6422,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7087 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4470,(R Z7697 u31 31),(R u15 Z611 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5396 u26 26),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2607,(R Z6736 u74 74),Z2607,Z2607⟩,⟨Z3413,Z7195,Z3413,Z3413⟩⟩,⟨⟨Z914,Z4632,(R Z7819 u110 110),Z914⟩,⟨(R u53 Z1885 53),(R Z5728 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R Z6883 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3689,(R Z7303 u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3954,(R (R Z7460 u31 31) u64 64),(R u68 Z162 68)⟩,⟨Z1164,(R Z5109 u86 86),Z1164,Z1164⟩,⟨(R u112 Z2071 112),(R Z6122 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7006 u31 31),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4277 u26 26) u107 107),(R Z7628 u110 110),(R u68 Z365 68)⟩,⟨(R u91 Z1391 91),(R Z5288 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2413,(R Z6490 u64 64),Z2413,Z2413⟩,⟨Z3211,(R (R Z7117 u64 64) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4509,Z7724,(R u78 (R Z699 u74 74) 78)⟩,⟨(R Z1738 u42 42),Z5527,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2661,Z6779,Z2661,Z2661⟩,⟨Z3498,Z7231,Z3498,Z3498⟩⟩,⟨⟨(R u91 Z954 91),(R Z4680 u120 120),(R Z7838 u110 110),(R u91 Z954 91)⟩,⟨Z1933,(R (R Z5807 u107 107) u120 120),Z1933,Z1933⟩,⟨(R u53 Z2763 53),Z6903,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3735,Z7341,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R Z7352 u64 64),(R u1 Z5 1)⟩,⟨Z970,Z4686,(R Z7843 u110 110),Z970⟩,⟨Z1942,(R (R Z5813 u107 107) u120 120),Z1942,Z1942⟩,⟨Z2806,(R Z6908 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z4126 u26 26) u86 86),(R Z7467 u64 64),(R u68 Z167 68)⟩,⟨Z1178,(R Z5114 u86 86),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6146 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3001 57),(R Z7015 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4282 u26 26),Z7640,(R u68 Z373 68)⟩,⟨(R u32 Z1413 32),Z5301,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2418,Z6510,Z2418,Z2418⟩,⟨(R Z3237 u31 31),(R Z7126 u74 74),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4522,(R Z7732 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u106 Z1752 106),(R Z5538 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2667,Z6788,Z2667,Z2667⟩,⟨Z3522,Z7236,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3799,(R Z7391 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),Z4708,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1981,(R Z5857 u120 120),Z1981,Z1981⟩,⟨Z2872,(R Z6931 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z207 65),(R Z4168 u86 86),(R (R Z7485 u64 64) u110 110),(R u65 Z207 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5163 u86 86) u107 107),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,⟨(R Z3077 u64 64),(R Z7036 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4307 u26 26),(R (R Z7656 u31 31) u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨Z1476,(R Z5339 u26 26),Z1476,Z1476⟩,⟨(R u112 Z2498 112),Z6641,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7158 u74 74),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4550,(R Z7763 u110 110),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1815 u107 107),Z5578,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2694,Z6826,Z2694,Z2694⟩,⟨Z3587,(R Z7262 u31 31),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,Z7423,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z4729,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2020,Z5978,Z2020,Z2020⟩,⟨(R u57 Z2927 57),(R Z6958 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z281,(R Z4192 u26 26),(R Z7533 u31 31),Z281⟩,⟨Z1315,(R (R Z5188 u86 86) u120 120),Z1315,Z1315⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6338,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3100,(R Z7068 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z561 4),(R Z4405 u120 120),(R Z7682 u110 110),(R u4 Z561 4)⟩,⟨(R u78 Z1545 78),(R (R Z5382 u26 26) u107 107),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2576,Z6716,Z2576,Z2576⟩,⟨Z3359,Z7181,Z3359,Z3359⟩⟩,⟨⟨(R Z885 u26 26),(R Z4613 u107 107),(R (R Z7796 u31 31) u64 64),(R Z885 u26 26)⟩,⟨(R u68 Z1853 68),(R Z5702 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6867,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3642,(R Z7287 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3881,(R Z7444 u31 31),(R u4 Z150 4)⟩,⟨(R Z1150 u31 31),(R (R Z5077 u26 26) u86 86),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2046,Z6078,Z2046,Z2046⟩,⟨Z2946,Z6989,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z335 4),Z4242,(R Z7587 u64 64),(R u4 Z335 4)⟩,⟨(R u91 Z1375 91),Z5230,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2344 u110 110),Z6450,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3178,(R Z7105 u74 74),Z3178,Z3178⟩⟩,⟨⟨(R u78 Z632 78),Z4490,(R Z7702 u31 31),(R u78 Z632 78)⟩,⟨(R u1 Z1663 1),(R Z5407 u26 26),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6746 u74 74),Z2613,Z2613⟩,⟨Z3422,Z7200,Z3422,Z3422⟩⟩,⟨⟨Z921,Z4640,Z7825,Z921⟩,⟨(R u117 Z1905 117),Z5745,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),(R Z6888 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3718,Z7318,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7365 u31 31),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z4690,(R (R Z7850 u64 64) u110 110),(R u4 Z980 4)⟩,⟨Z1957,Z5823,Z1957,Z1957⟩,⟨(R u53 Z2810 53),(R Z6913 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4136 u86 86),Z7471,(R u68 Z171 68)⟩,⟨(R u32 Z1184 32),(R Z5137 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2128 121),(R Z6164 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7020,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z384,(R Z4293 u26 26),Z7644,Z384⟩,⟨(R u91 Z1424 91),(R Z5307 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2429 112),(R Z6530 u64 64),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3245,(R Z7135 u74 74),Z3245,Z3245⟩⟩,⟨⟨(R u15 Z710 15),Z4532,(R Z7747 u64 64),(R u15 Z710 15)⟩,⟨Z1771,(R (R Z5555 u107 107) u120 120),Z1771,Z1771⟩,⟨Z2672,(R Z6792 u64 64),Z2672,Z2672⟩,⟨Z3531,Z7245,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,Z7398,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z4713 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1992,(R Z5863 u120 120),Z1992,Z1992⟩,⟨Z2882,Z6935,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4175 u86 86) u120 120),Z7501,(R u65 Z214 65)⟩,⟨(R u57 Z1253 57),(R Z5169 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,Z6286,Z2210,Z2210⟩,⟨Z3086,(R Z7042 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z500 15),Z4374,Z7661,(R u15 Z500 15)⟩,⟨Z1496,(R (R Z5359 u26 26) u120 120),Z1496,Z1496⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6654,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3327,(R Z7164 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z811,(R Z4592 u107 107),(R Z7768 u64 64),Z811⟩,⟨(R u4 Z1822 4),(R Z5582 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u120 120),Z6833,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3595,Z7272,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7429,Z88⟩,⟨Z1088,(R Z5061 u86 86),Z1088,Z1088⟩,⟨Z2025,Z6002,Z2025,Z2025⟩,⟨(R u121 Z2932 121),(R Z6970 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4212,Z7554,(R u15 Z301 15)⟩,⟨Z1329,(R Z5192 u86 86),Z1329,Z1329⟩,⟨(R u112 Z2287 112),(R Z6348 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3104,(R Z7075 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u68 Z577 68),Z4410,(R Z7686 u64 64),(R u68 Z577 68)⟩,⟨Z1594,(R (R Z5388 u26 26) u107 107),Z1594,Z1594⟩,⟨Z2585,Z6725,Z2585,Z2585⟩,⟨Z3376,(R Z7187 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z890 u26 26),(R Z4617 u107 107),Z7805,(R Z890 u26 26)⟩,⟨(R u68 Z1860 68),Z5707,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6872,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3675,(R Z7291 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3885,(R Z7452 u64 64),(R u4 Z154 4)⟩,⟨(R Z1154 u31 31),(R (R Z5083 u26 26) u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2054 u48 48),(R Z6098 u64 64),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2973 121),Z6998,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4258 u26 26),(R (R Z7604 u31 31) u64 64),(R u4 Z345 4)⟩,⟨(R u91 Z1384 91),(R Z5264 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,Z6470,Z2356,Z2356⟩,⟨(R Z3182 u64 64),(R Z7110 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z644,(R Z4500 u120 120),Z7710,Z644⟩,⟨(R u65 Z1698 65),(R Z5411 u26 26),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6752,Z2639,Z2639⟩,⟨Z3462,(R Z7214 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z940,Z4644,Z7830,Z940⟩,⟨(R u117 Z1913 117),(R Z5749 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R Z6894 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3725,Z7332,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,Z7377,(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4695 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,(R Z5832 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2821 53),Z6917,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z175,(R (R Z4153 u86 86) u107 107),(R Z7475 u110 110),Z175⟩,⟨(R u32 Z1191 32),(R (R Z5144 u86 86) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z6174,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u121 Z3036 121),Z7025,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4299 u26 26) u120 120),(R Z7648 u110 110),(R u1 Z398 1)⟩,⟨Z1436,(R Z5329 u26 26),Z1436,Z1436⟩,⟨(R (R Z2453 u79 79) u107 107),Z6546,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3258,(R (R Z7140 u31 31) u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u15 Z718 15),(R Z4538 u120 120),(R Z7753 u64 64),(R u15 Z718 15)⟩,⟨Z1779,(R Z5562 u120 120),Z1779,Z1779⟩,⟨Z2677,Z6804,Z2677,Z2677⟩,⟨Z3538,Z7250,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7406,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z4718 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2002,Z5867,Z2002,Z2002⟩,⟨(R u57 Z2914 57),Z6939,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,(R Z4179 u86 86),(R Z7508 u110 110),Z228⟩,⟨(R u121 Z1268 121),(R Z5180 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z6302,Z2215,Z2215⟩,⟨Z3092,(R Z7050 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4388 u107 107),Z7670,(R (R Z541 u79 79) u107 107)⟩,⟨Z1500,(R (R Z5364 u26 26) u107 107),Z1500,Z1500⟩,⟨Z2507,(R Z6670 u64 64),Z2507,Z2507⟩,⟨Z3337,(R (R (R Z7169 u64 64) u74 74) u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z825 1),(R Z4600 u107 107),(R Z7784 u31 31),(R u1 Z825 1)⟩,⟨(R u4 Z1831 4),Z5658,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u120 120),Z6845,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3615,(R Z7277 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R Z7435 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R Z5067 u86 86),Z1098,Z1098⟩,⟨Z2029,Z6034,Z2029,Z2029⟩,⟨(R u121 Z2937 121),Z6976,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z317,Z4224,(R Z7565 u64 64),Z317⟩,⟨(R Z1338 u74 74),(R (R Z5199 u26 26) u107 107),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2316,(R Z6400 u64 64),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7079 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4416,Z7694,(R u68 Z590 68)⟩,⟨(R u32 Z1618 32),(R (R Z5393 u26 26) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2601,(R Z6731 u74 74),Z2601,Z2601⟩,⟨Z3384,Z7192,Z3384,Z3384⟩⟩,⟨⟨Z905,Z4626,(R Z7816 u64 64),Z905⟩,⟨Z1871,(R Z5723 u107 107),Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3683,Z7299,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3938 u107 107),(R (R Z7457 u31 31) u110 110),(R u4 Z158 4)⟩,⟨Z1160,(R (R Z5087 u26 26) u86 86),Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R Z6110 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2977 121),(R Z7003 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4268 u26 26),(R Z7622 u64 64),(R u4 Z352 4)⟩,⟨(R u91 Z1388 91),(R Z5282 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6486,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3207 u110 110),(R (R Z7114 u74 74) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z681 78),Z4505,Z7720,(R u78 Z681 78)⟩,⟨Z1724,(R Z5415 u26 26),Z1724,Z1724⟩,⟨Z2649,Z6762,Z2649,Z2649⟩,⟨Z3489,(R Z7226 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z948 91),(R Z4677 u120 120),Z7835,(R u91 Z948 91)⟩,⟨Z1924,(R Z5795 u107 107),Z1924,Z1924⟩,⟨(R u53 Z2760 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3730,Z7338,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,Z7385,(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),Z4702,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1975 u110 110),Z5837,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2845 117),Z6924,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4158 u86 86),Z7481,(R u1 Z182 1)⟩,⟨(R u32 Z1200 32),(R (R Z5157 u86 86) u107 107),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z6226,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨Z3072,(R Z7031 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z428 65),(R Z4303 u26 26),(R Z7652 u31 31),(R u65 Z428 65)⟩,⟨(R Z1470 u31 31),(R Z5335 u26 26),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 Z2488 112),(R Z6568 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3263,(R Z7153 u74 74),Z3263,Z3263⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4544,(R Z7758 u64 64),(R (R u15 Z729 15) u31 31)⟩,⟨Z1790,(R Z5573 u120 120),Z1790,Z1790⟩,⟨Z2683,Z6821,Z2683,Z2683⟩,⟨Z3559,Z7255,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3831,Z7416,Z35⟩,⟨(R u53 Z1041 53),Z4724,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2010,Z5954,Z2010,Z2010⟩,⟨(R u57 Z2920 57),Z6943,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4184 u86 86),Z7516,(R u78 Z256 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5184 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6322,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3096,(R Z7056 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z554 4),Z4400,Z7675,(R u4 Z554 4)⟩,⟨(R u32 Z1515 32),(R (R Z5369 u26 26) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,Z7173,Z3352,Z3352⟩⟩,⟨⟨Z859,(R (R Z4608 u107 107) u120 120),(R (R Z7792 u31 31) u110 110),Z859⟩,⟨(R u4 Z1837 4),Z5682,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),(R Z6862 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3633,Z7281,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R Z7440 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R Z5071 u86 86),Z1102,Z1102⟩,⟨Z2034,Z6050,Z2034,Z2034⟩,⟨(R u121 Z2942 121),Z6980,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z330,Z4233,Z7576,Z330⟩,⟨(R u91 Z1370 91),(R (R Z5204 u26 26) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2321,Z6426,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7089 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4477 u107 107),(R Z7698 u31 31),(R u15 Z612 15)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5403 u26 26),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2608,(R Z6741 u74 74),Z2608,Z2608⟩,⟨Z3415,Z7196,Z3415,Z3415⟩⟩,⟨⟨(R Z915 u86 86),(R Z4634 u120 120),Z7820,(R Z915 u86 86)⟩,⟨(R u53 Z1888 53),Z5731,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),(R Z6884 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3690,Z7304,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3958 u120 120),Z7461,(R u68 Z163 68)⟩,⟨Z1165,(R Z5110 u86 86),Z1165,Z1165⟩,⟨(R Z2079 u120 120),(R Z6126 u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2981 121),(R (R Z7008 u31 31) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4278 u26 26) u107 107),(R Z7631 u64 64),(R u68 Z366 68)⟩,⟨(R u91 Z1392 91),Z5289,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u15 Z2414 15),(R Z6491 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3232 u64 64),(R (R Z7119 u31 31) u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4510,(R Z7726 u64 64),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u106 Z1740 106),(R Z5528 u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2662,Z6781,Z2662,Z2662⟩,⟨Z3500,Z7232,Z3500,Z3500⟩⟩,⟨⟨Z956,Z4681,(R (R Z7839 u64 64) u110 110),Z956⟩,⟨Z1935,(R Z5808 u107 107),Z1935,Z1935⟩,⟨(R u117 Z2784 117),Z6904,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3738,(R Z7342 u64 64),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R Z7353 u31 31),(R u1 Z6 1)⟩,⟨(R u4 Z973 4),Z4687,(R (R Z7845 u64 64) u110 110),(R u4 Z973 4)⟩,⟨Z1947,(R Z5814 u107 107),Z1947,Z1947⟩,⟨(R u53 Z2807 53),Z6909,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4127 u26 26) u86 86),Z7468,(R u68 Z168 68)⟩,⟨Z1179,(R Z5132 u86 86),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6154 u74 74) u110 110),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3002 57),Z7016,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4284 u26 26),Z7641,(R u68 Z377 68)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5302,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u15 Z2419 15),Z6512,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3242,(R (R Z7127 u64 64) u74 74),Z3242,Z3242⟩⟩,⟨⟨(R u15 Z706 15),Z4524,(R Z7735 u31 31),(R u15 Z706 15)⟩,⟨(R u106 Z1755 106),Z5539,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,(R Z6789 u110 110),Z2668,Z2668⟩,⟨Z3527,(R Z7237 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3800,Z7395,(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z4709 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,(R Z5858 u120 120),Z1982,Z1982⟩,⟨Z2878,Z6932,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z208 65),(R Z4169 u86 86),Z7486,(R u65 Z208 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5164 u86 86) u107 107),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2204,Z6254,Z2204,Z2204⟩,⟨(R Z3078 u64 64),(R Z7037 u74 74),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4308 u26 26),(R Z7657 u31 31),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1479,(R Z5352 u26 26),Z1479,Z1479⟩,⟨(R u112 Z2499 112),Z6642,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3317,(R Z7160 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4552,(R (R Z7765 u64 64) u110 110),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1816 u107 107),Z5579,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2696,Z6827,Z2696,Z2696⟩,⟨Z3589,(R Z7263 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,Z7424,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z4730,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,Z5982,Z2021,Z2021⟩,⟨(R u57 Z2928 57),Z6964,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4198,(R Z7537 u31 31),(R u15 Z289 15)⟩,⟨Z1316,(R (R Z5189 u86 86) u120 120),Z1316,Z1316⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6342,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3101,(R Z7070 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u4 Z563 4),(R Z4406 u120 120),(R Z7683 u110 110),(R u4 Z563 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5384 u26 26) u107 107),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2581,Z6717,Z2581,Z2581⟩,⟨Z3372,Z7182,Z3372,Z3372⟩⟩,⟨⟨Z887,(R Z4614 u107 107),Z7797,Z887⟩,⟨(R u68 Z1854 68),(R Z5703 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z6868 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3647,(R Z7288 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3882,Z7447,(R u4 Z151 4)⟩,⟨(R Z1151 u31 31),(R (R (R Z5079 u26 26) u86 86) u107 107),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2051 u48 48),(R Z6086 u110 110),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4246,Z7595,(R u4 Z339 4)⟩,⟨(R u91 Z1376 91),(R Z5231 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2345 u110 110),Z6454,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3179 u64 64),(R (R Z7106 u64 64) u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4493,(R Z7703 u31 31),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),(R (R Z5408 u26 26) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R Z6747 u64 64) u74 74),Z2623,Z2623⟩,⟨Z3424,(R Z7201 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z924,Z4641,(R Z7826 u64 64),Z924⟩,⟨(R u117 Z1907 117),Z5746,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z6889 u74 74),Z2753,Z2753⟩,⟨Z3719,(R Z7319 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R (R Z7366 u31 31) u110 110),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z4692,(R (R Z7851 u64 64) u110 110),(R u4 Z982 4)⟩,⟨Z1962,(R Z5824 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2817 53),Z6914,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4141 u86 86),Z7472,(R u68 Z172 68)⟩,⟨Z1186,(R (R Z5139 u86 86) u107 107),Z1186,Z1186⟩,⟨(R u106 Z2164 106),(R (R Z6166 u64 64) u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3026 121),(R Z7021 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z387,(R Z4296 u26 26),Z7645,Z387⟩,⟨(R u91 Z1429 91),(R Z5308 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2430 112),(R Z6532 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3246,(R (R Z7136 u64 64) u74 74),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z712 15),Z4533,Z7749,(R u15 Z712 15)⟩,⟨Z1773,(R Z5556 u107 107),Z1773,Z1773⟩,⟨Z2673,(R Z6797 u31 31),Z2673,Z2673⟩,⟨Z3533,Z7246,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,Z7400,(R u65 Z28 65)⟩,⟨Z1023,(R Z4714 u120 120),Z1023,Z1023⟩,⟨Z1995,(R Z5864 u120 120),Z1995,Z1995⟩,⟨(R Z2883 u64 64),Z6936,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4176 u86 86) u120 120),Z7502,(R u65 Z218 65)⟩,⟨(R u57 Z1254 57),(R Z5171 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,Z6288,Z2212,Z2212⟩,⟨Z3087,(R (R Z7044 u31 31) u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z506 15),Z4376,(R Z7663 u110 110),(R u15 Z506 15)⟩,⟨Z1497,(R Z5360 u26 26),Z1497,Z1497⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6661,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3331,(R Z7165 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),(R Z4597 u107 107),(R Z7779 u31 31),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R Z5583 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u120 120),Z6837,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3596,(R Z7274 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3862,Z7431,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R Z5062 u86 86),Z1090,Z1090⟩,⟨Z2026,Z6006,Z2026,Z2026⟩,⟨(R u121 Z2933 121),Z6972,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z304,(R Z4218 u107 107),Z7555,Z304⟩,⟨(R Z1335 u74 74),(R Z5194 u26 26),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7076 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4412,(R Z7687 u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1597 91),(R (R Z5389 u26 26) u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2598,Z6728,Z2598,Z2598⟩,⟨Z3378,Z7188,Z3378,Z3378⟩⟩,⟨⟨Z892,(R Z4618 u107 107),Z7806,Z892⟩,⟨(R u68 Z1862 68),(R Z5717 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R Z6873 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3677,(R Z7292 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3886,(R Z7454 u31 31),(R u4 Z155 4)⟩,⟨(R Z1155 u31 31),(R (R (R Z5084 u26 26) u86 86) u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2055 u48 48),(R Z6100 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2974 121),(R Z7000 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4260 u26 26),Z7615,(R u4 Z346 4)⟩,⟨(R u91 Z1385 91),Z5265,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6477 u110 110),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3183,(R Z7111 u74 74),Z3183,Z3183⟩⟩,⟨⟨Z645,Z4501,Z7712,Z645⟩,⟨(R u65 Z1700 65),(R (R Z5412 u26 26) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6757,Z2645,Z2645⟩,⟨Z3465,Z7221,Z3465,Z3465⟩⟩,⟨⟨(R Z941 u27 27),Z4646,(R Z7831 u64 64),(R Z941 u27 27)⟩,⟨(R u117 Z1914 117),Z5752,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),(R Z6896 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3726,Z7333,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,Z7380,(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z4696 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1971 u110 110),(R Z5833 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2822 53),Z6918,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4154 u86 86) u107 107),Z7476,(R u1 Z176 1)⟩,⟨Z1195,(R Z5145 u86 86),Z1195,Z1195⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6186,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7026 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z410,(R (R Z4300 u26 26) u120 120),Z7649,Z410⟩,⟨(R Z1446 u96 96),(R (R Z5331 u26 26) u107 107),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2485 112),(R Z6554 u110 110),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3259,(R (R (R Z7144 u31 31) u64 64) u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u15 Z720 15),(R Z4540 u120 120),Z7754,(R u15 Z720 15)⟩,⟨Z1782,Z5563,Z1782,Z1782⟩,⟨Z2678,(R Z6805 u64 64),Z2678,Z2678⟩,⟨Z3539,Z7251,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,Z7409,(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),(R Z4720 u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2003,(R Z5869 u120 120),Z2003,Z2003⟩,⟨(R u57 Z2916 57),Z6940,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4180 u86 86),Z7509,(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5181 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6306,Z2242,Z2242⟩,⟨Z3093,(R Z7051 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z546,Z4392,(R Z7672 u64 64),Z546⟩,⟨(R u32 Z1502 32),(R Z5365 u26 26),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6702,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3339,(R Z7170 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),(R Z4602 u107 107),(R (R Z7786 u31 31) u64 64),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z5659 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u120 120),(R Z6847 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3617,Z7278,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,Z7436,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,(R Z5068 u86 86),Z1099,Z1099⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨(R u121 Z2938 121),Z6977,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z323,Z4229,(R Z7566 u64 64),Z323⟩,⟨(R Z1339 u74 74),(R Z5200 u26 26),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2318,Z6402,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7080 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4420,Z7695,(R u68 Z592 68)⟩,⟨(R u32 Z1620 32),(R Z5394 u26 26),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2602,(R Z6733 u74 74),Z2602,Z2602⟩,⟨Z3408,(R Z7193 u31 31),Z3408,Z3408⟩⟩,⟨⟨(R Z911 u86 86),Z4629,(R Z7817 u64 64),(R Z911 u86 86)⟩,⟨(R u53 Z1874 53),(R Z5724 u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z6881,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3684,Z7300,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3942,(R Z7458 u31 31),(R u68 Z160 68)⟩,⟨Z1161,(R Z5103 u86 86),Z1161,Z1161⟩,⟨(R u112 Z2065 112),(R Z6114 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7004 u31 31),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4270 u26 26),Z7625,(R u4 Z353 4)⟩,⟨(R u91 Z1389 91),(R Z5284 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z6487,Z2401,Z2401⟩,⟨(R Z3208 u110 110),(R Z7115 u74 74),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u78 Z686 78),Z4506,Z7721,(R u78 Z686 78)⟩,⟨(R Z1734 u42 42),(R Z5416 u26 26),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,(R Z6763 u64 64),Z2659,Z2659⟩,⟨Z3493,Z7228,Z3493,Z3493⟩⟩,⟨⟨Z950,(R Z4678 u120 120),(R Z7836 u64 64),Z950⟩,⟨Z1928,(R (R Z5803 u107 107) u120 120),Z1928,Z1928⟩,⟨(R u53 Z2761 53),Z6901,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3732,(R Z7339 u110 110),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z7386,(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z4703,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1976 u110 110),(R Z5853 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2846 117),Z6925,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4160 u86 86),(R Z7482 u64 64),(R u1 Z186 1)⟩,⟨(R u32 Z1202 32),(R (R Z5159 u86 86) u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2193,Z6234,Z2193,Z2193⟩,⟨(R Z3073 u64 64),(R (R Z7033 u64 64) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4304 u26 26),(R Z7653 u31 31),(R u65 Z430 65)⟩,⟨(R Z1471 u31 31),(R (R Z5336 u26 26) u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 Z2489 112),(R Z6578 u31 31),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u112 Z3293 112),(R Z7155 u74 74),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4545,Z7760,(R (R u15 Z730 15) u31 31)⟩,⟨Z1803,Z5574,Z1803,Z1803⟩,⟨Z2684,Z6823,Z2684,Z2684⟩,⟨Z3582,(R Z7256 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3832,Z7418,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,Z4725,Z1044,Z1044⟩,⟨Z2012,(R Z5958 u74 74),Z2012,Z2012⟩,⟨(R u57 Z2921 57),Z6944,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4185 u86 86),Z7520,(R u78 Z263 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5185 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2266 u42 42),Z6326,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3097,(R Z7062 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z555 4),Z4401,Z7676,(R u4 Z555 4)⟩,⟨(R u78 Z1532 78),(R Z5370 u26 26),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6712 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,Z7176,Z3353,Z3353⟩⟩,⟨⟨Z864,(R Z4609 u107 107),(R (R (R Z7793 u31 31) u64 64) u110 110),Z864⟩,⟨(R u4 Z1838 4),(R Z5683 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z6863,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3635,(R Z7282 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3878,Z7441,(R u4 Z144 4)⟩,⟨Z1129,(R Z5072 u86 86),Z1129,Z1129⟩,⟨Z2036,Z6058,Z2036,Z2036⟩,⟨(R u121 Z2943 121),(R Z6981 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4236,(R Z7577 u64 64),(R Z332 u79 79)⟩,⟨(R u91 Z1372 91),(R Z5205 u26 26),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2334,Z6430,Z2334,Z2334⟩,⟨Z3158,(R Z7093 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z614 15),(R Z4478 u107 107),(R Z7699 u31 31),(R u15 Z614 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z5404 u26 26) u120 120),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2609,(R Z6742 u74 74),Z2609,Z2609⟩,⟨Z3417,Z7197,Z3417,Z3417⟩⟩,⟨⟨(R Z916 u86 86),(R Z4636 u120 120),Z7821,(R Z916 u86 86)⟩,⟨(R u53 Z1891 53),(R Z5739 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),(R Z6885 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3691,Z7305,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4122 u86 86),Z7462,(R u68 Z164 68)⟩,⟨Z1169,(R (R Z5111 u86 86) u120 120),Z1169,Z1169⟩,⟨Z2083,(R Z6130 u74 74),Z2083,Z2083⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7009,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4279 u26 26) u107 107),(R Z7632 u64 64),(R u68 Z367 68)⟩,⟨(R u91 Z1393 91),Z5298,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,(R Z6492 u64 64),Z2415,Z2415⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7120 u74 74),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4512,(R Z7728 u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u106 Z1743 106),Z5534,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2663,Z6782,Z2663,Z2663⟩,⟨Z3501,Z7233,Z3501,Z3501⟩⟩,⟨⟨(R u91 Z958 91),Z4682,Z7840,(R u91 Z958 91)⟩,⟨Z1937,(R Z5809 u107 107),Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z6905,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3739,(R Z7344 u31 31),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3749,(R Z7361 u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z4688,(R Z7847 u64 64),(R u4 Z976 4)⟩,⟨Z1949,(R Z5815 u107 107),Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z6910,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4128 u26 26) u86 86),Z7469,(R u68 Z169 68)⟩,⟨Z1181,(R (R Z5134 u86 86) u120 120),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6158 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3010 57),(R Z7018 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4290 u26 26),(R Z7642 u64 64),(R u68 Z378 68)⟩,⟨(R u91 Z1422 91),(R Z5303 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u15 Z2420 15),Z6526,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3243,(R Z7129 u74 74),Z3243,Z3243⟩⟩,⟨⟨(R u15 Z707 15),Z4529,(R (R Z7740 u31 31) u64 64),(R u15 Z707 15)⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨Z2670,Z6790,Z2670,Z2670⟩,⟨Z3528,(R Z7239 u31 31),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R Z7396 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z4710 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R Z5859 u120 120),Z1984,Z1984⟩,⟨(R Z2880 u64 64),Z6933,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4173 u86 86) u120 120),(R Z7487 u64 64),(R u65 Z212 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5166 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2207,Z6266,Z2207,Z2207⟩,⟨Z3083,(R Z7038 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4310 u26 26),(R Z7658 u31 31),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1481,(R (R Z5354 u26 26) u107 107),Z1481,Z1481⟩,⟨(R u112 Z2500 112),Z6646,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3320,(R Z7161 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4590 u107 107),Z7766,(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1817 u107 107),Z5580,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2706,(R Z6828 u64 64),Z2706,Z2706⟩,⟨Z3591,(R (R Z7264 u31 31) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3859,(R Z7425 u31 31),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z4732,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2023,Z5986,Z2023,Z2023⟩,⟨(R u57 Z2929 57),Z6965,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z290 15),Z4200,(R Z7542 u110 110),(R u15 Z290 15)⟩,⟨Z1319,(R Z5190 u86 86),Z1319,Z1319⟩,⟨(R u106 Z2284 106),Z6344,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3102,(R Z7071 u74 74),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z564 4),(R Z4408 u120 120),(R (R Z7684 u64 64) u110 110),(R u4 Z564 4)⟩,⟨(R u91 Z1590 91),(R (R (R Z5386 u26 26) u107 107) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,Z6719,Z2582,Z2582⟩,⟨Z3373,Z7185,Z3373,Z3373⟩⟩,⟨⟨(R Z888 u26 26),(R Z4615 u107 107),Z7800,(R Z888 u26 26)⟩,⟨(R u68 Z1857 68),(R Z5704 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z6869,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3651,(R (R Z7289 u64 64) u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3883,Z7450,(R u4 Z152 4)⟩,⟨Z1152,(R (R Z5080 u26 26) u86 86),Z1152,Z1152⟩,⟨(R Z2052 u48 48),Z6089,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2948 57),(R Z6991 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4250,(R Z7596 u64 64),(R u4 Z340 4)⟩,⟨(R u91 Z1377 91),(R Z5254 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2346 u110 110),Z6456,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3180 u64 64),(R Z7108 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4497 u120 120),(R (R Z7704 u31 31) u64 64),(R u78 Z634 78)⟩,⟨(R u65 Z1692 65),(R Z5409 u26 26),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6749,Z2634,Z2634⟩,⟨Z3427,Z7209,Z3427,Z3427⟩⟩,⟨⟨Z930,Z4642,(R Z7827 u110 110),Z930⟩,⟨(R u117 Z1909 117),(R Z5747 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R (R Z6892 u31 31) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3721,Z7320,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R Z7368 u31 31),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z4693 u120 120),(R Z7852 u64 64),(R u4 Z984 4)⟩,⟨Z1963,Z5826,Z1963,Z1963⟩,⟨(R u53 Z2818 53),Z6915,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4145 u86 86),(R Z7473 u64 64),(R u68 Z173 68)⟩,⟨(R u32 Z1187 32),(R Z5142 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2176 106),(R (R Z6168 u64 64) u74 74),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3027 121),(R Z7023 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4297 u26 26) u120 120),Z7646,(R u1 Z389 1)⟩,⟨(R u91 Z1430 91),(R Z5309 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2435 112),(R Z6534 u31 31),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3247,(R (R Z7138 u31 31) u74 74),Z3247,Z3247⟩⟩,⟨⟨(R u15 Z714 15),Z4534,Z7751,(R u15 Z714 15)⟩,⟨Z1776,(R Z5557 u107 107),Z1776,Z1776⟩,⟨Z2674,Z6798,Z2674,Z2674⟩,⟨Z3534,(R Z7247 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7404,(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z4715 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1998,(R Z5865 u120 120),Z1998,Z1998⟩,⟨(R Z2884 u64 64),(R Z6937 u31 31),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4177 u86 86),(R Z7503 u31 31),(R u65 Z219 65)⟩,⟨(R (R Z1256 u26 26) u27 27),(R Z5178 u86 86),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨Z2213,Z6294,Z2213,Z2213⟩,⟨Z3089,(R Z7047 u74 74),Z3089,Z3089⟩⟩,⟨⟨(R Z517 u27 27),Z4380,(R Z7666 u64 64),(R Z517 u27 27)⟩,⟨Z1498,(R Z5361 u26 26),Z1498,Z1498⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6662,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3333,(R (R Z7166 u64 64) u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z819 1),(R Z4598 u107 107),(R (R Z7781 u31 31) u64 64),(R u1 Z819 1)⟩,⟨(R u4 Z1827 4),Z5584,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2715 u120 120),(R Z6838 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3613,Z7275,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,Z7432,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R Z5064 u86 86) u107 107),Z1093,Z1093⟩,⟨Z2027,Z6022,Z2027,Z2027⟩,⟨(R u121 Z2934 121),(R Z6973 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z310,(R Z4220 u107 107),(R Z7556 u64 64),Z310⟩,⟨Z1336,(R Z5196 u26 26),Z1336,Z1336⟩,⟨Z2299,Z6378,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7077 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4413,(R Z7688 u31 31),(R u68 Z581 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5391 u26 26),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2599,Z6729,Z2599,Z2599⟩,⟨Z3380,Z7190,Z3380,Z3380⟩⟩,⟨⟨Z894,(R Z4620 u107 107),(R Z7807 u64 64),Z894⟩,⟨(R u68 Z1863 68),(R (R Z5721 u107 107) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z6876,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3679,Z7295,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3903 u86 86),(R Z7455 u31 31),(R u4 Z156 4)⟩,⟨Z1157,(R (R Z5085 u26 26) u86 86),Z1157,Z1157⟩,⟨(R Z2056 u48 48),(R Z6102 u74 74),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7001 u31 31),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4266 u26 26),Z7620,(R u4 Z347 4)⟩,⟨(R u91 Z1386 91),Z5267,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6481,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3199,(R Z7112 u74 74),Z3199,Z3199⟩⟩,⟨⟨(R Z651 u79 79),Z4502,Z7718,(R Z651 u79 79)⟩,⟨Z1706,(R (R Z5413 u26 26) u120 120),Z1706,Z1706⟩,⟨Z2646,Z6758,Z2646,Z2646⟩,⟨Z3467,Z7224,Z3467,Z3467⟩⟩,⟨⟨(R Z942 u27 27),Z4648,(R Z7832 u64 64),(R Z942 u27 27)⟩,⟨(R u117 Z1917 117),(R (R Z5792 u107 107) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),(R Z6898 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3727,(R Z7334 u31 31),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z7382 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z4697,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1972 u110 110),(R Z5834 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2843 117),Z6920,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4156 u86 86) u107 107),Z7477,(R u1 Z180 1)⟩,⟨(R u32 Z1197 32),(R Z5146 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6206,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7028,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4301 u26 26),Z7650,(R u65 Z424 65)⟩,⟨Z1447,(R Z5332 u26 26),Z1447,Z1447⟩,⟨(R u112 Z2486 112),Z6558,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3260,(R (R Z7151 u64 64) u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u15 Z723 15),Z4541,Z7756,(R u15 Z723 15)⟩,⟨Z1787,Z5564,Z1787,Z1787⟩,⟨Z2679,Z6816,Z2679,Z2679⟩,⟨Z3540,Z7252,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R Z7410 u64 64),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z4721,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2008,(R Z5870 u120 120),Z2008,Z2008⟩,⟨(R u57 Z2917 57),Z6941,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4181 u86 86),Z7510,(R Z250 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5182 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,Z6310,Z2250,Z2250⟩,⟨Z3094,(R (R Z7052 u64 64) u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z548 4),Z4397,Z7673,(R u4 Z548 4)⟩,⟨(R u32 Z1504 32),(R Z5367 u26 26),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6705 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3341,(R (R Z7171 u64 64) u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R Z4604 u107 107),(R Z7788 u31 31),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R (R Z5676 u107 107) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z6848 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3619,(R Z7279 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,Z7438,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R Z5069 u86 86) u120 120),Z1100,Z1100⟩,⟨Z2031,Z6042,Z2031,Z2031⟩,⟨(R u121 Z2940 121),(R Z6978 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4230,Z7567,(R Z328 u79 79)⟩,⟨(R Z1340 u74 74),(R Z5202 u26 26),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2319,Z6406,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7081 u64 64) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,Z4469,(R Z7696 u64 64),Z599⟩,⟨(R u32 Z1623 32),(R Z5395 u26 26),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2605,(R Z6734 u74 74),Z2605,Z2605⟩,⟨Z3412,Z7194,Z3412,Z3412⟩⟩,⟨⟨(R Z913 u86 86),Z4630,Z7818,(R Z913 u86 86)⟩,⟨(R u53 Z1879 53),Z5727,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R Z6882 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3686,Z7301,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3951,(R Z7459 u31 31),(R u68 Z161 68)⟩,⟨Z1163,(R Z5104 u86 86),Z1163,Z1163⟩,⟨(R u112 Z2067 112),(R Z6118 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2979 121),(R (R Z7005 u31 31) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4272 u26 26),(R Z7626 u64 64),(R u68 Z361 68)⟩,⟨(R u91 Z1390 91),Z5286,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,(R Z6489 u64 64),Z2412,Z2412⟩,⟨(R Z3209 u110 110),(R Z7116 u74 74),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z692 78),Z4508,(R Z7722 u64 64),(R u78 Z692 78)⟩,⟨(R Z1736 u42 42),(R Z5417 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2660,Z6767,Z2660,Z2660⟩,⟨Z3495,(R Z7229 u31 31),Z3495,Z3495⟩⟩,⟨⟨(R u91 Z952 91),(R Z4679 u120 120),(R Z7837 u110 110),(R u91 Z952 91)⟩,⟨Z1931,(R Z5805 u107 107),Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z6902,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3733,Z7340,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R Z7387 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z4704,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨(R u117 Z2847 117),Z6926,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4165 u86 86),(R Z7483 u110 110),(R u65 Z202 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R (R Z5161 u86 86) u107 107) u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2194,Z6242,Z2194,Z2194⟩,⟨(R Z3074 u64 64),Z7034,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4305 u26 26),(R Z7654 u31 31),(R u65 Z431 65)⟩,⟨Z1472,(R Z5337 u26 26),Z1472,Z1472⟩,⟨(R u112 Z2490 112),Z6630,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u112 Z3296 112),(R Z7156 u74 74),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4548,Z7761,(R (R u15 Z731 15) u31 31)⟩,⟨(R Z1813 u107 107),Z5575,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2690,Z6824,Z2690,Z2690⟩,⟨Z3585,(R Z7258 u31 31),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,Z7421,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),Z4726,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2014,Z5962,Z2014,Z2014⟩,⟨(R u57 Z2922 57),(R Z6945 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4188 u86 86),Z7528,(R u78 Z269 78)⟩,⟨(R u121 Z1279 121),(R Z5186 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6330,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3098,(R Z7066 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z557 4),Z4402,(R Z7677 u64 64),(R u4 Z557 4)⟩,⟨Z1533,(R Z5371 u26 26),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6713 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,(R Z7179 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z871,(R Z4610 u107 107),(R Z7794 u31 31),Z871⟩,⟨(R u68 Z1848 68),(R Z5694 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z6864,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3637,Z7285,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3879,Z7442,(R u4 Z145 4)⟩,⟨Z1135,(R (R Z5074 u26 26) u86 86),Z1135,Z1135⟩,⟨Z2040,Z6062,Z2040,Z2040⟩,⟨(R u121 Z2944 121),(R Z6983 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4238 u120 120),Z7582,(R Z333 u79 79)⟩,⟨(R u91 Z1373 91),(R Z5206 u26 26),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2336,Z6442,Z2336,Z2336⟩,⟨Z3175,(R (R Z7094 u64 64) u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z615 15),Z4482,(R Z7700 u31 31),(R u15 Z615 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5405 u26 26),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2610,(R Z6743 u74 74),Z2610,Z2610⟩,⟨Z3418,(R Z7198 u110 110),Z3418,Z3418⟩⟩,⟨⟨Z917,Z4637,(R Z7822 u64 64),Z917⟩,⟨(R u117 Z1900 117),Z5741,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R Z6886 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3692,(R Z7306 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4124 u86 86),(R Z7464 u110 110),(R u68 Z165 68)⟩,⟨Z1172,(R Z5112 u86 86),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R (R Z6134 u31 31) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,Z7010,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4280 u26 26) u107 107),Z7633,(R u68 Z371 68)⟩,⟨Z1394,(R Z5299 u120 120),Z1394,Z1394⟩,⟨(R u15 Z2416 15),Z6494,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7122 u74 74),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4518 u107 107),Z7730,(R (R u78 Z702 78) u110 110)⟩,⟨(R u106 Z1746 106),Z5536,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,Z6785,Z2665,Z2665⟩,⟨Z3505,(R Z7234 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u91 Z961 91),Z4684,(R Z7841 u64 64),(R u91 Z961 91)⟩,⟨Z1938,(R (R Z5811 u107 107) u120 120),Z1938,Z1938⟩,⟨(R u117 Z2787 117),Z6906,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3741,Z7347,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36301 ok36301)
