import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s37905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 999907978994302998) (lf 90117)) (node (lf 127005338427555) (lf 1144039658604183652) (lf 127005338427555) (lf 127005338427555)) (node (lf 118210990497987) (lf 1117012562409160794) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056431) (lf 140754334482524) (lf 2056431) (lf 2056431))) (node (node (lf 1187973) (lf 3391859) (lf 1153025968949411872) (lf 1187973)) (node (lf 61027123601455) (lf 1116987273641721900) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698569875) (lf 1130524462145044492) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 1153049057351761932) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 95666572099630) (lf 1153040263003439142) (lf 10134659219)) (node (lf 29140480991253) (lf 9371783757939645825076) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1022418280818081818) (lf 1794139) (lf 1794139)) (node (lf 141303956299993) (lf 1153022669206519822) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14832377997) (lf 136348368306254) (lf 140752253059132) (lf 14832377997)) (node (lf 94905178124557991190806554) (lf 9150611983537613340730) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131407277777063) (lf 1022438073504071728) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227907) (lf 990873288056471572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138823) (lf 3293511) (lf 828746997858500634) (lf 1138823)) (node (lf 11879653543) (lf 1135043454465704056) (lf 11879653543) (lf 11879653543)) (node (lf 729161) (lf 1080989262411497568) (lf 729161) (lf 729161)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 3506557) (lf 1044957170078908448) (lf 10403029131)) (node (lf 96218744414351) (lf 8043591159733843034158) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443285653) (lf 1022424877082640398) (lf 16443285653) (lf 16443285653)) (node (lf 2056419) (lf 7010438366023221690382) (lf 2056419) (lf 2056419))) (node (node (lf 12147957909) (lf 963869285229969460) (lf 8117423173124600873008) (lf 12147957909)) (node (lf 1098977826827436180) (lf 8855419039062914973748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057755) (lf 124805307662368) (lf 68725987057755) (lf 68725987057755)) (node (lf 9187586568371679461560) (lf 8117540248023215046670) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228079631) (lf 1080981567373705302) (lf 1153049060707205182) (lf 4228079631)) (node (lf 69823216705583) (lf 1026940568519524430) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642343) (lf 140754334187576) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 140752387735572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3440987) (lf 738678303845810208) (lf 1155205)) (node (lf 12550774955) (lf 7896017206044386557996) (lf 12550774955) (lf 12550774955)) (node (lf 119860392116362) (lf 9298194966416557129828) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523735143) (lf 1153009474932572172) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 810742499986800684) (lf 855774093315112996) (lf 1171471)) (node (lf 62125695672337) (lf 9150548926545760272430) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 1022418280415428628) (lf 135804250415303) (lf 135804250415303)) (node (lf 2040053) (lf 7969714093854136991758) (lf 2040053) (lf 2040053))) (node (node (lf 3825410069) (lf 1135006071070359604) (lf 140749836877880) (lf 3825410069)) (node (lf 1107989974287270054) (lf 9298194940028278063156) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510288929) (lf 90166597746724) (lf 6510288929) (lf 6510288929)) (node (lf 114852565098911132447113276) (lf 1153006176934510612) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013854883) (lf 125351037239301) (lf 140752388325468) (lf 12013854883)) (node (lf 12819243169) (lf 1117019159478976590) (lf 12819243169) (lf 12819243169)) (node (lf 132506789404841) (lf 17180680252) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178789) (lf 6789140491931134230550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335879) (lf 3457383) (lf 7969822190140798730272) (lf 335879)) (node (lf 90673421238057828838834188) (lf 981879282807193644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 794697) (lf 124805308178464) (lf 794697) (lf 794697)) (node (lf 141303419363561) (lf 8117396131735627300876) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288604689) (lf 1080958476085460999) (lf 1153042461892509732) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 8855473078959908634670) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769431) (lf 1022413882503069718) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8117315068041846112270) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1144016568389681157) (lf 990896377800671292) (lf 1269787)) (node (lf 1515689) (lf 8043744288718243676218) (lf 1515689) (lf 1515689)) (node (lf 130307766132901) (lf 1022424878693253158) (lf 130307766132901) (lf 130307766132901)) (node (lf 140204310257855) (lf 999889287162134548) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412490009117514285188) (lf 138546787385351) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 1135024762163822678) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 1022438074980466758) (lf 909421) (lf 909421)) (node (lf 3244337) (lf 855766396733718550) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3162431) (lf 1153042460952985622) (lf 286727)) (node (lf 1384489) (lf 1117019160485757030) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 9298185953719744233562) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 17181728990) (lf 1859755) (lf 1859755))) (node (node (lf 1253521) (lf 3375481) (lf 999906880153747488) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 9150611975841031946284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832787653) (lf 140752723214348) (lf 14832787653) (lf 14832787653)) (node (lf 811059) (lf 7231790287708884205582) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1080959577006932014) (lf 999900284157624368) (lf 10403111059)) (node (lf 33538661720085) (lf 1116991671688085556) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584816600607743361050) (lf 1022425977399590938) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956283625) (lf 1044913185855340558) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 120957017735316) (lf 138547525812302) (lf 1153029269497610302) (lf 120957017735316)) (node (lf 1126004372998078634) (lf 9298239979323086733370) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407143297191) (lf 140752723509296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 7969849205141493235732) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3260753) (lf 882790193923850266) (lf 1204363)) (node (lf 12416524453) (lf 1144052852743716988) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1080990361923141728) (lf 14564270279) (lf 14564270279)) (node (lf 16175177957) (lf 675616913946230796) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 3408255) (lf 1153012775078117412) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 9297969756748374245422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070428668052) (lf 124809469083662) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1859763) (lf 999881590177972238) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 98962489376773) (lf 8117450194722365145136) (lf 1237015)) (node (lf 12819308711) (lf 1026919677798645812) (lf 12819308711) (lf 12819308711)) (node (lf 1810651) (lf 1022435873407041568) (lf 1810651) (lf 1810651)) (node (lf 1040507) (lf 8560280120191559106574) (lf 1040507) (lf 1040507))) (node (node (lf 1288063580033433614) (lf 119853210615813) (lf 1153040265016705092) (lf 1288063580033433614)) (node (lf 1564859) (lf 125351037239374) (lf 1564859) (lf 1564859)) (node (lf 62129454227529) (lf 124807723647036) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293461) (lf 999883789738131478) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1153011675298037792) (lf 1105927)) (node (lf 11745452171) (lf 8486313016404165951532) (lf 11745452171) (lf 11745452171)) (node (lf 6241738765) (lf 9372026978707803340900) (lf 6241738765) (lf 6241738765)) (node (lf 8523735087) (lf 999889286625263628) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 94567060324396) (lf 1044925280483246116) (lf 783705509597364358)) (node (lf 11216124826914660876304) (lf 8855419035764380090414) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 1022424877485293588) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 1153009475066789902) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 102263507501114) (lf 8117450199120411656248) (lf 5973155865)) (node (lf 1107989973884518550) (lf 9372026952319524274228) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 811075) (lf 1022425978070679588) (lf 811075) (lf 811075)) (node (lf 1153060609606910172) (lf 720657308266528788) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 55528894341157) (lf 126450683084805) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248493745) (lf 1144046255204073550) (lf 17248493745) (lf 17248493745)) (node (lf 132506789388489) (lf 1022435875420307518) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 1153011674626949142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3359083) (lf 855771894291857440) (lf 204817)) (node (lf 130304007577765) (lf 1116987273641574444) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473472877395984) (lf 1130491476795719692) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 132507057856689) (lf 1044912086343712780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715087) (lf 1135001673023848492) (lf 792724797909237798) (lf 10805715087)) (node (lf 12550840499) (lf 9150666020136072118318) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 137998776107030) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 7010555459613533536270) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 119855693643854) (lf 122058944577596) (lf 12550627467)) (node (lf 12416622761) (lf 981886979791339578) (lf 12416622761) (lf 12416622761)) (node (lf 130307497435301) (lf 138003608813606) (lf 130307497435301) (lf 130307497435301)) (node (lf 9445881521099733975230) (lf 6789194534027151147028) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368103) (lf 139647037456480) (lf 1368103) (lf 1368103)) (node (lf 6778593349) (lf 8855473100950141190230) (lf 6778593349) (lf 6778593349)) (node (lf 1007727) (lf 140752723689542) (lf 1007727) (lf 1007727)) (node (lf 3424565) (lf 990874387568099350) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 7010483408616565243930) (lf 286739)) (node (lf 7046766631) (lf 1135039055815114757) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 9298194960918998990938) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 6051171644292049518604) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 3473785) (lf 999907979665391648) (lf 1646745)) (node (lf 97318524510375) (lf 9298194935630231552044) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443482329) (lf 1022401787338113038) (lf 16443482329) (lf 16443482329)) (node (lf 2056437) (lf 1153002877996924942) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 1116988374160179246) (lf 882802288551755824) (lf 14161240211)) (node (lf 99517816152213) (lf 963869282746941492) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 1044959918455324698) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641107641) (lf 999903580410855438) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214813719) (lf 981902375437156438) (lf 999917877283455038) (lf 2214813719)) (node (lf 9224227823600260169882) (lf 9372080998813587701818) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8781695141208057757862) (lf 1022424879901212728) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260681) (lf 1153029266679037972) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3178841) (lf 1153025968546758682) (lf 1597587)) (node (lf 15637881001) (lf 8043564137036567134252) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 1117024657037197408) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 693631312455745548) (lf 15906676909) (lf 15906676909))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 999895885305741348) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8855274920576303972398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 140754333843470) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 7010456380421731205134) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 1026919680013271092) (lf 999920075367219248) (lf 14429642899)) (node (lf 12819259559) (lf 1135006070466150452) (lf 12819259559) (lf 12819259559)) (node (lf 139652943790294) (lf 124809469231136) (lf 139652943790294) (lf 139652943790294)) (node (lf 2089211) (lf 1153049057485979662) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455625232) (lf 1026940570868416602) (lf 1153049061109858372) (lf 1297089471455625232)) (node (lf 2089151) (lf 138546787385422) (lf 2089151) (lf 2089151)) (node (lf 66528037642281) (lf 124809065988156) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227927) (lf 6789122477532624715798) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3514795) (lf 8560036935707285307424) (lf 581639)) (node (lf 1417261) (lf 837764093925867564) (lf 1417261) (lf 1417261)) (node (lf 761869) (lf 9150666050922397696102) (lf 761869) (lf 761869)) (node (lf 16175194287) (lf 792710504258076684) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 94564442800133) (lf 999903581887250468) (lf 1187857)) (node (lf 11879702673) (lf 1026916379263762478) (lf 11879702673) (lf 11879702673)) (node (lf 135804116066455) (lf 138003608666132) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 8117306060842591354894) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 102261024309255) (lf 999920075904090168) (lf 14563877015)) (node (lf 1405154423310975000) (lf 981886979388588090) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1859779) (lf 1044959919126413348) (lf 1859779) (lf 1859779)) (node (lf 14093884496544902529086) (lf 999887088138846228) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414894044227608580) (lf 131948912312325) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140750240546992) (lf 8412697199984778100822) (lf 140750240546992) (lf 140750240546992)) (node (lf 136905372803273) (lf 1022425980218163268) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227943) (lf 792716001816215574) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598041) (lf 3506539) (lf 990879885126238240) (lf 598041)) (node (lf 8707655931444491223180) (lf 9150548925446248644652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761491) (lf 1022418279878557708) (lf 1761491) (lf 1761491)) (node (lf 9445818464107210014896) (lf 7969876222341210996748) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879587985) (lf 837765197128482862) (lf 8560118003799113007142) (lf 11879587985)) (node (lf 1466531) (lf 9372062977818008420398) (lf 1466531) (lf 1466531)) (node (lf 14564384969) (lf 1022438071759241238) (lf 14564384969) (lf 14564384969)) (node (lf 2023639) (lf 999895883829346318) (lf 2023639) (lf 2023639))) (node (node (lf 10805797013) (lf 9060483150) (lf 1044943972181000252) (lf 10805797013)) (node (lf 16711622809) (lf 9371927876426256826426) (lf 16711622809) (lf 16711622809)) (node (lf 8707908163813707907236) (lf 1022418282294476848) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249067257) (lf 1153018271562596372) (lf 17249067257) (lf 17249067257))) (node (node (lf 10847144904496058220550) (lf 1080989263820882020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369576645) (lf 9298239994716249522262) (lf 15369576645) (lf 15369576645)) (node (lf 614443) (lf 138003609223256) (lf 614443) (lf 614443)) (node (lf 3227961) (lf 7231979443291280621590) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1153012774407028762) (lf 1138821)) (node (lf 3825606697) (lf 1144046255204073477) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 9298276025712291807322) (lf 7047028807) (lf 7047028807)) (node (lf 925805) (lf 8559928838321111941132) (lf 925805) (lf 925805))) (node (node (lf 1006739467) (lf 3391869) (lf 999917875270189088) (lf 1006739467)) (node (lf 131403519221927) (lf 9298276000423524368428) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449493) (lf 1022413881966198798) (lf 16443449493) (lf 16443449493)) (node (lf 2056439) (lf 6124994650483552600078) (lf 2056439) (lf 2056439))) (node (node (lf 10182836929063844724740) (lf 1144009971924451374) (lf 122057602334768) (lf 10182836929063844724740)) (node (lf 828761849185206420) (lf 9371909858729212428340) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224362949183415074970) (lf 1022408385615937568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904835801273) (lf 1153029266276384782) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128791) (lf 1026938371845161046) (lf 8560280146579838173246) (lf 4228128791)) (node (lf 68723570810925) (lf 1080981565829988430) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243941) (lf 124809469427768) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244301) (lf 1153040261795479572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3293529) (lf 1153049058291286042) (lf 106501)) (node (lf 3959791659) (lf 9297942734051098345516) (lf 3959791659) (lf 3959791659)) (node (lf 745547) (lf 1144050653250650208) (lf 745547) (lf 745547)) (node (lf 7584211047) (lf 7231844329804901122060) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 783720902088310828) (lf 7010591500505180471332) (lf 9731940491)) (node (lf 62125695688749) (lf 1080959575597367342) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1130491477332590612) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 6125039686479826386958) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797335) (lf 1080962875541815348) (lf 855785088431390776) (lf 2214797335)) (node (lf 16577454247) (lf 9150611980239078457396) (lf 16577454247) (lf 16577454247)) (node (lf 17047478486) (lf 140754333990944) (lf 17047478486) (lf 17047478486)) (node (lf 14020088513050675347548) (lf 999881590580625428) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11208532131) (lf 1117012563281772634) (lf 999920078051573848) (lf 11208532131)) (node (lf 17114325167) (lf 1117018059967332430) (lf 17114325167) (lf 17114325167)) (node (lf 136904835916005) (lf 15235530812) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178785) (lf 7969714098252183502870) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3457381) (lf 999895885037305888) (lf 1630343)) (node (lf 33538393350157) (lf 8855274919476792344620) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920480632667160590) (lf 9372063008604333998182) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1144046262788341934) (lf 999895883695128588) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 139279) (lf 1026915281966759980) (lf 1153030367264423972) (lf 139279)) (node (lf 16174686381) (lf 1144009971320225838) (lf 16174686381) (lf 16174686381)) (node (lf 9076770979996205891734) (lf 1022401787874983958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 6494001589552452780046) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 1080966174210916410) (lf 140752388030520) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 1080966172667134010) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280644) (lf 1022418281623388198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358953183) (lf 738671706776043540) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 99517413531813) (lf 136348368306272) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 9298140915524447191126) (lf 4765294659) (lf 4765294659)) (node (lf 8855486620552901755048) (lf 138003609059396) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457325) (lf 828744798835245078) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187975) (lf 3441009) (lf 7969849211738563002400) (lf 1187975)) (node (lf 1433647) (lf 9298140892434703007788) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1022425976460066828) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011597586608) (lf 1153040261258608652) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1812111379) (lf 963865986695086126) (lf 8117423167627042734118) (lf 1812111379)) (node (lf 1482805) (lf 837768493180338228) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 140754333909014) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164280) (lf 7010591488410552565774) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832328853) (lf 126452763508814) (lf 1044953867785797692) (lf 14832328853)) (node (lf 94905178124558541550665770) (lf 1116994970223116346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273252903) (lf 138000520937520) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249018097) (lf 8560117993903508357140) (lf 17249018097) (lf 17249018097))) (node (node (lf 11745435815) (lf 1117018059967332359) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 9372081014206750490710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 124809469722716) (lf 2056429) (lf 2056429)) (node (lf 3359035) (lf 8560145016600784257046) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 1153030366324899862) (lf 155653)) (node (lf 15503515811) (lf 1144039658738401380) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 1135026961187078234) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 127558584352872) (lf 1958091) (lf 1958091))) (node (node (lf 1253509) (lf 3424627) (lf 7305793446681575456800) (lf 1253509)) (node (lf 25841409253391) (lf 1135001672419639340) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832836819) (lf 124809469067276) (lf 14832836819) (lf 14832836819)) (node (lf 974931) (lf 5534689832924518449166) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1026916381478387758) (lf 140752387883046) (lf 10403094675)) (node (lf 33538930286629) (lf 981883680853704756) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191374922) (lf 84669039607834) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905775456473) (lf 855761998687207438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14832279693) (lf 136348502523982) (lf 127558247841852) (lf 14832279693)) (node (lf 105015911276699) (lf 9298185936127558189114) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288199) (lf 124809469362224) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260675) (lf 122055723286548) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3342663) (lf 999900282681229338) (lf 1204359)) (node (lf 12416524455) (lf 1135043453861691399) (lf 12416524455) (lf 12416524455)) (node (lf 860233) (lf 1117018059967332448) (lf 860233) (lf 860233)) (node (lf 1024109) (lf 666609714691473420) (lf 1024109) (lf 1024109))) (node (node (lf 11476770955) (lf 3539325) (lf 140752387833888) (lf 11476770955)) (node (lf 105015105872015) (lf 810743596881182766) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269854691524) (lf 1022425976594284558) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056403) (lf 7305586271203111387150) (lf 2056403) (lf 2056403))) (node (node (lf 1253525) (lf 963869285364187188) (lf 999903582692556848) (lf 1253525)) (node (lf 1098979476296204436) (lf 9150566944242804670516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8389369947) (lf 1022421579755667488) (lf 8389369947) (lf 8389369947)) (node (lf 9445854497302006923448) (lf 999917874062229518) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 4228046863) (lf 1117010364392734806) (lf 8560181070686570725444) (lf 4228046863)) (node (lf 8523341883) (lf 1080983764853276750) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243913) (lf 104460248924220) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195157) (lf 1153049057888632852) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3473755) (lf 8117306070738196004896) (lf 1220741)) (node (lf 11611234443) (lf 8043591158634331406380) (lf 11611234443) (lf 11611234443)) (node (lf 614469) (lf 9371981942711529554020) (lf 614469) (lf 614469)) (node (lf 7449927759) (lf 738667308729532428) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154255887) (lf 837764097616855084) (lf 882795691481989156) (lf 3154255887)) (node (lf 11215841098488869093392) (lf 981880382721572910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 81370504724500) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 8117288046444081840142) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972893717) (lf 1135006070465789959) (lf 999903583229427768) (lf 5972893717)) (node (lf 1107989974287270038) (lf 9371981916323250487348) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1585320401323098144) (lf 124805576097828) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 9445872513900345131228) (lf 6051252713483388846100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013887651) (lf 125353251864672) (lf 140753059430504) (lf 12013887651)) (node (lf 17248542897) (lf 1135033558256894030) (lf 17248542897) (lf 17248542897)) (node (lf 136904835915977) (lf 17181728828) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 738672806287671318) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598023) (lf 3211625) (lf 999900283083882528) (lf 598023)) (node (lf 97318390292645) (lf 94564443078700) (lf 97318390292645) (lf 97318390292645)) (node (lf 925793) (lf 16845135932) (lf 925793) (lf 925793)) (node (lf 132507192074417) (lf 1153022669072302092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 270353) (lf 1116987274514333740) (lf 140752387866660) (lf 270353)) (node (lf 1466419) (lf 9150620984139798331438) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1022418280549646358) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 999890386271125518) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 1144016568860000314) (lf 122058541875260) (lf 6107389979)) (node (lf 1515673) (lf 8412679170193105797178) (lf 1515673) (lf 1515673)) (node (lf 134705812644037) (lf 1022425978204897318) (lf 134705812644037) (lf 134705812644037)) (node (lf 140203773386943) (lf 8560027921910960783380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526037914533249156) (lf 138547525812320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 1144031961552781398) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 124809469542470) (lf 893003) (lf 893003)) (node (lf 3260721) (lf 882787994900594710) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 1044957169407819798) (lf 548871)) (node (lf 2751782949) (lf 1135033558861054054) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 9371972930014716657754) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 17181925598) (lf 2056395) (lf 2056395))) (node (node (lf 1384593) (lf 3408249) (lf 8560172043696106668064) (lf 1384593)) (node (lf 91277957880799342247591950) (lf 9371972904725949218860) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14832787605) (lf 140754333827084) (lf 14832787605) (lf 14832787605)) (node (lf 679987) (lf 7969660050658608447502) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1080959577141149742) (lf 8560118009296671146032) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1135006070466002996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696388194831515674) (lf 1022435873004388378) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956283609) (lf 140747018305550) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 120957017735308) (lf 139646903238734) (lf 999907981678657598) (lf 120957017735308)) (node (lf 1126004372998078618) (lf 9372026955618059157562) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135805189808295) (lf 140754334122032) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178761) (lf 999903580813508628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3359063) (lf 122056125939738) (lf 1335435)) (node (lf 15637749925) (lf 1144052852877934716) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 1117019159478976608) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 7010438364923710062604) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 3441023) (lf 6789194542823244169252) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 9371756733043346669614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269451923604) (lf 138003608616974) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1728691) (lf 8559964868217642598414) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 98964972765236) (lf 1153029268558086192) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 1035926877187604532) (lf 12819308695) (lf 12819308695)) (node (lf 16980353243) (lf 1130522264463933472) (lf 16980353243) (lf 16980353243)) (node (lf 1007707) (lf 1153042460416114702) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 119855693693018) (lf 999920076709396548) (lf 1318945)) (node (lf 12819325103) (lf 126450683084878) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 108858295500860) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326229) (lf 8559982887014198624278) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122887) (lf 3375457) (lf 6494001599448057430048) (lf 122887)) (node (lf 12550758563) (lf 8855247897879028072492) (lf 12550758563) (lf 12550758563)) (node (lf 761925) (lf 9298276031209849946212) (lf 761925) (lf 761925)) (node (lf 7449731119) (lf 1153011673955860492) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174434898054) (lf 963864887183458348) (lf 140748494700580) (lf 79174434898054)) (node (lf 11879702701) (lf 9150566940944269787182) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 1022425976996937748) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007269) (lf 6493992582353198022670) (lf 2007269) (lf 2007269))) (node (node (lf 10268893333) (lf 102263641718842) (lf 1153030368606601272) (lf 10268893333)) (node (lf 1515577) (lf 9372062981116543303732) (lf 1515577) (lf 1515577)) (node (lf 811043) (lf 1022435873675477028) (lf 811043) (lf 811043)) (node (lf 1139548161054703836) (lf 7231844334202947633172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88253503491431971867082756) (lf 126452763508832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248493729) (lf 1135043453861691470) (lf 17248493729) (lf 17248493729)) (node (lf 132506789388457) (lf 124809469476926) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326245) (lf 7305658333195195957270) (lf 3326245) (lf 3326245)))) (node (node (node (lf 335889) (lf 3391851) (lf 882793492458733600) (lf 335889)) (node (lf 130304007577741) (lf 1135001672419491884) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1022407284762116108) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 140746884087820) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879456911) (lf 1135001672419213319) (lf 999895885439959078) (lf 11879456911)) (node (lf 12148170915) (lf 9298239972726016966702) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495359512) (lf 1022424877619511318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089207) (lf 7305703364793423233038) (lf 2089207) (lf 2089207))) (node (node (lf 14698111115) (lf 119855827861582) (lf 1044942872669356092) (lf 14698111115)) (node (lf 16711622837) (lf 8855419042361449857082) (lf 16711622837) (lf 16711622837)) (node (lf 134705543946405) (lf 1044959919260631078) (lf 134705543946405) (lf 134705543946405)) (node (lf 9408965512754617893054) (lf 792714902304587796) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 56628003282983) (lf 1035953267547095140) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 9150621006130030886998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 140754334302278) (lf 909387) (lf 909387)) (node (lf 3473717) (lf 122055857504278) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 999887088541499418) (lf 548883)) (node (lf 3288670245) (lf 1135039056419192944) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 9371981937213971415130) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 6493893502061884063756) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 3187075) (lf 8560181050895361425440) (lf 1646761)) (node (lf 97318524510351) (lf 9371981911925203976236) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836757) (lf 1022405085873045518) (lf 14832836757) (lf 14832836757)) (node (lf 2007267) (lf 5682272792713718054926) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1135002772535476270) (lf 891809487940714544) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 8412679166894570913844) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 140752723329050) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185305) (lf 8560145012202737745934) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214813711) (lf 117656670437462) (lf 8560262132181328658494) (lf 2214813711)) (node (lf 33539064504365) (lf 117654187327566) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076843046387410583718) (lf 1022425979412856888) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293449) (lf 999907978860085268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3211609) (lf 1153040262198132762) (lf 1597603)) (node (lf 8560118009301034123428) (lf 783720899605282860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874296258756) (lf 1135039055815114848) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16980484269) (lf 1153006176397639692) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 95666437472263) (lf 8560081973902582349860) (lf 1155085)) (node (lf 1450033) (lf 9150422825756193669166) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 1022399588717477908) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131109) (lf 999883789201260558) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 1026919677798285319) (lf 1153042462697816112) (lf 963853893275631750)) (node (lf 12819259543) (lf 1144013269855109172) (lf 12819259543) (lf 12819259543)) (node (lf 14967062742) (lf 138003608764448) (lf 14967062742) (lf 14967062742)) (node (lf 2056411) (lf 6789077440436839301140) (lf 2056411) (lf 2056411))) (node (node (lf 1319065) (lf 1035947770123173978) (lf 999920076843614278) (lf 1319065)) (node (lf 17114325167) (lf 139646433230926) (lf 17114325167) (lf 17114325167)) (node (lf 108807751456828358694338600) (lf 120952923586620) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277079) (lf 720658407778156566) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3375461) (lf 1153012774809681952) (lf 1171591)) (node (lf 33538124898341) (lf 7896044227642150830124) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241689613) (lf 9298240003512342544486) (lf 6241689613) (lf 6241689613)) (node (lf 17114718439) (lf 7010555458514021908492) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 94566926254124) (lf 8560145024297365651492) (lf 1140973581)) (node (lf 16174686383) (lf 1080959575597514798) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571270) (lf 1044959918052671508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 999889286759481358) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780629) (lf 102263641866298) (lf 8560280143281303289912) (lf 10805780629)) (node (lf 1405189058262892584) (lf 102261024473146) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1859747) (lf 140752723410980) (lf 1859747) (lf 1859747)) (node (lf 1720444884832141374) (lf 8560009907512451268628) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 125905424130211) (lf 131950321729632) (lf 125905424130211) (lf 125905424130211)) (node (lf 140750240546976) (lf 8486484176279750525014) (lf 140750240546976) (lf 140750240546976)) (node (lf 136905372803241) (lf 1022435875822960708) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309863) (lf 7010555464011580047382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3539307) (lf 122056528592928) (lf 598057)) (node (lf 1062946280693907596) (lf 9298122878036193493036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794259) (lf 76972458213388) (lf 1794259) (lf 1794259)) (node (lf 1085498367919587504) (lf 8117450174931155845132) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 792721505079378060) (lf 837765197262700590) (lf 1153022670817132582) (lf 792721505079378060)) (node (lf 1466515) (lf 9372080992216517935150) (lf 1466515) (lf 1466515)) (node (lf 16711885015) (lf 124809469149206) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 8560081961807954444302) (lf 2039929) (lf 2039929))) (node (node (lf 10805797005) (lf 125353251864654) (lf 140750776483900) (lf 10805797005)) (node (lf 1531963) (lf 1026922976333529146) (lf 1531963) (lf 1531963)) (node (lf 9003056068993060733092) (lf 96763667513392) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249067249) (lf 828743699323617300) (lf 17249067249) (lf 17249067249))) (node (node (lf 10847144907794660253702) (lf 1080989262411497479) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026930679425286276) (lf 9372026971011221946454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133264657432618) (lf 1044959922616074328) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277113) (lf 7969849206241004863510) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 792718200839471130) (lf 1204357)) (node (lf 7046832169) (lf 1144046255673950320) (lf 7046832169) (lf 7046832169)) (node (lf 598085) (lf 9372063002007264231514) (lf 598085) (lf 598085)) (node (lf 7584194605) (lf 1152999579327774732) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 3416479) (lf 1153040262600785952) (lf 1812045835)) (node (lf 105015240155279) (lf 9372062976718496792620) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443482309) (lf 1022418280012775438) (lf 16443482309) (lf 16443482309)) (node (lf 2023651) (lf 6493929531958414721038) (lf 2023651) (lf 2023651))) (node (node (lf 1243022086067363844) (lf 837768495663366196) (lf 1044931877553012784) (lf 1243022086067363844)) (node (lf 1098979476296319140) (lf 981883681256456244) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956382669815962) (lf 1022413883174158368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360920) (lf 8117459183229922230286) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228128783) (lf 1035945570965700694) (lf 1153042463637340222) (lf 4228128783)) (node (lf 1423171021246464044) (lf 1117010363385823310) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66527500755045) (lf 138003608961080) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260685) (lf 999920073488171028) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3342681) (lf 6125057710773940551712) (lf 172037)) (node (lf 3959808043) (lf 9371729710346070769708) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 1144052852273938528) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 8117288045344570212364) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 783720902222528556) (lf 8117396144929766834212) (lf 11610988683)) (node (lf 62125695688745) (lf 1135002771931119662) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881991) (lf 1022407285298987028) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 6493974567954688507918) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 1080962875676033076) (lf 990893079265771576) (lf 3825410071)) (node (lf 16577454231) (lf 9371972909123995729972) (lf 16577454231) (lf 16577454231)) (node (lf 6510321753) (lf 1022408385884373028) (lf 6510321753) (lf 6510321753)) (node (lf 14020088513050675347516) (lf 1153003977911222292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476967587) (lf 1117012563415990362) (lf 1153042465382170712) (lf 11476967587)) (node (lf 12819308721) (lf 1135032458745249870) (lf 12819308721) (lf 12819308721)) (node (lf 128108608659657) (lf 16846143548) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211553) (lf 999887088273063958) (lf 3211553) (lf 3211553)))) (node (node (node (lf 57349) (lf 3539301) (lf 8560081971703559094304) (lf 57349)) (node (lf 59927477755949) (lf 9150422824656682041388) (lf 59927477755949) (lf 59927477755949)) (node (lf 794703) (lf 9372081023002843512934) (lf 794703) (lf 794703)) (node (lf 1974385) (lf 8560081960708442816524) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1035922481221517356) (lf 1153040262869221412) (lf 2214731789)) (node (lf 132503030833297) (lf 8486529190285791756334) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061472918) (lf 1022405086409916438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 747675607495917582) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 1116994971095728186) (lf 1153049060304551992) (lf 14563942553)) (node (lf 1515701) (lf 1116994970222968890) (lf 1515701) (lf 1515701)) (node (lf 107598678076773038304280612) (lf 91266109374502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358953151) (lf 7010501419716539875348) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125905692598437) (lf 136348502524000) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 9371927891819419615318) (lf 13356277955) (lf 13356277955)) (node (lf 9150634525732254580904) (lf 1044959921273897028) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522861) (lf 7969822184643240591382) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253511) (lf 3457393) (lf 8117423164328507850784) (lf 1253511)) (node (lf 34637904994343) (lf 1026915279752134700) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 1022435872064864268) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 999920072951300108) (lf 974965) (lf 974965))) (node (node (lf 3422724115) (lf 963865986829303854) (lf 1153025969352065062) (lf 3422724115)) (node (lf 31339638579237) (lf 8855274923874838855732) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885001) (lf 1022405086678351898) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 7969822180245194080270) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14832328845) (lf 126452897726542) (lf 140751984590908) (lf 14832328845)) (node (lf 94905178124558541550665754) (lf 1135009369001033786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798918) (lf 1022424879364341808) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 1157564759124410608) (lf 1153022669609173012) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 127005338443943) (lf 1117018060974129252) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1026940568519573594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 138003609256028) (lf 1941707) (lf 1941707)) (node (lf 3391803) (lf 1153025968278323222) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 1153040261929697302) (lf 90119)) (node (lf 15503581351) (lf 1080990363332509798) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 1144034160576036954) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 138004280361064) (lf 1958059) (lf 1958059))) (node (node (lf 1384581) (lf 3506547) (lf 7969876233336327274528) (lf 1384581)) (node (lf 34637770711055) (lf 1144008871808598060) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352197) (lf 138003608600588) (lf 14564352197) (lf 14564352197)) (node (lf 974899) (lf 5903624714399380570126) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1026916381612605486) (lf 1153049059096592422) (lf 12013707411)) (node (lf 33538930286613) (lf 98962489589812) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191374874) (lf 124804905009178) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775456441) (lf 972855590743670798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87971266199692) (lf 138546787237893) (lf 17181687868) (lf 87971266199692)) (node (lf 105015911211163) (lf 9371972912422530613306) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805324288167) (lf 138003608895536) (lf 135805324288167) (lf 135805324288167)) (node (lf 3416479) (lf 1044916484390223892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3457359) (lf 1153022670011826202) (lf 1335431)) (node (lf 15637749927) (lf 1135043454599921784) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 1135032458745249888) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 1153002877862707212) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 3359103) (lf 1153049058693939232) (lf 13624254603)) (node (lf 131403384938639) (lf 8486313017503677579310) (lf 131403384938639) (lf 131403384938639)) (node (lf 990910679371776148) (lf 1022435872199081998) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056371) (lf 7969669057857863204878) (lf 2056371) (lf 2056371))) (node (node (lf 12147957909) (lf 981883683739484212) (lf 8560145030894435418160) (lf 12147957909)) (node (lf 12416606375) (lf 9298140896832749518900) (lf 12416606375) (lf 12416606375)) (node (lf 8389402717) (lf 1022424878290599968) (lf 8389402717) (lf 8389402717)) (node (lf 9445854496202495295672) (lf 1153040261392826382) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1288063580436119574) (lf 1135024762768031830) (lf 1153030369411907652) (lf 1288063580436119574)) (node (lf 8523341871) (lf 1135026961187029070) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243881) (lf 124807320944700) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227925) (lf 5903651740395191353366) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1351813) (lf 3490139) (lf 999889287967440928) (lf 1351813)) (node (lf 11745452195) (lf 810742497369554988) (lf 11745452195) (lf 11745452195)) (node (lf 6241738821) (lf 9150666049822886068324) (lf 6241738821) (lf 6241738821)) (node (lf 7449927727) (lf 7010501415318493364236) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985295) (lf 837764092583575559) (lf 990882084149493796) (lf 5301985295)) (node (lf 91882494582086001678942224) (lf 8412697177994545545262) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 124804502355988) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 999887087736193038) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825475609) (lf 1135006071204577332) (lf 8560145035292481929272) (lf 3825475609)) (node (lf 1107986675349635222) (lf 9150666023434607001652) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 827491) (lf 1022421580024102948) (lf 827491) (lf 827491)) (node (lf 1153060609606975724) (lf 6493974571253223391252) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8338730055520019054755) (lf 125351037239303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17248542881) (lf 1117024657037197390) (lf 17248542881) (lf 17248542881)) (node (lf 136904835915945) (lf 17181925436) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 999889287296352278) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204805) (lf 3309929) (lf 8560118000500578123808) (lf 204805)) (node (lf 97318390292621) (lf 1026915279751987244) (lf 97318390292621) (lf 97318390292621)) (node (lf 925713) (lf 1022398488668962828) (lf 925713) (lf 925713)) (node (lf 141303419363505) (lf 855760899175579660) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 401425) (lf 1116987273641295879) (lf 1153049058962374692) (lf 401425)) (node (lf 3959857203) (lf 9298194936729743179822) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 82470016352278) (lf 66526963769417) (lf 66526963769417)) (node (lf 2040055) (lf 1153012773601722382) (lf 2040055) (lf 2040055))) (node (node (lf 12550627475) (lf 1144016568389681159) (lf 1044939574134423612) (lf 12550627475)) (node (lf 2039993) (lf 8855401027962940342330) (lf 2039993) (lf 2039993)) (node (lf 134705812644005) (lf 1022435873809694758) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106334) (lf 1153011674492731412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526040113556504708) (lf 139646903238752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 9150611998930776129622) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 138003609075782) (lf 892971) (lf 892971)) (node (lf 3309873) (lf 891795194289553430) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 140752387751958) (lf 155659)) (node (lf 3288670247) (lf 1135033558995271782) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575462789254) (lf 8855473103149164445786) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 140753059471464) (lf 2056363) (lf 2056363))) (node (node (lf 1646737) (lf 3424633) (lf 1153029267484344352) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 8855473077860397006892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14161584277) (lf 1022398488803180558) (lf 14161584277) (lf 14161584277)) (node (lf 111830139851395718072385586) (lf 999880490666328078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 1116988374025961518) (lf 1153022671488221232) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1144013269854961716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610379350171) (lf 124809469181978) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905641238745) (lf 7969849201842958352398) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120956615032972) (lf 139646433083399) (lf 1153030369009254462) (lf 120956615032972)) (node (lf 1126004372998013082) (lf 9298276008120105762874) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870068535266394310) (lf 101161714024504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211529) (lf 8560145015501272629268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3408215) (lf 140747823611930) (lf 1597579)) (node (lf 12416589993) (lf 6641611587432091074604) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1135033558256894048) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 999881590043754508) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476885643) (lf 3473791) (lf 792723698397610020) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 837765193437495342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269854576788) (lf 1044959917650018318) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9224480056518695862450) (lf 1153003977508569102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 98962489376775) (lf 1153030368069730352) (lf 118207768879251)) (node (lf 12416508055) (lf 1080962874132398132) (lf 12416508055) (lf 12416508055)) (node (lf 2072797) (lf 1022438072430329888) (lf 2072797) (lf 2072797)) (node (lf 1007675) (lf 1044957168870948878) (lf 1007675) (lf 1007675))) (node (node (lf 6509830169) (lf 119855827910746) (lf 1153042464039993412) (lf 6509830169)) (node (lf 17114325179) (lf 131948912312398) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 124807857881148) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162391) (lf 1153006177068728342) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3408225) (lf 7010510433512864399392) (lf 188423)) (node (lf 12550758539) (lf 9297969755648862617644) (lf 12550758539) (lf 12550758539)) (node (lf 892997) (lf 9372063007504822370404) (lf 892997) (lf 892997)) (node (lf 16175194343) (lf 999890386136907788) (lf 16175194343) (lf 16175194343))) (node (node (lf 95667176464518) (lf 981879285692973100) (lf 7969849213937586257956) (lf 95667176464518)) (node (lf 132503030849709) (lf 9298140893534214635566) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 1022435872601735188) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 738668408241160206) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 102261024309253) (lf 999917876880801848) (lf 10805780631)) (node (lf 66524279119913) (lf 9372080995515052818484) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876195) (lf 1022438072698765348) (lf 1876195) (lf 1876195)) (node (lf 2089087) (lf 7969714097152671875092) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 126450683084807) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248428193) (lf 1144052852273938510) (lf 17248428193) (lf 17248428193)) (node (lf 136904835899593) (lf 138003609010238) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162407) (lf 999890386807996438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598033) (lf 3441003) (lf 891800691847692320) (lf 598033)) (node (lf 792728653582860428) (lf 1144008871808450604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 1022408384273760268) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 999903580276637708) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805715085) (lf 1144008872278605868) (lf 8560081975002093977638) (lf 10805715085)) (node (lf 12148170899) (lf 9372026949020989390894) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297584074776) (lf 1022425977131155478) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 7969786151448175050766) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 6443089925) (lf 140750642249788) (lf 14698373275)) (node (lf 136901614280857) (lf 9150566947541339553850) (lf 136901614280857) (lf 136901614280857)) (node (lf 9003074085041039229124) (lf 140752723427366) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067261) (lf 7010555462912068419604) (lf 17249067261) (lf 17249067261))) (node (node (lf 10846892702916925472774) (lf 1035953265466703879) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490495683) (lf 9298194958719975735382) (lf 13490495683) (lf 13490495683)) (node (lf 909355) (lf 1022438076188426328) (lf 909355) (lf 909355)) (node (lf 3178809) (lf 1044917583901851670) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548899) (lf 3260741) (lf 1153009475872096282) (lf 548899)) (node (lf 3825541157) (lf 1135039055815114759) (lf 3825541157) (lf 3825541157)) (node (lf 598087) (lf 9298239996915272777818) (lf 598087) (lf 598087)) (node (lf 7584194661) (lf 639588116927201292) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 1153030366995988512) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 9298239971626505338924) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443449541) (lf 1022407284896333838) (lf 16443449541) (lf 16443449541)) (node (lf 2007251) (lf 5903633721598635327502) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1135002772669693998) (lf 972874282441343024) (lf 1220629)) (node (lf 134702591025317) (lf 8855401024664405458996) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675162) (lf 140754333941786) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 1153025967741452302) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128795) (lf 117656804655190) (lf 1153040264614051902) (lf 4228128795)) (node (lf 68723570860085) (lf 1026938369496236110) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870067985174806694) (lf 1022435875017654328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326217) (lf 1153030366190682132) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 999920073890824218) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8855220876281263800364) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1144046255204073568) (lf 1663051) (lf 1663051)) (node (lf 1135039063399366828) (lf 6493974566855176880140) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3020038157) (lf 98965106622469) (lf 1153018272636338212) (lf 3020038157)) (node (lf 26941189365801) (lf 9297996778346138517550) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419557713788950) (lf 1022401787740766228) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131061) (lf 1153006176531857422) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1035926879268028468) (lf 140752387964976) (lf 1253401)) (node (lf 12013854871) (lf 8486529193584326639668) (lf 12013854871) (lf 12013854871)) (node (lf 139652943790294) (lf 1044959918857977888) (lf 139652943790294) (lf 139652943790294)) (node (lf 2056379) (lf 675621311992741908) (lf 2056379) (lf 2056379))) (node (node (lf 1319057) (lf 1080983766262743130) (lf 140752388145222) (lf 1319057)) (node (lf 12819325103) (lf 1035953265466703950) (lf 12819325103) (lf 12819325103)) (node (lf 108807751488355205353373736) (lf 124809334456380) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490079) (lf 7010483406417541988374) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3391845) (lf 792721499374354464) (lf 1237127)) (node (lf 33538393350181) (lf 8043618180232095678508) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214671) (lf 9372026979807314968678) (lf 5302214671) (lf 5302214671)) (node (lf 16040911023) (lf 7231916387398939181068) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 94564442800135) (lf 1153025969217847332) (lf 2214731791)) (node (lf 11879686313) (lf 1116988373153349678) (lf 11879686313) (lf 11879686313)) (node (lf 8191327264458147414166) (lf 140752723279892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 8560027918612425900046) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393365) (lf 1026922978548154426) (lf 1153042463234687032) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 1026922976333381690) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876069) (lf 140754334023716) (lf 1876069) (lf 1876069)) (node (lf 1720444884832075838) (lf 1153009475469443092) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 99517413499043) (lf 131948912312327) (lf 99517413499043) (lf 99517413499043)) (node (lf 140750240481440) (lf 8855419057754612645974) (lf 140750240481440) (lf 140750240481440)) (node (lf 9150666052579048063176) (lf 1022438074846249028) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326247) (lf 999895884366217238) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 1044923081459990560) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 981879283209945132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 124803965485068) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837104) (lf 999906878811570188) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1204243) (lf 95666437734446) (lf 855775192826740774) (lf 1204243)) (node (lf 12550824099) (lf 837768491972378676) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 138003608682518) (lf 14564384921) (lf 14564384921)) (node (lf 66527500640313) (lf 1153018271159943182) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832378011) (lf 125353386082382) (lf 990910671452045372) (lf 14832378011)) (node (lf 34638710399003) (lf 1035930175722487866) (lf 34638710399003) (lf 34638710399003)) (node (lf 9003074083391570215076) (lf 124806381404208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249050873) (lf 7010591491709087449108) (lf 17249050873) (lf 17249050873))) (node (node (lf 10847144907794593103878) (lf 1080989263955099748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 9298276023513268551766) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 140752723837016) (lf 1958125) (lf 1958125)) (node (lf 3309881) (lf 8117423158830949711894) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 8560081968405024210970) (lf 1335429)) (node (lf 7046897705) (lf 1144046255204073479) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 9372081016405773746266) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 5903624713299868942348) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 3441021) (lf 999920074293477408) (lf 1812062219)) (node (lf 131403519221903) (lf 9372080991117006307372) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832672917) (lf 78071969841166) (lf 14832672917) (lf 14832672917)) (node (lf 2023635) (lf 6789077437138304417806) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 98964972617780) (lf 140749300006960) (lf 12147925139)) (node (lf 1098979476296319124) (lf 8412697181293080428596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 1022418281220735008) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 999907978457432078) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812127759) (lf 1035945571099918422) (lf 1044957172092174398) (lf 1812127759)) (node (lf 1564735) (lf 1135024762163740750) (lf 1564735) (lf 1564735)) (node (lf 57731273498697) (lf 1044959920468590648) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293453) (lf 1153042460818767892) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303109) (lf 3359067) (lf 6493992592248802672672) (lf 303109)) (node (lf 11745468587) (lf 6862999537914772619308) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 8855473108646722584676) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 999887087601975308) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611021453) (lf 810742499852582956) (lf 8560118002699601379364) (lf 11611021453)) (node (lf 62125695688721) (lf 1144009971320078382) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653084887) (lf 1022408384810631188) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980582645) (lf 720654009731645454) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893719) (lf 1116991672560844852) (lf 122058139205688) (lf 5972893719)) (node (lf 16577257623) (lf 8855473082258443518004) (lf 16577257623) (lf 16577257623)) (node (lf 53332555800609) (lf 1022413883442593828) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020088513050675216444) (lf 999883789603913748) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013838499) (lf 1135026961791287386) (lf 140752388292696) (lf 12013838499)) (node (lf 12819308705) (lf 1144039658134208590) (lf 12819308705) (lf 12819308705)) (node (lf 136905372803303) (lf 127550328954940) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244321) (lf 8560009908611962896406) (lf 3244321) (lf 3244321)))) (node (node (node (lf 139271) (lf 3359079) (lf 1153018272367902752) (lf 139271)) (node (lf 33538124849165) (lf 9297996777246626889772) (lf 33538124849165) (lf 33538124849165)) (node (lf 925775) (lf 9372081028500401651824) (lf 925775) (lf 925775)) (node (lf 7584161841) (lf 1153018271025725452) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473613) (lf 1035922479140667399) (lf 999920074561912868) (lf 3288473613)) (node (lf 16174686377) (lf 9150611976940543574062) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 1022407285433204758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 7305658328797149446158) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139161) (lf 1116994971229945914) (lf 882809985133166652) (lf 14564139161)) (node (lf 12416622745) (lf 1135009369000886330) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076771388835266596) (lf 124805710315558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358887647) (lf 7231862348601457147924) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 138546787385349) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 1080981565830070358) (lf 13624713411) (lf 13624713411)) (node (lf 9150666052579047833768) (lf 140752723673156) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457327) (lf 999900282412793878) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384583) (lf 3482023) (lf 999903581618815008) (lf 1384583)) (node (lf 26941189316623) (lf 1035922479141093420) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1130522263121756172) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 1153042460281896972) (lf 958547) (lf 958547))) (node (node (lf 5570207763) (lf 981880385204600878) (lf 999906880556400678) (lf 5570207763)) (node (lf 33538661834789) (lf 9150422829054728552500) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711884953) (lf 1022407285701640218) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543862660726840) (lf 999900281875922958) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805747853) (lf 131950321729614) (lf 122060555386940) (lf 10805747853)) (node (lf 94905178124558541550600218) (lf 1144016568389992506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563847118798886) (lf 1022425978875985968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162371) (lf 855765297222090772) (lf 3162371) (lf 3162371))) (node (node (lf 15503532199) (lf 1135032459349426276) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821732469624815622) (lf 1035947767908532314) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 1044959922884509788) (lf 1941675) (lf 1941675)) (node (lf 3440955) (lf 999906879482658838) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155655) (lf 3309885) (lf 999920073622388758) (lf 155655)) (node (lf 8486285992611741450374) (lf 1080990363466727526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 8855464095949909688410) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 17181687907) (lf 1859787) (lf 1859787))) (node (node (lf 1646725) (lf 3252619) (lf 8117450185926272122912) (lf 1646725)) (node (lf 61027123585039) (lf 8855464070661142249516) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564352149) (lf 1044959917515800588) (lf 14564352149) (lf 14564352149)) (node (lf 811091) (lf 7010429358823966933006) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1035923580867362862) (lf 828759092486406192) (lf 14161191059)) (node (lf 31339638464533) (lf 1080962874132250676) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191309338) (lf 1022424877887946778) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905775325369) (lf 122055320633358) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990879889287708812) (lf 138547391594574) (lf 140753058463804) (lf 990879889287708812)) (node (lf 102816351084699) (lf 8855473085556978401338) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108608413863) (lf 1044959919931719728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 140747420958740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3244369) (lf 855768595756974106) (lf 1597575)) (node (lf 11879653541) (lf 1144050653720461432) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 1144039658134208608) (lf 13490512069) (lf 13490512069)) (node (lf 892973) (lf 5903633720499123699724) (lf 892973) (lf 892973))) (node (node (lf 10403045515) (lf 3383707) (lf 747687702123823140) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 8855247898978539700270) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269854691476) (lf 1022438071222370318) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1859795) (lf 8117243010447808053262) (lf 1859795) (lf 1859795))) (node (node (lf 1482901) (lf 981883683873701940) (lf 1153025970023153712) (lf 1482901)) (node (lf 12416606359) (lf 9371927873127721943092) (lf 12416606359) (lf 12416606359)) (node (lf 16980353243) (lf 1022425977802244128) (lf 16980353243) (lf 16980353243)) (node (lf 1024123) (lf 999920073085517838) (lf 1024123) (lf 1024123))) (node (node (lf 1288063580436119566) (lf 1135024762902249558) (lf 8560262135479863541828) (lf 1288063580436119566)) (node (lf 1432213954964701230) (lf 1144034160575987790) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 66528037642341) (lf 107758783856700) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 7010456384819777716246) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3539291) (lf 8560027928508030550048) (lf 1613957)) (node (lf 12550791339) (lf 8412526040109193527340) (lf 12550791339) (lf 12550791339)) (node (lf 5033730061) (lf 9298240002412830916708) (lf 5033730061) (lf 5033730061)) (node (lf 8523735119) (lf 7231862344203410636812) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723237347941498886) (lf 94566926106668) (lf 122056797028388) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 8486484154289517969454) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976631447) (lf 1022421578950361108) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072821) (lf 8560009904213916385294) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 1144013270325116980) (lf 1153025970560024632) (lf 5972959257)) (node (lf 1107989974287171734) (lf 9298239976024551850036) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 843875) (lf 1022424878559035428) (lf 843875) (lf 843875)) (node (lf 1153060609606975708) (lf 6789122476433113088020) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1351717) (lf 125353386082400) (lf 1351717) (lf 1351717)) (node (lf 12416589985) (lf 1135039055815114830) (lf 12416589985) (lf 12416589985)) (node (lf 136905372803301) (lf 1022424880303865918) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 8560027923010472411158) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335877) (lf 3342697) (lf 1153022670414479392) (lf 335877)) (node (lf 97318390243469) (lf 1080958476085739564) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096329) (lf 1022405085738827788) (lf 7584096329) (lf 7584096329)) (node (lf 141303419347177) (lf 122055186415628) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956877) (lf 1116987274648551468) (lf 6789194543922755797030) (lf 9731956877)) (node (lf 1482931) (lf 9371981913024715604014) (lf 1482931) (lf 1482931)) (node (lf 66526963769369) (lf 124804636573718) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 792711603769704462) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 117656804573262) (lf 140750239547452) (lf 14698111123)) (node (lf 16711622825) (lf 9150548933142830039098) (lf 16711622825) (lf 16711622825)) (node (lf 128108474179749) (lf 1022438072832983078) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099734106302) (lf 1153012774004375572) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113757855876) (lf 139646433230855) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 9371972927815693402198) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 1044959921408114758) (lf 909411) (lf 909411)) (node (lf 3375413) (lf 972859988790181910) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 1153049058022850582) (lf 286731)) (node (lf 3825541159) (lf 1144040758115811430) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575395639430) (lf 9150621008329054142554) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 5903597691702104670220) (lf 1663147) (lf 1663147))) (node (node (lf 1384601) (lf 3449251) (lf 7969885240535582031904) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 9150620983040286703660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836805) (lf 1022399588314824718) (lf 14832836805) (lf 14832836805)) (node (lf 2023669) (lf 8559955861018387841038) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 1116988373152940039) (lf 855780690384879664) (lf 12013756563)) (node (lf 101716973740197) (lf 8043744285419708792884) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066907) (lf 138003608715290) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238713) (lf 8117423154432903200782) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120957017686156) (lf 139647037456462) (lf 8117540274411494113342) (lf 120957017686156)) (node (lf 1126002723126591642) (lf 9372062984415078187066) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266394278) (lf 124806918275128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227913) (lf 1153025968144105492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3424599) (lf 999903581216161818) (lf 1335443)) (node (lf 15637815465) (lf 6862972516317008347180) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1144040757645852768) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 1153003977374351372) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 3506559) (lf 7010555471708161441828) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 837765194645454894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 140752723230734) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 5903651735997144842254) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 98965106982964) (lf 1153040263674527792) (lf 14429659287)) (node (lf 16577405079) (lf 1116991671688233012) (lf 16577405079) (lf 16577405079)) (node (lf 140202699612375) (lf 1130524463487221792) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072827) (lf 140752387686414) (lf 2072827) (lf 2072827))) (node (node (lf 6509830161) (lf 1026940570734198874) (lf 140752388128836) (lf 6509830161)) (node (lf 1564847) (lf 136347495694414) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 118753900298300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211543) (lf 6493974572352735019030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3490145) (lf 999890387479085088) (lf 319495)) (node (lf 6862972516324592599178) (lf 9371756731943835041836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 565261) (lf 9372081021903331885156) (lf 565261) (lf 565261)) (node (lf 17114734831) (lf 1153012773467504652) (lf 17114734831) (lf 17114734831))) (node (node (lf 95667109314694) (lf 981879282806915079) (lf 8117423166527531106340) (lf 95667109314694)) (node (lf 11879702697) (lf 9371927869829187059758) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068439) (lf 124809469132820) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007221) (lf 7010501416418004992014) (lf 2007221) (lf 2007221))) (node (node (lf 12416393367) (lf 102263507648570) (lf 1153040264211398712) (lf 12416393367)) (node (lf 66524279119897) (lf 963872580610670650) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892579) (lf 124809469263908) (lf 1892579) (lf 1892579)) (node (lf 1720444884832141422) (lf 8117288049742616723476) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88255274414891845003001860) (lf 126452897726560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 104465954111648) (lf 981902372954128470) (lf 104465954111648) (lf 104465954111648)) (node (lf 136904835899561) (lf 1044959920871243838) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211559) (lf 1153012774138593302) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335897) (lf 3457387) (lf 972865486348320800) (lf 335897)) (node (lf 1062946280693907620) (lf 963864884700430380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586579) (lf 1022413881831981068) (lf 6107586579) (lf 6107586579)) (node (lf 1153054011731837160) (lf 1153025967607234572) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11879456909) (lf 810743599364210734) (lf 1153018272770555942) (lf 11879456909)) (node (lf 1532083) (lf 9298276001523035996206) (lf 1532083) (lf 1532083)) (node (lf 12691900407449987383320) (lf 1022435872735952918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023655) (lf 8117360104038119899150) (lf 2023655) (lf 2023655))) (node (node (lf 981886983751221386) (lf 8926265422) (lf 122059078811708) (lf 981886983751221386)) (node (lf 16711622825) (lf 9298140900131284402234) (lf 16711622825) (lf 16711622825)) (node (lf 9003074085041039229092) (lf 140754334040102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969585) (lf 999895884231999508) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 88859811084653856798556166) (lf 1035953267681312868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543875) (lf 9371981935014948159574) (lf 15369543875) (lf 15369543875)) (node (lf 811083) (lf 124809469689944) (lf 811083) (lf 811083)) (node (lf 3211577) (lf 140747555176470) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1153011674895384602) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1135039056553410672) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 9372026973210245202010) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 999877191997177868) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 3375485) (lf 8117540257918819696672) (lf 1138699)) (node (lf 97318524477583) (lf 9372026947921477763116) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564237461) (lf 1022408384407977998) (lf 14564237461) (lf 14564237461)) (node (lf 2007219) (lf 6051207674188580175886) (lf 2007219) (lf 2007219))) (node (node (lf 1243006692703223812) (lf 1144009971790233646) (lf 990888681219260464) (lf 1243006692703223812)) (node (lf 134702322458773) (lf 9150548929844295155764) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029609626) (lf 1022407286104293408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956054201) (lf 8560172033800502018062) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214780943) (lf 1026938371710943318) (lf 999920076306743358) (lf 2214780943)) (node (lf 68723570860077) (lf 1035945568885194830) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 1022438074040942648) (lf 1908841) (lf 1908841)) (node (lf 3195149) (lf 999917874464882708) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3277145) (lf 140752387784730) (lf 1089541)) (node (lf 3154485291) (lf 9150368781461153497132) (lf 3154485291) (lf 3154485291)) (node (lf 647243) (lf 1135043453861691488) (lf 647243) (lf 647243)) (node (lf 1957999) (lf 720652910220017676) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 139646903238663) (lf 828752495416639524) (lf 9887652990688889487364)) (node (lf 26941189365777) (lf 95663954706478) (lf 26941189365777) (lf 26941189365777)) (node (lf 122610110882003) (lf 1022405086275698708) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 6051252710184853962766) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 1035926877187244039) (lf 1153049059767681072) (lf 1677910037)) (node (lf 12819161239) (lf 8855464075059188760628) (lf 12819161239) (lf 12819161239)) (node (lf 17047478490) (lf 140752723378208) (lf 17047478490) (lf 17047478490)) (node (lf 2072701) (lf 7010438369321756573716) (lf 2072701) (lf 2072701))) (node (node (lf 2617548835) (lf 1080983766396960858) (lf 1153049061244076102) (lf 2617548835)) (node (lf 17114325179) (lf 1080989262411497550) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404901) (lf 14898978876) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522847) (lf 7231844335302459260950) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1368199) (lf 3424613) (lf 7010555469509138186272) (lf 1368199)) (node (lf 26941055082509) (lf 837764095133827116) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 9298276032309361573990) (lf 5302181903) (lf 5302181903)) (node (lf 17114718383) (lf 8117360102938608271372) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 94567060471852) (lf 1153029267752779812) (lf 3288473615)) (node (lf 11879686289) (lf 1135002771931267118) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 140754333892628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1153011674090078222) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877013) (lf 1080966174076698682) (lf 1044957171689521208) (lf 14563877013)) (node (lf 1405189058262794264) (lf 1035930175722340410) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 57731139018789) (lf 1022413883576811558) (lf 57731139018789) (lf 57731139018789)) (node (lf 14093884496544902529086) (lf 6493992585651732906004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125905692565667) (lf 131950455947360) (lf 125905692565667) (lf 125905692565667)) (node (lf 140749837828256) (lf 9150566962934502342742) (lf 140749837828256) (lf 140749837828256)) (node (lf 9150666052579048063144) (lf 124809469526084) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440941) (lf 1153018271696814102) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1106053) (lf 3408241) (lf 140748226265120) (lf 1106053)) (node (lf 1062946280693858444) (lf 8855419034664868462636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728659) (lf 1022424876948422668) (lf 1728659) (lf 1728659)) (node (lf 1153054011731804336) (lf 1153029266142167052) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1543675923) (lf 95666571952174) (lf 140748628918310) (lf 1543675923)) (node (lf 12550824083) (lf 8043618184630142189620) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 1044959918186889238) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 828740400788733966) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094669) (lf 126450682937349) (lf 122060286918716) (lf 10403094669)) (node (lf 33539064487963) (lf 1080966172667281466) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892455) (lf 96765278126128) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 8117396136133673811988) (lf 17249050865) (lf 17249050865))) (node (node (lf 11342766243) (lf 1117018060839911524) (lf 11342766243) (lf 11342766243)) (node (lf 56630687948871) (lf 9372062999808240975958) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 140754334449752) (lf 1941731) (lf 1941731)) (node (lf 3326265) (lf 999903580947726358) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1153018271965249562) (lf 1597573)) (node (lf 11342766245) (lf 1144046255808168048) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 1035953265466703968) (lf 7047028805) (lf 7047028805)) (node (lf 893029) (lf 6051198665889813790732) (lf 893029) (lf 893029))) (node (node (lf 9597722763) (lf 3473789) (lf 1153042461624074272) (lf 9597722763)) (node (lf 105015105904807) (lf 6862999539014284247086) (lf 105015105904807) (lf 105015105904807)) (node (lf 16443482261) (lf 124804099702798) (lf 16443482261) (lf 16443482261)) (node (lf 2023603) (lf 675618013457858574) (lf 2023603) (lf 2023603))) (node (node (lf 1220755) (lf 98965106835508) (lf 7969849220534656024624) (lf 1220755)) (node (lf 9002839869819446395028) (lf 8486484157588052852788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321755) (lf 87967574491168) (lf 6510321755) (lf 6510321755)) (node (lf 9445854497302812229816) (lf 1153030365788028942) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228079639) (lf 1080981567239487574) (lf 140752388079678) (lf 4228079639)) (node (lf 4228341807) (lf 119853210615886) (lf 4228341807) (lf 4228341807)) (node (lf 57731273498665) (lf 140752723574840) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162383) (lf 1044957169273602068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3391835) (lf 6789140497428692369440) (lf 565253)) (node (lf 11611234467) (lf 810742496161595436) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 9150621013826612281444) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 8560009903114404757516) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 810742494416699399) (lf 1153022670682914852) (lf 774698310208405636)) (node (lf 62125695672361) (lf 8043744282121173909550) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 1022413882368851988) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114405) (lf 7010483402019495477262) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797333) (lf 1116991671687872519) (lf 1044936275599523896) (lf 2214797333)) (node (lf 855785096216887446) (lf 9150620987438333214772) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510321697) (lf 1022418281489170468) (lf 6510321697) (lf 6510321697)) (node (lf 14020088513050138345532) (lf 8559982885914686996500) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11476983971) (lf 1144034161180262490) (lf 1044957174105440348) (lf 11476983971)) (node (lf 17248542905) (lf 1080990361923141710) (lf 17248542905) (lf 17248542905)) (node (lf 132506789404873) (lf 127558583386172) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277089) (lf 1153009475603660822) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204807) (lf 3424615) (lf 828750296393383968) (lf 204807)) (node (lf 90673421238059478307651620) (lf 9371783753541599313964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7584096335) (lf 9372081032898448162936) (lf 7584096335) (lf 7584096335)) (node (lf 13577312605488510992432) (lf 7231952416195958210572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 139277) (lf 1080958477495304236) (lf 8560280132286187012132) (lf 139277)) (node (lf 16174686353) (lf 9371972905825460846638) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 1022408384944848918) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 7969741115451901263886) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822190145161576596) (lf 1135009369605242938) (lf 972881979022753852) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 1144016568389845050) (lf 16711622837) (lf 16711622837)) (node (lf 130307766132933) (lf 1022421580158320678) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358756543) (lf 8117306064141126238228) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6641602578041397330052) (lf 138547391594592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 1117010363385905238) (lf 14161584323) (lf 14161584323)) (node (lf 9150666052578913616040) (lf 1022435875957178438) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211569) (lf 1153022669743390742) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3359091) (lf 8560145022098342395936) (lf 1646727)) (node (lf 34637904994319) (lf 1080958476085887020) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 1022438071088152588) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 140752387670028) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 95666437881902) (lf 1153030367398641702) (lf 1812127763)) (node (lf 33538661834773) (lf 9297996781644673400884) (lf 33538661834773) (lf 33538661834773)) (node (lf 1117012018962432152) (lf 1022408385213284378) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496542763149099064) (lf 8560117990604973473806) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14832378005) (lf 131950455947342) (lf 1044956066809086012) (lf 14832378005)) (node (lf 94905178115550791936065562) (lf 8855464078357723643962) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 131407277777095) (lf 1022435874480783408) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195139) (lf 972858889278554132) (lf 3195139) (lf 3195139))) (node (node (lf 11745419427) (lf 1135032459483644004) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 1080983764853325914) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 140752723869788) (lf 1958115) (lf 1958115)) (node (lf 3473723) (lf 1153029266813255702) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p37905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217e447885ea4ab18142fa826e87131814300838890d721ac2f9525390fa21ba928c6050c020ea41c4524f85b209ba3a7c7290e9d493641e924b914e225a3eec87d0fb94926372924786ca1c82922c35700ea490e3f9924190ea1e4291fc2f30d5a04341a1523d87b6102214cc0570b020a641034323808e029405f4319808a087c0dc81e2820f0c6434b8322820b041c08286ac80cf01ac033809b016d48ee1748388a4731bc409951c585ce0d0a25ec6ef238912de25b84bd0d59423e2108415211d05560218155012948de2a785890c2148d60dc81e103be1b3418e523383720782918c31d06321b0c366822b0bb548be367831c870b01641c2522d872e47c2915c057047a08fc10352298a9a15441f95225a44a1844399816ea44f088410f826ea127108c20d908aa107420c84984132115420e20c841f21050e161f08406853f0a7c1c281bf049d489639a82410c21488e0ae8431243d40ee10682132075488691090510416411a910c211042e40ea90fc0570446025290ec21906a100060078001042a072a90dc5110c21486644a87dea42f01642158094a42b0efc1dd905ca4273d543af8f50a423153c39886e70d59483e1df83c920ad1f0e44a87c2a41b0ef41e590fa9037224c40d520b8e621b7c90352098e4e1fe440087890f0e225c42285050a0e19f42f18740a40f195c1d98766a4070e7c06281a686e31cbc31786c50e890dbe1b78371012947e637184f709a547de45387f8a3df0bc41b081f7068147a63c288a8a38f471c28d51d7a2ba113c73251d58e6a47a28e8c5450d7618848ea51cd8a9a15b2628c6f10d5930f60938188981b1ca4323843b0e9e1a0c28147fb86d60c721bbc37718a21fec62a4b878a5a1d1a3fdc7fb18a62206296888095c3058c1c048818d7a1cbc3ba87468ff71ca44408b8707462b843c4889723ee22a43c287fb23de19fc35786b90d6e2cf461e8c0d0a4a4732606c1271819473639f85e506f130361cb8a8d03ba0dac1914ae187461ca445291cc91031ca48e892031102225c3c488a50eaa19241da8ae091031ca49038729110247e40b092090cf619f43a988a902da1e14606883f0a09220639a838f0c1e090454691d70a3a14844408c0ca4131ca40b091f90e7217842f18755115205b43c28c0d107e141a903c2e9167a1ae48f7c52523dd481635c86252409480e39491f5048e09045708a8d0c9218943aa88a50f12225c90182e9167a1ae4902c3990e75480e39a838b23f2475a900c2ef071147e629091f8a3a31cd48e851fb8e5248028f8c72923f61e2444b91f10ff61e1445492018ea61d5433d85e10e7547c61bd867f23e147fe45491fd91361fea8fdc7290ff222941bd86850ea547de39491cda39a1d528f2c2e506f1473e296874286ef473c62983770d6630f431786af17d31cbc296874a86ef473c629872f18aa0ddc5c38be923a30e741d28ae105de091c1c44be986ee2e1c8e78c530e5e2fa459e82e90d9247442fe8389071e47948fc51d1a39e314c397874b0e8a47442958c0c97d3315436987290ea622bc3c387b5114a1e24444884b06ee2e1c8e78c530e5e2fa437d834b07520bbc1c5838902c217f48fb81ab07a647448fcc16d181947de39785430a3a06943a581290d1e0d0a5f4c8a50f12214c39784df09c22fa436384710a5a1d2c25186130c5e18cc1f38c3d151a15148eac1c90ab90dde62a86d30e520e8c3a988a90f0a1fec8e78c530e5e0ddc8fb816106fa0dec11c82e5151a2cf431986c90e9614748ea51f798aa1b4c39483a30ea622a43c287fb239e314c8fb902706fa08ec1d78ae0a3ef1cbc0b18c0d0a561b1c3a585fb110311cc28c437798aa1b4c39483a30ea622a43c28881239e314c39791f702c20ddc0b18c0d0a561b1c3a585fb0c5e146461e846b0a8a1a328fbcc550da61ca41d1875311521e143fd91cf18a61cbc8fc91d523ee2cf41c98a8d0c66474a8eac8a90f0a20fc29591d5181947de364872f18aa1ca43a58633151a08e48fb8380a3f33154369872907461d4c45487850ff6473c629872f0a3a1b1c3a58633151a08e48f18381167a47de171812706b60c728e7c525239d47c61be85e50e75473e62a86d30e5247c444b8789114a473a8fac2ef23e71cd41c451f18d62315439491ef8c461ce28f6c42f0bb947ae394883d107e1e243c2889711521ce42f0874ea3d309041c651e782c608ec282868b0701479662a86d30e520e743a988a90f0a20fc28f84390a0e058c5c383ab18aa1ca4369839d0ea622a43c2883f0872141c0b18b870e6a058457091e5151a0904177838ea3a330a417783a923a14796394875311521e1441f84390c4e47843438502a3a31cd48e88388a3c71b4c394823905ca0e4c1d183790ff61e144548752a3c31ca432482370ea2477e2f988a910d7226c43551dd8d62188c39d51db8e56058c1be51d9914e22928e8c5fd0e6a474428e852123a6314a8e8c735071605841208a8d0e56474462991d7112e1e2441e91d4a3af189439c86af0d721ac459e8c5106d6049c18e51d18e6a0e2c0b0872b23a2475621c8506a3a71b1c3a551d1848e2b8441f8785115247443b68c54a3a319243a786d30eea31428e7c74f239b191c5df51cb8a321aac1c751c98a32471e23f8481006947162a78655040a16522ebc6eb0ed517562ea80930bad) (ReplayFast.packedGroup 6 0x4c4c98e87d700ee4ccc023856d0d724ab4312932112062554500823726630e8499b5321a5da1f5c03b933326264ab40e4931d264223c448b83a326614c86976931d26420e7c1d28962a64301140e490d4a55b01040229321267522669568898a64301dc990839f26714c4e3eb807726664c4a99dd32d11714ce60208045265a230a999c041008a4cb496e891b0732230a989c39d00ee011c2b693330c4a4c4c4778931123608dc35b83b1128e4cde32487518e4e1d4299ac14124894c4e1b29312a66701040229333265a22f2999c39d264301dc0208045265a1ae439380470ada22e446188d923ca18743c4407780ee021400e8087003e4c82998c04521a94cbe35b861d0e771c9c39d53218dca0d9417783a926220d0c93c82070b7a1934391858d0986101a98ec6df0c9d1fae3f587d990fa1f62989c043008a4c368658f87060e4502983c3f71bc51cf6393873ca3cb08ec8f252b78b7a1b84986428985660a22925c1c92195457623685048ea31cec9258750a14f429c8b2482590fa2092853c55722b91fe6286816e8f131e243fc47d7a62616f45058597008e15b44fe8043008a1f5c328932511d20b4c9058a29214e4c8432086d90e5218842a286bb0ab6214c45387f910ba0ebc2be81e9055208d4123895f05ca0e4c95b50a7808601140e493208faf1f5c85393291281429e1b286e51226021403b93130b7a0074103931d0b2e011c2b689fd0a8a1aec853834105c60bbc4af872d04764c1c47486210726156c42988a70ff20e7c1bc50a792260204020801900ee01141e083a912be09dc06488e90726429c856827d1d994cb616c8276a65711cc255530f8082011498747d78fae0b4c1d783d4a653010c022931ea64f0c2c42cc85910fa1faa992c041008a0b3411e82708faf010c0228913263a4c84023856d13fa4c4c2cb836507ae1aec2a282b305b223a431082370ab6215c44787d704be0e4c1e983a912bd4c8e42b888f0fad4c760218045263a4c864a0931f86d6041a98ec0470ada27f40e4930711d14c6e3028674a63307246a153178aae383298ac20b1ad54bc69788074a6271b04984531186ca0ea41a0530f848209d2327c64f0ecd4c36326858ea61711cc29484aaa60f0b64983530986ca1b9438e456d8a9a15b2983c041008a09da982c2ef068115b635f85c70ad94c0e43e8858a60319042bd478f910e1e3c03a52cf88d24b3c03a52ff90ae223c44e52fd829e025214ac295040d1eb644987aca4331ccc3989218a4df148493752fb88ae12c44b347918f2201d297cc8330f4722543d152198a6237923cbc79724320b2297bc39514ad4bd652792f3872a297a978d2e10f1920d641a888725df1ef40d852ed9c161ccc3988536a5d714c470552e980aa015c1a452e78d76220e44788830d194b9644388348f3f224c3cf52e386ca1c7a970c8950f2d4b7e0ad80f101294b761cb839511794b6e1b2871ca5b305f413952d79a2a064467c49b1936226bc04a52d59386271c04a52d380ea07343e1878c8f231e4408b88750f4d490603a9241106d4b3e967878ea5a320d4967c887104d0b6e16d80948f8b221c3e24a039402280c04a52cd82ba0252965c2df05ba0252964c239072e0df2963c2cd258b194415652c38e5e14b48e952c186fa4afc28544ad86920d04084814f02651296252869509594afe401880d108d4af639886e70ca61d9a8e7c72f0d8e473a417c88f105d4aee4068802a5730b2c154525385960ab2430c87d10c122962f992530ffd1d4645287f90e521d443428378a56f0e8c1bc52b5a3ee225a959c65f05660aa2958c46d0a054abe39681630a0d4a3e3b6928ea55b226c4264b09965e116c58452ab8db219043a752a98c0e1a9c28c52a787ee15ea933c84f24cd480639a8247240149ae07580caa39718ac3bb8744a39313341a44755874a1924394884f0ea90e3e217809485ef1cd48e4838f23960bd417b926aa54b490403a51c98e6a183c125824d23914a8e3de87f1910e1fc2950c22b0bb94a7e0628f2e907320e43fac8490fe94a7631d874ea537194433a486f90de17ca3b2c64f0ec94a6632882a8a4d31cd435582f505ee49a428d47858f0a226292ec72b0872188c92e47898f12225c39d438d8e6a091c1d5838ca52f091c308483d8e56213c41e9266a52b1a5c35584a6907b20f43a787890cf6225c39c5293914e20f2933c72b0a0e14142f59266a5231ca43aa528f8e6a2e1e3638b86a51b191c3aa528b87524a2639a82ef07154a1e0628f10909f1c9c45288a90f121e1444b883f250d1e1e3c3884ea48701d49218358a50f141c28285e30cfa1ce2942c73507194a0e36384a6a4fb189493e874e89b711d423b803489ab136c34e84d4a5031ca439c925724ff1ca436c86410ea149f692b873ea4f7089410f856ea4f3153c2a98206a4ef477c3a748698f1221a42f952758be6225c4538868908b1e1c42252738e6a0e3a938c6230a4649be39491e90e72303644b8789107a229460651e98876191c394867b0cfa1d3c8f48502a4db226c41f526b887e49a621e8034a3d347a441f485f90be22aa933c6830e9d49962a885530069498e36d874ea4030eac90052618cbe226444d8876a4bf10e4394925d91521e1441f88a50f12225c29187390cfa140a92dc63b24b31ca43a85257a4962292928c2ef24a1)) (q (ReplayFast.packedGroup 6 0xeac9c053c9a3d6140c2f185eb0e72495c3a753c7909a212c3c291d9278b1ce42f0874ea787476428193c18bd61d3a9dfc47309454ef692b873aa77706f40ef53b982da0bda9dbc3db080d4ed60c884b4a767194c3738429086216329d8c6530dce16542c682250bbd4ebe23884a2a75b06447fd53ab87664af29d4d09508ae3b229d3c8a10e714e960849238a74749b4281538b8d964e2a3a1c62f0d8a1d0a9d0c82b11114e7e84d909509623efa9cec16107154e6e17e855a8d1b211434653758c5e4dd29ccc0a701914e5e36084fb0e3d4e563c2888aa72708c42ec53918d66166c37c538f8fca1e329c1d3830a0d200e1d1880306f94e3605380cea71717d48e65389a14a426c37a9066a70f1e343f282c6a70b077418d5383a49a1d029c0c24723e54dfe0cc8542a6fb1b0c18e537b82564de63d68782a6ef1b2c8e653758d8a47329b9c0a724d54dc605380caa6df0b441678094a6db147c21c886ea6d711cc28953698a3e4cb29b3c2e507014d9629293638c461ce29b0d24d0e794d7e358935d8c46148c9a1935ba49a1ce29aac4bb09fd4d0e2368523265b10e4281531d9d9206647565313844e079a988c22f0bb14c0616b82d501294b2621c8506a5831e343f282c8a563188c2929280a54f138437b527d84760e0292fc22f0bb948d607580cca42b0f6c205520f8b361bda8f3c1452489479639692c0a38f1c9c93e515d873e479a570c05326a9229e1799312895b4ba4256489b8e66471a44ac0452469224e36e92a6911f185c92f488d8e5a2b82443c547268519163948644910b1ccc98e487f8e5a479243ec547260121ee316932c852b015c14a487585de4c42439c72922b921c639692c890df1cac958485d8796483a42ac3bd242915662a285588af7151c2bd41cd807a07320e7c03d039d072e01e81ca87d700fc1f540b7807202da095c04d0255046601d8118818f012c06341ef809e07ba0f8c04f03e107b602781ec83eb013c0fa411b8076046a0e8c03d03a107ce02781f2822f00ec08b43fb80a20fea1fec05107f90fe602883f887ff01441ff47538e521d4a2bec5470af9214644d8854907f229c41f482b914e2172414c8a71055005e43a8016902b21d440a47c790ea1f1a3cdc8750f351f8e43a87e2903f21d44144781910e1e02409c88710251f4644387d08f63221c3d847a5910e1e92406c887103d1f6e40687da8f6f20343db47b590a21ed2436c87d10dd219e43e887a90af223c44647e9911e1fa240cc88f10ad202e405881890cb202c433483b901620ea411c80b104521264248864900f212440347e590921f923e9c8490fa51f2642487c88eff22543bf4811912a20423bec8930ef9202644988088f9b224c3e6468d910a1a3241fc87f0d1917ce43985f28f2b21c42f9479390da17ca03ac79500e91e363c980748f171e3403a47838f1601d200bc783002d1e063c080168eff1dfc00b480390062034458925886fb0e8c0b1837b0d161ca41be85f10d0a17b492c88a9113620fc285528d8e524a321bcc72d06f10e06396838086f71cb41bd437f8e5a0dfa39cc7270e711d0639387408e7f1c9c39f51dd8e4e4772283c72b0a0d142e395850a8a071cac28145058e561412284c72b0a11156e2a2855a8abb15142ae534180b24d0299ec05326794c7e2a8931e8c9f1cc4327526b80a649aa963c23d258d472e39791ca8ecb1cc43b2523980aa48e214cc2210531474e39791d2970f1cbc5c3527b8a9a49ea91ec05924794d663239262a4771cd491d5233843e48ca14fc0ad053d481e3989206840f015c103440b80b2102a207c059081d102602c8408880f0164203440d80b210323b4c7310ed11d9e39887668ed71cc43b545d78e62175a0f0c04503c1145e39985168a2b1ccc28a43918e6a0e4228dc7330a35144e39985128a331ccc28c47478e5e1d1a0e2c55303890f962a883e4819f014c06745958a9e1652099c0550265033602980cc8193014c06440cb80a6032a05fc041017d15be2a6856e8ae715342b945938a9e164a2c8c54f0b21163e2a7858e8b1b153c2c641df808a077a0f3c04503cd078e02281e283cb01140f243f3808e0fca1c5c7350715481639392048ae315342b845758a9a15d23a5c72f0e951d2639787488e8b1cbc3a247438e5e1d0a3abc7270ead4ab602292ac8adb18a42b653258c5a4c92954c733255149e602b9278a453011c914520b8ee2482a9abc25904aa392a3bec77d002d4d5606480a926a702ac3085019a032414c0c98ee4a6a33cc40c99038a69f102c2a883e30d594d363568113268d4d2e304824d04961ab423dc47b08fa00d29a4d0770a8245ea9a3c6090c0e02c49325345831e062405080bea68719042be534187c2102299fc6930d361c6a99ec0ab01954cee029805705554ade2a78205256d4ce631081c904bd1d5e39587291839191632286d90ead4cde36084fd0e3d4cce37186c109e61c7a572c6490c822b92392c47109511c8e391868f0e494c7e214842d07c94c7636084730d594c4e974802f0212081c1a452eda08a3d441839062a55b01f401281e29f273a3422b8f92a3173c4422b918a8faf1b0427d871a8f131c9c3c4407780ee0b4c1b283af07a101de0218045263e4bb43eb8077008e15b49999313263a4ab447789311236251c30e86b7264308ec99852ada5da) (q (ReplayFast.packedGroup 6 0x53fe38c8707065a163aa7ec10d02161ab2a7dc245040253e632a82a8a9d353a43c154ab82a252aaa7bc0f7023153d617a824b24e553ce08c835129e31fd43d454ef805600cc1f980bf0d9653b60eb94eb8c6215baa74c7cd03da539e13c80c8a9cb00e406f8782a9c715fc20454e18b061304205483f81b600e402680f70f2111362a0807300de01aca6f81b10f761ef43d1881125ca046c08b844d09de1ad400980fd01f61b5c41f83eb10a6156aa6fc07300de01ac41a84e8a9bb1c6421885db0aea1c64a6486290bb5536e028804d20015366329876a8fcb1e343f282c4a5a715048de47c1809e00f40db92d303de1f343e087830b520732a6bc5dd29ab023c27f54d3811213fa206c42b08195346347869d094d533e40587aaa99b056c27f54cb8cba470a969c03d0b46166496954c98e321772930c61724c1531e20c878ea98b1bbc32a82050b1d0d1e2fd860f04dd0cfe1a3869f067d530e11884310e32177aa60c14301ee12c409554bf86aa166c0e754bd89fe1b0437086aca977121424a86aca8ff039ca3f54b98ace0fcaa5bc10f0d5952d607b8116a9671c0c2ed86ed09fd0c5e0de81e2820b08ac0178105062e52c62b281e2a95f159c2ef479d80e201b403981cb0f921ea43ce94ad8232003405b549f80e201b40078011293d52ae2618132a927524c0e554a98b06176aa53c32f064e1ab2a52c3350d59528e3e294a18f3202daa4fc0b728ae045aa4ec0f9022d526e2668406a9331e8c08b54978ac60fcaa4ac1f10f9a1f02a49c7c90f51031e04c80c6a923027c07380caa91f1aa434d8344a91b4964a45d1ff06f1522611381e2a4c3498439c54878d9e049c18e8321290b08a40f054838dca0d02a07c521281d52060db81cf03e215542bb85da871f011c1c752cf8842150407192cea8ff027c05f4f599ed63d6412b8e22a8fb215c37c547b8dae13842595479a5fe1562a3bc68506f151d607180d91d7551ce6ef8d650af237ca2dac78d109216d2a38c5e10e7151be36c927f10be21f290ac427242951b642b88aaa8d706dc0e5546984ce0782a33ccd306123542940c6b7250106a60d4850d2515519639a82ef18a1518e92b873ea8c303a4066545f82321e8c3d741a9835214daa2ec64924b14f9e0ce8ebe835306a428693e6a8b70bbc1a15459842e4a920d4c1a917472ffc22d8ba2a7cf0bbc9f354578f361e9aa2acb2d1842072453f54538da61d4aa28d34b23e5513e1028348a89b0424099544b8d0617ac2814a1186be2842a24c8af1142511e94887530bc2511633d8738a8871bac1db8766a8830bbc356543f8da65082a1ec6cf0d594b264238845257622bc964543b85de0ea48f9543983921aec2ad539d8be20e02421c3a910854df61d28752a5930e8c94887530bda1a141c04a15874a28528edc35b188b0b9c9174aeb8d0a4962574c39510fd2856324929094230b9c9be47098e1216320d4c501035214da421c36507a506a60d48ae927391ede375920683532ba462286eb0e6214041d89207257a1d9c2fa86370bfe28440b1825b035211c4299425b8a3a4b220d4c843108e1edc95d81a90d8e096c3564a11a39e2e22146c6d51105096e34b8744835320943ee872b142a28445758c53178e0e7c11d8547087603140d491db10da096c146542985e2081a574cc4515d21dc4a1b81630a3a4b2442288a1285250ae1ad82e7284950a6a159362a8470e7c11d888c95d3311437583b10ece17fc90387310a0214742998471286a50e435686af0d9e50dc0b18ae925920e7c11d884728524aec9c6888d28460b94a135429908a2284a1454398a021bac2999435240e1474171943702c62ba4964839f0476211c95d888ca86f4ffc5bb543586ca4ccaa14d0310e7a0e7ca14543385ce0d7c18d5431847a09ca901c23d055906a61cf823b02c610ec32580c524061164a0481a9051e038c20a820d059204e49c7542f82c60dfaa14cab1072a2a9aa11cb7715a62eb4596839f018a0e547814c45988a0e249cec76d284630ca622c38905de1bac1db92e90e6214743b88c452852225c949939d259150b60e4830a988b0bbc35786b90d621adc5a28c4506b6153418e848b0d5950a639c862523e61824120824b049a50a446f84db0d961ab21c4c3b705de1bac1c4542b8d721ac45a252e38d824b8aa14c61d0c4a2a1aa13c45b160d5096093922ea847116c5e353858d9a4e12a10c73924ae1d4aa0fc6cd23992f2622d8bc88bdf17bc28154118d721894a08541d813e00d29f1c65727c5506e3128738a8170eaca0554198c922ae2a0bd1eb24cd50561749272a82707742b7541187321d02a07c84f0ea550360b183810be24abaa05c24724755026062864b0519201640287a50231501e41f889695d32b4c57486b108724d9492692aea80b0f6c2545403836a0252a00c6b126c94ffe22d8b588ff71b0c3fd53fd8c1e09ca1c4c3890ecd4fee2fd91d2a7f31b3c09384a6a7ef109c1f953f5894e129436583f2a7e711c425353f1a49a141a9f7c3c323e54fb612591f2a7d70ba418e53e98dd21daa9f3c3ad07154f961e1876aa7c70ecc3b553e18f461e2a9efc6310ae94f7611c839306fd4f6e11c82e506fd4f66319874aa7af09048f948999132150a9eac6d30d624f229e9c61d0d6e1ce29e8c0a9019d4f3e120923aa79b092c12684daa797) (ReplayFast.packedGroup 6 0x3e41838118abf7023c04885870bb957e62158587268152be21794aeabef159418c55f582a212fc09955f3809e57c63c687f506a157be02784190af21e343e981f0abdb03e497cc143022e4be427455eb898e043409955e9876214e2af3c20b036e073aaf2c231045215baaf1c47109e61b0425453b7884e4edaaf0c2972bbf081c01580c8abbb00fc20e92a4abb732f42bc8ccaabb312c467b55d7a44e0a541a155d58cba55f2ae9c54118f557460539264ab9f150468555c98c1257221afc35f2b0d573602a8057291d568ead18d3f1b1e0c2466055cb8eea1d12ae4c275291209caae3c5792a09571665b95c3828634a25f4c6330d262fa2ae0c17b030233eaadfc30502820462adec54d0a9e56ee59a8b390b422cdaadcc7ef06a14c56211841b1bb534ee69d93151aa156de184946aab6b19b42ea55b3828e04fc66655b18c1256b435386a90a9a1a4c02b831924ca0c741968112ab5f1e9c08b559581ce5652ad6c045008209d2ad2c6090d5215342a9869304e609bc4fc95a4ab574a9437a87f306b156a606d95a7813602daa44c54d0aa65222ad2c31d03c5562e2a6854f0dea562a5a2cb45167d568ead18cc5060632eaad1c305060e350aad0c5411b6134ee10b82111a75567e01f803d1a8d566eacd878aab3b1e3c3c58799295b1e8ca56559b8f46046aaccc3132b0d565e2a08df2ab2b027c06455758cba55d26abcd571b0e08346b54d57843608446ab5577885255daac9cd311bdf15046f755918a823332659cccb096232caac7c27d1959563632e8d80ab172cfc59c8b458b322d12ac4cb370b362cf2ac3c54d0aa6557aac2cd970dea37b2ac1d583183e169c61455838b36168461047e7a3ee1f9aac0cd91089e31c2abfc5571a491ece40a87b299db01440268cecaafb03849604df59c1a37d437a8d9eaaf7150429f8decaaf315342a9822b03c555de2a785510976102aabac27d0fc955ce97080b6aae337d42a08d3693f3010c4fc556f8b3255b66a88cd3060e36724e6c54d0a9e01fc03e85d8938b15342a789c5139a16644ea556ba71e0b0aab4c3190551559e2e8866eaacb1f343c153078d361a9c2a7805500b2273c26e8995260e25c2aafc22903c553fe68e8d17060e32daa09cde31bde12c467952418442081a4fcc1030142499249fc6c50e9520e60b581670069162e31d86d324b113ae366941280c701340318eac89a3490427444c986ae20e427541258bea17f4156406380a2013c78f8ee50992161c2c4858b13f2018c38d94ff0e39018e6578cb1009e3b940288f1f0992162c4fc8587024a13440318f25066a07f4a5d91cd0ae618c4aad406389a215540278ee5065a3c040288f1f0992161c798857700be018c03086f50b6621943fb835689a304940278ee5065a3c040288f1f0992161c79883191dae134479286f5127e52961818f0a89a3013c772812506323b5c6578cb100a23c7c264858b13f2161c79883350d5a52ec24384d093f3014478f804f1dca13242c38f310b1604946588caf0d2e1b2c19683191e023b5ca528f2529761264268cf1909a23a42264c125009e3b940288f1f00aa32c4657833d066a0cb478089f9098613249998f250d960c64aaf8ed7294a3cc24fccf01009e3b940288f1f242a3c644fc86c10d960c6476b955f1e6252942ab8f25126612641f1555f844a557a4fcc0511e3e4854780804f1dca32c49a78093085210ac9cb8f2513f2558e18c955b2ac318c48e649f99e623c6476b857313f1557e21585daa94b1b2c36089f90dea3c6449f84a107c70c1c7484125809e3b946578cb100a23c7c36794a50d9e013c77280511e3e32c465781252ac2053c0a883e31e023c942c386f51e61049617c800700be5584092955f1d2220cc3d18118aac31b3c0278ee5196232bc19b833d065a48fc099555f80be018c0a681511d923c942a084ee93f31bd42ab89f889a30c1c2ab89328993132426886aca94b132426894a487c7024420583e3067a5292aaed2392949556e0dc81deaab30a14874547b88da51ea9f6c2ef0dde0d0a17ac2f527d9555e2ba822b239954563599514aa931b7caa447098dc21c243564e679cce431c12b9118aaab03a49cc52698d5649a244dc60f0496093444d5509aa122222aa9c54f0dda50f6238943ca6c31b6c2368678a6874d0c2919360aaa34ef43a746798a424f2233bc6790bea19da449c5471125553e35e91caaa9b068c75e554b829a04ca926d24d0a1155261d695478ee21d9aaa2c739272a1bdaaa1c6eb28811f0610b87c0aa8314bc3b5482b9056225a934c51b087e49a2977c78f25dd54fe3729440aa7b169c37b553b8606156aa9cc7790b7a4c22a20c735288154de45588570ded54d61038340aa67037416180b725c21f7a9d0c6f7274215eaa98d2590bda0de2a97c6f910ae21e2a96c5b70c9a19baa95c22b03cd54a621783f2aa4f1cc4375952585ce1ab2a91c23906f154862cb951f8566197aa8ec6ef0d59546e21e83f2aa1b5434456551983ba18c4137547da8fa22aa428c5a70ab6214437c551788e213faa8ac5a70ab12146428888a911f18ec447874eaa270bb408e831caa2311cc29493f8aa1f049c083550d90ce197aa85c6e506be4712a84d1d90e9d541e35c83950e75504e3189412aa0b0ddc614550382160434381c70d0e061ab2a80c28503d9)))) (q (q (ReplayFast.packedGroup 6 0x4b40148181222e02fc17685830e1b112c88845838052008c00d802f00620fcc26d85550d96157c2c14585820a03d406896088b0742b40828d751af2094413781cd0b0a06dc874412d9ed652a472885830e1a44540a1949701ea04140189231025a590c3c884172c4d525e08280f50822037c3c8412d895e394407a8f6b0b061c3488a8143022e1e843d692312c3e04b40958fd0a46303d40a181170f4e52a4082803101a25774a4b91108e1b52a408280f50046006c218870d092a4444a818fd1026e48c404a84ff01a21e44209911309764462918c137020a056c91890552226104c41f5503886252a408280f50046006c0a8809501a2540c3c884132226130c27f5503803610c40118151012a04fcaa990548b073dac6ba8d790b0604dc0a181411fa2445488395032c7e53f22c1ce510b060344b21c0d31dce58e601480ca8b0703d47b594a9020a00a4011801b005e00c46ba8d790f221044b1c84172226136c2c1965cac733944b219114a98310442aa83e907e644422c1c583081152a602696391fa1526e3d487f506b109de218966084db09b42fe827685db3dac1768fd12ca258e4a4d90552982041407a94a90f224444b2fc0df08963944b2cc181222d59466ba8d790286050488a91072a065944b1fc4c52cb158e60188051009e444c87481310856161c20554a985da3f44a4d9055029a53047b5810501ea008c6ba8d7929520e3c88980d100a21e42a4dd49b29823dac071813f020a03d40148791009635daa4dcf6b05da3f4409f94c1020a03d4018808d01a21e44028911329364462b0ac4bf223153061768fd1006235d46bc84112982444ca549111083a113688a84c3080d0bb66ba8d79089a444ca5491110836113488982ed246310ac1b6c0312c2a4462176cd791aea113488994a91ed604dc0268129020a03d4014801b005e0db42b082ed03be48c4b1c921702be1e44b1f8181094958fe728827301a608f40648ee6ac7304dc026810501ea58c60688790a46304dc026810501ea48c43c85553811258c2918c01b01a2485c0ac80e320a90bb61b685651ed611348898137009a00ec082802900360be417681dd29ee0c743d392a501a2485c05f81591ca2036c82a436d889a444c2158f6b026e0134094803b020a00bc0f182f905da53dc3d087a70f9a4a94068836d24620c742bb85870d2a43a408981f3018658e21b6c01b01a2485c01781e3085600c46ba8d7906da176c2c1831508fa101aa54c42b0052008c00d802f0ace136c0f182ed0d9e48bc3568705295152e621794b8889b1134a60c41708264454a609110889b3dac09b804d0076041422691150862530488883d92c7e01d440595530aaa0faaaa9c02f2aa6078ab1fc0290046006c068809502b6415406a8d76aaa73dac226911505da10c40148023003600bc6ba8d7909b61b3c381831d2cb2554c2ed54c1886200a4011801b005e35d46bc856709b6078c17694bb0e061ece37785da889b04dc07a802f29821ebc3d1844d2222159c0f182f902311136a6087af0f4604dc3d994f70aaa0be40f14105ac7e441c10e911b042a42b410790e9089a3f446ba8d792cbe040c082901b0672067c8875663833a3b9a3d9c3d929821ecc1f5566182b65802b2fd63f2cbe0bb4917565f8046006c017802909b658fc883821d22360854856820f21d211341048d751af2077c0f194b10ac2159c255858504e60bcc0bd8112aa3b00bc10382f32a39161691585852cbb0bcc35645818b02081c32885dcac7f11347e8963f20aa066488e83bf221d596e2578406ac9b00a4b26565982ba595e21884feac7b00a40cc81a32c7a4152b2ac1df2ac2078ab29c42b080d11361048d751af21134883832d065e43a4108820b22365944856444d889a35d46bc820f042a087487490ad22360cf4afb94fc889b0404226810b245d58c6b0086cd889e3942226c6cd223611341048d751af20cb437790e92ca2082c85646cd8212406c10e91072c6258fc82a444d889a446c108821d21d20cb4883444d841200a46ba8d79089a53f436686c30bb6023421791110896113c88b8e5103024154b26d64d1aef032c773444d82023dac084901b02160824011801b0d1e0c74190814f038e113404a9631036a4152226c5971aee35cc218842f222a4444225844f222e39440c0844d20a95946086802f29fa0c54a58564f9dce59360cb81931fa2042480d564b8dea58fc8835649882a0fe2b23c5292c8b11cc28c564388a2113c88b848f2221590688783c5223958fe1e5911cac7b3b9cb1dc0e9019558e69b88ee6ac6f524477356358a5214cab19d4fd026558c60c881951fa20cac887562f86660cec356562d8852101ab15c7bb036158a60808132ac4f101c88956258dd61da2b11c3612c3d58862398514a98f0144a63561b81ba586ab0fc01b00460252b0ec0190042025218ac315061e1ab2a56d2e12959586e0a0821904b255ce182835729e61fbc0069572ac330504182921d29e353c408d5617a9fa57d21eec3dd07e5585625d8406ac270c3c0f156118462176ab07c13f2939029605180a50c21583625f9604ac1700ec0d887bb0f7a1e8c3c78007022d556e10f955a8f2300ec3c856098076050c2108790ac0f1b1c3a3560582a25132b01c47109b9580602080ed012957fe408881c85270a4c14e8610abfb) (q (ReplayFast.packedGroup 6 0x56c62fb95b0a9e70504a7954b3885a52ca967c147259d4d2e39a934aa69f01649a7515d8e5a4572b1ec1492c79500e1089402aa3b49e4a8e45838da6160a41fc139107d537611894dca9af10c4a6b4895843e2252b26c6e92c9958fe09e963eac4f08bcb134fed884a3fb27f2c1411fc952fe1ad94bea96b08b4a5a55fd828257f22c0c2250b0156de10595b6abc303acaf05665827e045aa64c23129914e4636a9390a5c71b9497154e38456538aa58c22b2961584e1149612ac53052cb1454af845652baa35c20b28d5545630a9514ab9317dcae448938c86224aa96c6292a59031e06980c6a8d3089ca34547581ca51d2443c6d9110d21f636c887c852b088414a48758dca21d2031c04b00c5536637394d8a47b109c91e5233808a48cab31d4b7015e05bab30c1971df9597e1669430acbb4aec451873cacb747dc1bc56598a5624fab28c5e10bca52329c2c2e706b64e12b27c6ef0b29593632994d9099a16528e4c4bd040a4722966c22d2599592e11381deac8708bc2ef56418d9615ca246c48d09421ab2b1fc4b101fe04aab1ec6f506ad58de3768592a83f077ca0f81e0839b06dc0e656318d7e15bab13c66904d20b82b0ac249054a4d4aaa9c057040600d2a71c56703c5538607c8143022d527e0a4878e9fdb052437a84ee9fc703ac9cc4ce799ce106c7f14fe9a93e1e727f2c3070235339e67384151fc938a69d885d499d302bc056861087f31b2c1fc4ce788423f9c2478fe919ce11447144ce788423f9c2118fed19d20f6c20894e119ce52ec1f982f10abe016402382f3006a538c05254d38dd2193aa60c16902ca4992570c0eb15c152fe173831aa96b08a413642af811a534a153c2af0c0a0a9a3a3c5b929891af63a386bd0d922c2249fc62f127d526691d86c90bfa1d2aa49c23d0596049413947038dca1c0a918c8b12521445628b851908f214e2889c2ef07524f5a888c1d7038943a644f93030ab9415617783a90e05406e6bc81a69fa303a49b84e5188f214bc2894d798f6a22ba6bbc35b23891c4634b83428e0f0f34339470386ca0d0a2c2c6172a0d160e358955089db19342c6444d826e52d21ffd2392bd61ab2096c4cd026504163b9864e81cf4a9441b84ec802b35d46bc80e70126023c3838fd1002a12bc0829115246213fa082c105082e04b488941058b061c1c7e881011ed6039c08280f507fe444c02881170f221ea42c287f520aa0d84883835729e6592c183911b045642b21ffc03101ce024cb2d801487f318a42b7401587f2005488987071fa2133488c43f9802a554c889412d8e0e3f440738093006204b488d8425089904b601887071fa2160c0808f6b01ce03d4112822b046243a48569107060e04643d387c72982579a00ac7071fa2042c08680e7011e024c6ba8d79002a105c2098419222a444488d8703092a13fc26294fc802b1c1c7e881011ed6160c073871121d2087c8568223220e042480d95fd011600a409687071fa204047b581050b061e9c3d487f50f8e1e8440d80e70e2243a41119107043e42b4183822522360ffc1fc8015297d1c46073808b00521c446bb481d84a20792388c0e7011600a409687071fa2160c0808f6b01ea207400a871107f1207602885830e0e3f440808f6b0076042480d80e7020a20741ff8579223608ac11890ad220e0c1c72892a50f4e57f2728c5830e0e3f440808f6b01ce022c08280f50052034c72880bf02320944a49481d8e0e3f442c181011ed603d4388d4991039160e3838fd102023dac073808f012635d46bc814302824454883858329fa1c44b0a84feaaa7039c0188093080d52de08894b6aa07034c72847078e0e4154b1e9640a8070a14a0154a987b25922383c0e7011659321b6c1b703d909de01f841b2549039e07381030202406c7e8827703224152176c429012909de073815304ee587c081901b02023f44074966284ef039c0808fd1011a040c80d8029033a35da073c7072a060534a5480e722360db488a842505da3dac08280f50046006c3c880510096444c77380e9012a109c13b9110aa0752a4073911b06da445421282ed1ed6041482a85412c1552f602892ee8b0b035406d8584a953039c88d836d222a10941768f6b01ea038c06f90551ca2060488b853b022e1eac41d964b09dd1c1e073911b06da445421282ed1ed6041407a8fd1009a1e4406f80d90b0b58dc728436d8b0a444c214836c8b0b0bb4073911b1ed604142c2905501c610640288706a92f1d7c29b54038af207ca918d11d0e1b1c2c38094fc8b0b0bb4073911b1ed6008c00d815b0b0a3f440269403085a4444b2f8423020a1c1e07a87908d9b10a40ad84bb0d9916160ad80311aea35e4086810b0b0a444c21484c30d9b52f4205458581ce446c211815b05da3dac08280f50046006c0288277222210b4b18809484ef09dc36642ed9ed604d409b814302823f4488a910705da39442c2844f222116160858d751af210b4a5d85838e0e131427f42ed9ed6050c88a813f20aa04d40119601085a444413bc44b2cb104b622b8d7681cf3dac011812d01ce04fc0a1905504ee4452073c12d05da42b47b580230036160c88a843104ee41542c2809501ce593a2c2c15d220e0c1c07a9107020a53ca2c1cf6b295204b42c280f5022e1e9c3e381052c12038c82a8181222e160c217870c8b07) (ReplayFast.packedGroup 6 0x474abdec13f0f215bb637396ecaf7708ac08357b987262a72bdbc5a10b362cdab74c62f2dd115c62db8570af6b075c1a357b384760de2bd8c42509a15ebe97f8738af5b0f6c1f9539da3fa49b49ce57ab8d965582b52c6472d495ea621b8ba4a8671934a1957a78a525882bd2c58b1156215c29d953ca73b4e7428557a38372538ab6dc6232db55e862a2861f2f355e7e1f984aaaf3b10e428f92aeaf371cb4324823b10d95e66a8a953d07ce137c251553d8d6654f2bcbc42d09555e56359861f0ab55e4e36391caa3cb08f4137437d86fa47fc8f25791847a194416682a8af1f4aec4588801108a11b492c85eb0a155e3626b86ed24795e2e91e84a8af134f8408c57878c8e2c1abc1c6492f055e1613182690c215e0e3238aba8b2319342c857818b7e1bb432684030b195dfe30682acaefb59449de577b872a2a8abbcc379256a1d02ba4c64d2e915dde3198748aeeb169cb40577394ae481457c5771ad361652929c65724a55dbe30b8738aedb022417054078a8a501c9e9576ba3b24d645cf5203847a480aba5d74b0b155da62959754aecf11745a94201848a0802bb2c39927795d263149748aec71cb411c96a5886e5a922bdc5a10af55d86369929c8bdf1cac3a788ab0bde22a243fc39f10fd5d7e2a785d51c194c8e30a82b928724c8c99c4859839250e442c830c8fcf0b9411c81c906fe1f9c186575d8746548a94dc2d325355d6e17286d3291b0e84324823b29195d6644188410a055d5e22e8b9eaeab18ac3bb8748aea70dfcba8d1f710a55d3e173835b06815d36aa086031ca15d2e45491fd2a455d262db8670adb310ecb6c57478dd61da62998768ae8b0b4c1535743875e2b643119718ae831814139573f913e2ecc32596daae7b18a48e6573b8c5a09c228dc6ab2d7e10f428d57398c8e18942c1567bacf259ec289573782d610fc28d569183fe5a42b9acb532e67191c3a75731843a53cab82c62d04e5480e16582732922480a963c2d90c5a4b1c11e9704ad83151cb60572f8b3650e2998c39704721894998572d87425172b95d20105ea081ab94c16d25155b8e04783612dc5307e2d38c1eae4f08f432b82cb055a0aa4a4881f903fe09cc136863103c559761ca965cae4b0b94a039506ae4708f416594f8ae431854436571f81f253cab8ec39f221d5c6e0c4818f014205baaf0c2212bc15c661cf9662ae2f05bc0c25715a9220612b89c0f12e230884170570f8d261534919831aae1b17d42eb570b8dd60ec40825709976211746195707837a1ab2b5fc2f12d7d5c16a488272ae0745ec8c386f522815c06596845d16095bfe37486acadfb183c28c56fb808a010c19046c98d925492aa0c6e92a81415e82b8fd3032e3ba2b7cc8a126c55bde0b192c90a0917be441926d0bdd11fe954847f0a315bd610f8206ade31924b7856f38c76185c9de56f18c8e2adab2ed65d10fd59b6328966ca52f1cc432b9296addf1ba42978768a86716dc339447f88fe1204a198610950f2a1c2cd8a8c86bb077c178834882430b9c090835d06395bb6329858cadd718bc2ba56e9808e01142ba506b8dd2134a71bce37089e41aab73c6f520e95b9611e92032d2252440dc827088fb04c423e8112aa4316dca62428d8a8e0a329a5c6f1269508061009520adc704cc1a156e188461e3ab6fc6e10b195b7634b869f0e415b6e21b886cadb3192c43656d780ae01642ca4c538c72314ab6ac093040d5b4e0dc8344ada306e410356cf8c72168436a857cad9b0bbc1db93d6ad9703e408c56c98b421b5437c568d876e5a32b63d44f08115aee2a396baa867092412280348d871b0ca1956c58a8e190c43656c388f21ab2b60c64310d15afe17980348b271bbc2c956bd8896397ab5dc6dd11055ae62d08c40ad6f194c373858ead6b4dc415856b383ae09bab58c5fb0c1e09d2b57c045008209b2b56d4d90ba90ee632b83b90bad5aae018816ead5352dc0b74e61889e3982b53c0ef017d5a96313886cacc33fac0cb8f06a4d3418cb308fdc98a7168432f489b913649a49394c47988e166c62956a38b4e315a428c61510a15a8631f865ead3f1b842c7569d831e03bc9a2569b80b2101401a56998446081ab4bc59918b55a569b882a6ad27054409954f9840a53e2a27c6ef289d310e2d08c42ad230aa493582b0ad1f00b4065568da3ea18142eb568b8ade47b42ba5689913649a41c856878aea555c0ef53a3a4c611b49d188a8ad0b0b643168674ad07435412e8e6ead034c0c433855b04aa197ab3fc2050dde53141a0859706961be2a90c655055254842c7567d8c3a1adc2ad4517acf220e428a8517090259ee21f8034838b080c0e2567988fe10f428953f18872148c9f893d2acef4c0c2259514aceb169cb39d47d0b15543631d86150b16169ca8652b38caa53141028597256559c6328823d059a18b4154831904dd596e44b85ed2cb559be12091f4acdb08f43168610a3cb058c94887530bda17ac34191e4acd7481492b8a14a0371924062901b24b14e0e21c8523270554bea97865eacd351b42c553bda77a4962b33c6170d721b4c2c585a7115a22ac454930310ae1e142ad86f906061ceab31d507256a2ba2a91c2e50726548aa40c20b2901582e09f960a8993052426454518e6a5142305c60b2cc51b36abb86ccabdf0844af747098a9e1c22ad2c5f72b49))) (q (ReplayFast.packedGroup 6 0x541c91d468198721a049268a808ea31d446bb867f2915493605a8b79249a22a43c285853079493605a8b79072e08e431d8617275635de92c867b0ea11a0661c8617016a2de4a158b2f0b0a0e5435c8897264247649268ad48c8702d45bc8681186e60fc3214795a57a081a321c79515021a0461b86431862228405a8b79265e16146119385165d1e566bb8681a81630e43218c31115e549c92d86810f29549ea0593ab18711e56a9386431862502c61c863b016a2de439686190f29549e05a8b7904725266be08a8098575c8c615540b8eda2e1a9d5c0b507462de23cac795086e2eba95cc2e52a6148ee59797c7265e308a575c67f06fd191630f86b70a461d02321d23b0c8a2ebc32180b516f22bac540823905a61cb4313843725721e5461185472e9230aa321c6470c8630e49d58c2a95d71914328923b2d09191656a80b516f25c2c61c83a10c9222bc400864515022bacb2d4645816a2de4b858c390742192411d88af28161914615540b85b248ecba48c23016a2de43968baf2573151430f84370f2948ee4578801016a2de43b98777187230dc91d8ad507425174342983f2f654a3e3238baea47748ec5408773187222bc05a8b79249b5c8c61583a324fd48ee3bb8d77986e2284902983c93b716542c783e12ca5276611e92b8816b02d4945446f8456078205ac0b502da3002174cf0320d2065c7f0428b9fde065c78540b59aee30e49478c37075a0a2c8898a810e6a276c4ec852302ca05a493280b528165a9c0b9817b017e51fc1e7912120f645840448f0f04aa065c1cc90cf232e3fd4597830f0d9e0ffa05acd7718720eb49478c370a460bd44ec89db02ca05a41459113150202d48b08399165e0ba491d40b5a2262a0405a8d7718720eb49478c370a460bd44ec89db02ca05a4932843902c20a2c0ba817909b611bc1cc94990d9e2cba237d0691efa04fc0d887bb0f46046c08b941108de4932a4cd11315020e64a938b2ea8170eb417a928f186e0a2c8898a8113b62764732839909b62cbc9f5c6cf2a4d48ee09386cf006a136ca4391f587de12aa6bbd1f5186e0a2c92e8d76a3eb05841d4874d0a020a2c8fa825b108a22bc6bb51f5a9322cbc17a8baf0a6e47d436291cb08ba30c28fac2f90516444c5408c2303ca5f526bbd28d175d0a2e1ce89db13b20a2c59786cf05d248eca058ad5074a30e4375835b269635dcb1493ea85170a2cc22483d8c8220f2145cbaf05160e748fa5443adda4ec42b183e48517611c61b911315020e641ce82350c0a091c9e88ad50c96031417786eb2e16510c61882b9240a227c3ee828b03d20d041e48ee6b09b1b6c9e4584b8876141ac24c225067d611e9479845987248041d28ad4b0870fbcb4352b98cae4ae2c20c0a100694a0630e9280ad871cccb61565b8472548c1bc8b2f072e1b3c8e58c36aca35944bbe965b0e7560fe1ca983da8562cbac1dc39f0f6e2b52c1cd70b186211745d758378d9e0114021831eb06b0ec46bb47818f4a1e0402f8118b067165c2d396ed188d60367808fdf032e419aa4ac1b7292a51aa282c163285e1a2c28252b590da6032438c39710e24ad499753a18dae0fdc32193a0a54f1b5c953583185b219dab2fc62d2cbd5f0e2cd85a718ba316c32697c2b05f0ec495e56698da659a243ec59b10f959a6b34953ca743166c9d0582d87425432c15c26101ba097ac14c2152cf94f0e94993c2b04f59dc9d15825877619dab7ec74f0c8e1924556541582da5bf4a0a52a3828a06c4951835085831f8c16142bf8292108416082bf2be151b6369976128da54f2c11d19703363c9ac10d56503e5607e44b9477a3ee47641d19476b02f1924c0b581d91521e14c0dc52527a5606692b9290b02f0e849485477a5221d4c2f69476adb308ecb6c4105875a0412c0ac8ad1429429e85390c0a8bf03dc09b945eb0274aec458928cb0231f1c3f9580f8c764a42c06c89f27a5457694991f722b9602e1d98104b013165ca6258078cd21842c02c8a930071e14a0042cd8c5a0b3433a5801a3b24a72415c6172d9e20ac39c57ff873e4672bfec13b2be15fee07480c8afbb10ecbee547d8da651f4bb057f98b42166462557f783363caab59c23f2d655fd6214840aafe71b8c39057f18f0a4d92bf7c3e709455c1616c9704afdb0c9c1e757eba70e086410d86f8a893128c0bf84a8a6b7188c28f86830cf64d6c9b44b758a3e4974a248753108a1a0c9b44b5796ea116c5ab56a987625d1aa07c3b10ecd4e9e67496a8909f213c933940f2522211433d85e1274d5fa60148132afcf0424bf2c0a702dd5f8e10e92eeafc35244785562587625892befcf2f032e4032beec64727455f6e36d929cafb31b4c3a747658ee61d92bebc6cb0add473e31591cea59b10b4023805301d64b32beac1c921a15e260a180f92f111a36395936d08da1a32be9c6cf27d55be642296f8afa359f497f93d2af9f0f9c08a84aaaf9b4bc4ad457cb90ce1ffabe4c0f70f215f1e11e82cd2a315f1621c886caf7714b449f437d87460df2b97c6212e5d5d7e2a6975eae1f1aa4b8746c98e5e1b22b1ec21d2c7950ce3149432ae470ebcb9141c585e20712a1cc6212871532621894c8ac2706f4b0954e9809e53a2af9c03d2be50da61b497baaf87165c2cd858d18b5479616591e4a64f1884a1c81c9264d5f0629697bf8c66) (q (ReplayFast.packedGroup 6 0x13260e384df0cbe039410984c91a3a150441b4adf95be598c5c258658d361aa41a1948f075e22dac31c77b2ebd5fbe36186930b2e4924621487790ee1e1443c88190d4e1a4c35b93d30ab21474bf740e7828e039ac30c14725dd0c2e172839506154d36043807f0d361a9c35486a10d2605fc0ba934cb0bf07246a84d899aa6362412b8c889b3f354c6cf830719a922de1129278906f34fc6ca8d1d007a051c21084ef106e4a94028804f116e364c6ac8225242d61762a6854f011a022c2ec4c59820200d2621c54f1885313641c92a89887310c2d3859918b1310e2a6854f18863132c2dc65d1b11614634d86a905360a5c1a0584782024d1abe6c22703c15636ac68dfca64f34d432e8d1aa633072454b47eb85ca1aec11c81c926721fac18552279a9a155c6ea4c558d4e1a4c50ec42d094d28666928c771a0e036c09f97cc8d871534624854f18aa18242fb8553244e50ec5c586c3263228641b0835b264e078cc234a198a9a312450c8a1d0a9e3154c288d8f1a4235d46df821d028a03842cd859d24896146c288b4907260e5454b8be918b961461eb854d1892287c50d854f18aa18242fb869330a2166c597877518ba0e5c54b827330ab544c05d9264b0a31aa4349831d05f217dc69a8d9d1b0e051410c80e1243a1fcc3f182c9072e096462e8c8703061d2a98cc6c30a9a31242a78c550d361a4c98c985507760f0cc2853198c1250ec5c5854d1892153c62a86a90aa61a4c16782cb03c22a5c993831b16920e4c98c58558c1250ec5c5854d1892153c62a869b0d52154cc2a8a97264e61669208340a64f0d2c1b2835b165e2d24359859b07260b9499358558d861824a1d8b8b0a9a31242a78c550d361aa45f482d518ba49e41a0974f06ca2d2459783950b3636fa361c60928762e2c913869b0d5215342a785d506ca1b0cc2a8341079e0894c2bc2cb24f161562a7854d0baa489c1b29855186a3124304943b17161b0c5f48c5d0d6e165c2fb83c304de071cb3e8819113a4d92c2ac54f0a9a175434d869307ae614e38f84312621574608495d0b0a31c74597859b1c19613e34d854d0a9e1a4c2ea82250e3e4b6621885d8a44f06acc27854d0d36182435485f70a9e1a4ca1d985117162cbc91386c330a6284418d81d90bb210c438f83cd25b1614eabc8b492b9205f4ad146c38b2e15346248553152e11bc31086c316921aecad182e50726045442c52278356613cc288b2f0c1250ec5c5854d18921a6c35486930e3a1dd41e283cd18ba0d049138a9724665c3c1cb8d4303922d22913c6090a9a17dc2a9826f04e6489c0f1817d14216146304943b17161534624854f18aa1a6c35485f70d261bcc2cd85d51b7e61445f48745152e0f141c983412e1e2d22c28cc5d072a50ac5a4584f8a9a31242a78c550c1217dc1b2835b0baa2cbcac38b490b36354469a81c9078e611e1378a96ab1f563c6b55845860a0c1c862583b8a9a60ea991c237264560fe304943ab07b2d2c59d859b168560ee23886cb28c960e684f854123755f56019820308115f1e23886c728c93146b5f8c508ba711b49ea45d18ba2174c04a578f8d1e1a5499557779e4e115c8d95765a36a115c79757218dd211e499556df8dd211c49955527aa4e252ab2dd2ab16ad594e936878526d219f45d7520f8daa483aaffc6472fb1549e22d8952a933194c37396d6a6a34d44852548b8b7a5b7a9d5c1190022073a9cec77926114cae02a805909b94a3e4bf897d006948ee37882f10d5941361d1937d23fe49f280dc3a520352216372888485db01641764c39829e513261bc84511422eba618c39506f9308e97284ee98030e5c11c83a117bf19243a84bc58c4a5d925d7c52326c52cbe5978bc496f357fc1fe4b2f88b602d2540c27d20991e4e0c98f108e8711b4bc7939d070222a42f692588d9349fc42f88868c5f0b9435c977884b719fc39d40b5816a1e4c61b40b5b07a096c600852b2a4e02d430f862e816b526412d8c010a5602d45bc95230ffe1ff498187e90d92596461146c9816a2de41c982e504b6300435d81c9175d1af612d8c01016a2de43648793186e14acbbb87431502308c3108b2f0d7a0b9435d952303921ffc3fe93030fd22ebe2ae830d07ce0454363932a8d7b096c6008793186e14ac35e4b2f87261af23c9d8390d011b2605a8b79074660ec61c4643a5521ccc28a8519087a10fc29c96bf0dd61ab231ec2032c9d096e31e8bdf08e248ec61b86c704b630e439780b516f21cb48e58c31087218ec30c97c10a5a4b0c540893f0bee08e461185450be61e4c3ed88190de21b243568b2f05e20e4c35d81c903ca431413084530ab918f691d8c37293248ec61b863d2f2630c231ec0b516f208e421c825b187218ec93188ad247630dc05a8b790e5a4e8c93a851d0c5f24fc611425b975e48ec61b825b087218bc6118545016a2de43198a81047218ac6188643108a18f4bb187ff02c6142c34583810eda60ea93ac5452e41096e05a8b79247630dc3b68643108a058c12d8748a49b151430e9275265d1e263c4837ea477190c42280b516f2058c21c85230a0d35de2a7854d0bb51a063118681016a60fc5bc468198724eac3404c2b913e2b5698194388d0330e49478681186230e405a8b790ea208ec11c8ad5150235dc44b91d924fe30aa6bbc0b516f208e4540823b15aa) (ReplayFast.packedGroup 6 0x1824354854d0bee1a4c18d943b04de2d3459dd1f917212a2e34d86a910e20f041a04a5f8c5e3164ae687eb03b21a6c35386090d5215342a78693036606d459d8343068256943bc831b2876297cae58b01072e36fc11285db071e10c4a244a5f8bee182413786930d520c6c2a68a4f14be2a2c47695a3072a1874080817d1a86363c6ba971924ca31d410a80972a652cee3178c590c121aa42a685f70d260e741e283af07520c6c1378ccf0d261aa418d8b3b2b97568c1cc817d1a8635d412b8c74ab4b17fc2fb8674ab1f36046a6825718fd55be6b88d3f04ae31c26ccc215043234f2438c54f0aa60b7416982068c5f3164ae687eb03b21a6c35386090d521534349831b287621c414a82dd05b20b4c16f927906820e746cc8a8b153a23b45278a3b14be1874ad1823b072a052c3178dbf259614741c7843109453666354869b03b221c416982dd24f20d041e1839d05b21824a1d8c591b321a4c62c86a906362d3459dcb01072e370a438c60928761a4c62c86a9063657342a685f704de0f3c1ce83af199e36645a68b3b160221c40b18b270a52251c6264d998a9a55bc5c88a0f1b3155be2a692050732225c6a191f70392548c5c24ccf95162a745278a3b14be1874b314c59ab9a1fac0ec865b0d3617fc354854d0bee154c2a88045199e52240f181e5063255e4104825106820d146ce86711b0e0f14ae48dbf1a6a563c0a287e10fe20d4418280bb18b2334a667c1d90a9a154cab781d90bfe17dc6678672ab1f086407082c8aaff07e411942db8a9a154c022822705b60782a47c54f0aa2130c2054a938a1a14da3f5c7eb0b2e0764a478a92aadf089c16c81e0a91f1a6c2ff86a90bee0b74169927906820f0c3374c438dea49123f5c7eb1527165c2fb81d90bfe19ca3f5c34b188607642a6854f0566523c1ad83c905b260f4c1f87eb15160e646e147ebaade166c5ab87eb152555be54d8b8f0fd70e643f5548f8b2e0764349939ca86b53049394c4383b21a4c2cb854d189e153c62d859b273a317a14ac69b0d52153c2a98343052a523a573d57f1a2d27e60be8171268d1b0ead08d208993147c60e41d98a9a153c34986c3099207642cb8c4326121dd4b4b8c4e83b327e42a6855303b20be45738d9d286a2fa40f2956ca86b27e45738d9d03b20be434d86a90a9a50d41a083192adb35441818dbea86b13241d48b91099228a44fc8ae71b3a076417c95cd0d361aa42a685530aa236fc18283030726334c6a88a9d063257241a280bb18b12b9e0ec82f913f2132434d86090d5215342fb854f0baa55e4573834110ea568cc3492c307862e4413791f9941e2a746ccc3931a852b9e17c957913f261942a7854d0baa5734c2787132b4647e4b1441d993f21a6c354854d0a9e1a4c0ec85d515ce3664117931108621c7c1e1834130ae5c3a6ccc9f9199f573435498370c1215342fb85530d260c6ca89846f24ca02ec1394ae78a9e15342ea84c90bee1a4cae58b4c83b327e4264869b0d52153c2a9869315be2d3418e831b15ce076466782cb040e0d041e1930930c5333e264860928762e445148dbf13f2573434d86a90bee153c2a98d8704e6569468883751b9e0ebc1038af3068a563c080809f24c92b9e34989f90d520c6c26486c30d3615342a98a9d2e1e07841a08227075e361c15c8af295bf17dc96149f989921b0c2a685f70a9e1a4c1b2835b2b0e17546218d5113f22d345f48a4f1b7e1d1412a83c91b0d27e62a7854d06ca17543618c4306b6561c6a884c90c1217dc349943b1b7e519c4fc8a0f0e8a1d2c1df83c902f2373c6c38d1104aa0dd452f4a0f989e072454e49f99b7e18242fb8be904de09d45158b91077627e46e783751a21132636186090a9a17dc2a7861709920d2c1b2835b2b0e17546218a0f0d7250ec6df839507322d5c5c78a5f0c721b5413782b32a5d283e621854f0a9a1754ac3834b0c2e18242fb8b3b16862d2c35b86392ebe5b241e488911b7e09bcbba8a4e8993132443b8adf141e3674669814115ce55b46a8821517df53c41a84ae7a912361cb0c8dbe941f1b0c264887715be283cae6869b0c121aa42a685f70aa615445f78ae72912079418c8273068a02ec01a81310a72333c6cc83051b712fbe2a6854f30cd2b9e26495a2941f15342a78045128e2804ab78a0e95bf2b7c5734be7860e53ca573c54f0a9a1754a1a85391c112b7e2a7854d0baa132435385510d261c4ca9484a890ef1aa4349831c899321dc26487370d862b7c621986295bf1534a158b3b0d72010cae686932492124c2798c4d17ce4d74605487789921534a158b3b2b9a1b0c30b869b0d52153c2ea986530d21c4cb1491f9068221d41ce83af15bd132602195cd0d86185c34d86a90a9a153c0918bef0b2e1754c2e98650de661a438988772c5212bc8fc8341075e0f1457384c9103222749e9851d189a5fba264c5970c2e197c07286b72cfa1564109841b099236546d88d291aca0c0c0a295f2a3f361742a7854d0baa010c09186a70d2608942ec9217071e47e4251986b8a5214dac34d8650a9e15342ea94352c512fbe39b8bef30c6010cae686932492124c6268dfd2fdf148c2928c0497df010cae686b70d86153c62197ef0b32124c2798c4d17de4d746094c4d8aa615446264ae78c7e18e45735867967616645a157afaf5e156241bc0e12545))))) (q (q (q (ReplayFast.packedGroup 6 0x154402098409ac3539ca4281ed1b8e328408a86a90d260c740f68115309e35ec0258d91028200ec2a68553063255e40f28d611bb60944aba4dc7a8061e9c02a81ed1b220504ad08d47008a574468380f91b8e0462ad0d4030f4e56846bd94e7290a01540f68d91028200ec18395fd0232341c00380112ba21e2c02087c318ee095c0e555a183da364408a984f1a8e57f468398511fc5539e07280e31af6615c69254038f8e539c07280d9280635ec6508d612b3f0884a80c29724f1539ea4281ed1b22050401d869b0bfe17dc34992a500a2013c0258dd11ac23284a738093085210ac93c8dd31bb61c8414b86f51af619cc32e8b2ea9cf00eca4281ed1b22050495280512b3e3742a42c41108421054c298dd2a79f095c9c9c09b01ba02da6eec1ed1b22371e1828da8943305ec255440f82820854183835085b709746d4422d85364e620f6c1ed0f8600ec6e38d61009e500c1168d7b041a4f3c692813f05b609e413e8ca12b2a37749e78dc71ac208b46bd820d009e103c01d8c77272628626eec22d1af6371c6b0803b009e07b43e19403041a4f3c692813f05b609f4650827927190b6e16d840f270d0b6e16d8ddca79f08b46bd81ed0f86371c6b0940325c204543538693279e31dc0c084aaa79f02cc9c995a71a0e283c0ba8dd4a72715342a9825104ae52146a3422d83da1f0c6e38d6128064b841168ca1272631dc04c80b704a22ceca738d46a727154c2a694691a8e371c6b081ed0f861e8c6d483092b6e0944b5380a11a0e03e408c813f272508b60f687c31b8e3584a0193cf00a608b40f692e10a9a154c022958703c251a417c825118ee52b4ad381371a0e574467553cf83da1f0c6e38d611a8e4f3c63b94e79b520974adb53cfa8fe4f3c6d454038a9a154c07280d901be35ec6508c7728d251fc6d48d47279f0944adb440f8822103a6e3c3291b8e0cb4675822324f217fc3049863279d07b62ff860903da088c196832930c649e46758dc7279f0ab40cc819f1a4a3f446835393878e34929a7c0f7026e04aa207c54d0a9e108498a8dd30e32584216dc54d0a9e196c32e8ddb0e2a17520f6cd61269e07b46eb41f386b6561a0f6c32b1b8e1f3c35386a90d4215342a7855103da01bc09f81431a4a374c36695f51ba200a40f98ddb0e3210c4b0841f3a80615e465081f301d2539a0f6c32b1b8e1f3c01d854d0aa60b6c9c9985d1bb65684c2f81ed036e351c0229587045207849e78da9081e328406b80d330a9103e02a854f0aa25744683837516ae15e46e884cd081d07b6a8081ed194209e4066585d85b60cac6e3814f00aa013c3e7823130ba351c0db950103da328413c80c9013e587463b841101be1e2ac2ec2310a9a154c022809508221e2c06f80e530ab31dca348d7aa72708341088d7b30ba376a16dc14f00aa15342a7808d30aa082c10682111a8e35ec6ed82db27256156068808d009e15342a7878b2b42376cb0887190842374a9a7cd61009e1ebc01d869b0d5233ac1a4813701ee04ac25783bb1af608349a79867077a32840cb8d24a69f1a6c35486a10a9e1a4c04680d1269e61543c55867877a34940c893711a0d618e116832924f20cb414b8dc719d6068c650585f809e08443c5585d8a9a153c6ee87152b69615e1e68ddc801f003c05b5855882a3742ad0c4112b421064c29d48f1ba1613e3548693063a5222ab6c4111aba4c526c7d56d1b3927e630485f71b1d22de02189f890e317fc2fb8871309e22dc3384c578a9e15342ea8b2f18ae2a64bfc985eb09f17dc94d58378b3616645974c8fb06e06440c98c8eb08f1a6c2a6854f0d26614c38e583799b6067464957b98086154c2a880a7020600d2aedc6a90a9a154c349983706360c74a349846a5e74bcc5c897b9169951ce35498370d2661529f7c6090d524fba419d47309de20cc3d181192bb6334ab87d70f1a4d60fe21184211be55c3e68c85791a6937a66f48e0ca1d3187435b90e927a5568620f84251ba5567e2a78551081137a66b685791bd150d67068ddd0aae354a98ccae71a694bd66249319169118be30486a9286907660ec862f0d26472a967c7db04c1493ea1c97512a4536b62188d5d845e35da59dc54d0aa65f3254ecc6b089e351a507c45118ed1fae68d82551a4118be31787eb0462076432d85ff0c1215342fb854f06ca0d6c2ed970f2b0e023421584312b3e493ca1d8a0f25e6350c6d88dad00a22a7494d8675116e0f1c6ae8d2104164b3c22b80cd193d2a76ac38d43249e15341e58d212b42309c59981c91509283e317835b169a561c0ec86090a9a493ca1d8b3a8fd718bc3f58a0f153a0d6cc1f8dbe953b18bc3f58609153a0d6c6df943b25e52a7631781d90c1217dc1ad82d92b0e09ba507c62f0fd6076430486a90a9a36fcc2795871aa22a740bb9273249e4bcc5078b4ca5e74bcc97a524f8c1217dc92752f387320e5c5804a9d8fd618bcac38d511b7e18242fb8c8704ea097454e8a4f28764bcac27c35b0c5d60feac3946716995c3e2a6854f04625c3abbacc75089e36a2b87c42f0bb55b26bf78c3aad2f33dc0c88d10abe7319c68d82571a2d336613981e099233364648819719f556961128206a3f350e440c889d2409363e05d8274999f345c68e83031a4131662188d769517088493c4a5f811a022c6bb462f83b218bc5458a5f18b2) (ReplayFast.packedGroup 6 0x17dc2a983cd04e62d149fc81e4968b0f3459e8693143a05f4354831b0d361a4c39085ff0bee19cc18e8dfd08a2321a59ec0e9092e032c56fc09f014e0632523cd0b1a221bd468048b7823203ec0f6848f0a3a31e434d85ff0a9a17dc2a98693030205fc9148093079a0f2c43b86730e42078cad18adf063a361c6438d9d1b7e354412c8a4719a50c762a795bd168a60dc2d38b3c818331e408c80fb018207b45ca88b7091e32946468cad0d3617fc35485f70d260f341e58c9f063a19cc64d8721060a562a63ccde303d904660f680fb018204646494a478c121aa42a685f70d26071c183831f04e229346758a46823315342a895290232014c023849d1a5a047c9328451013e319a08ccd35084632dc08c8c6701be31e46578141028634749668d28995f32bc68b959f1a3206dc0278d35042e00f43c587a31a0e527467d4d07ab3e346407580a729d131e608c8c6701be32dc69a8423195e345c10b803d00a6011c2ff86090bee4c9c33995f304e2238463c95d1141e336a63cc8e118ce32dc67d95a70f32061c3c7848f2b85046665b854d0aa204640a18c791a51046602985510aa6011c04f803501ea32dc69a8caf1a2e085c68380e51a36567c68c81b71a4e04643d387c703960944a3f4d27879253fa683cd0700a615442a98047013e00d407a8cb71a6a108c6578d17042e1e42683c54d0aa201449fb8d26995f374c50e8dd3195e347469a869b0a9a154c34984971ac234a439086f51a0e51a40c54dd39a6a32bc68e869b0d26123c69487210dea341c24e984e9a0f17fc2fb93270ce62cba657cd35084615342a985510452561cacc81e105f232dc01d8d091a52050c50e8caf28d20fcc68d84272b82039410d8d2700a25e22657c03b04a2108c30485f718ce09cc06f94ad30be540468c40fb818234dc65780fb1c112d162a78b452b7903ee07480cd26e21a6c07d92070a6d2e5e2ff854d0bee153c2ea8d5d0ce903ee29492a8818307b407d8b9703da03045ca854f247a341c35386931a12129c0ba8529030214cc2a7923d0d4e1a6c26c8dd50182011c09893469ba3083412c827d2a6534262a6855118f310b41f94c6188ae379a5cbc54f247a115c69340fb83da153c07d8b97247a349a5dcc30502352e5e0f68de301822e545cb818114392ed65dd8a65072e2d525cbc0c11b52332c06c804b008e15342a88c7901320fcc50e807f012610b46ef8143269a05d49a38d090c5e03d4296949d1ba61e9c128879b016d2e560bf88b6941f04dcbe443fb879a322207ec417293d03ee1fa804b03da1a6c353854d0a9e036420a8a0f1ba234b42478d291bc634d424e80fb196e336c26c814309625f245ca859f172d03ee6e881ed141e34b41fa8de31a6a123c694869b0a9a153c34980fb176a5c3c1968d1d0e421bd45dc40fb83da0fd45078dd11a5a127465b852d091e378c69a8d2918c20364025869b0a9e1a4c07d8bc32e1e166c5e5832d0e4103ee0a1803b082a1adc9e990e9113a085cb048075002603f407d882307f65aecb244de38a9a1544a944dd19ba207b26edcded096233c26ebc3970e81374630380c101b2012c02386090d5215342fb85530aa21a4c6e888b7091e05d40bf80b124e60fcc296807f012610bc9a6803501ea374cae48dd704e5374e354854d0aa60784a438ddb1ba6350c6a58d7b2c12568c1968d3a9ba7374c6d88dbf042e58226edcc65198a32ec12e8d7b14d60e545284dd7878e0c726e8c1811bad283e1fa80c103da14746e888b7141d375e0be8a1c9ba70c246bdcaf516160e5c51f4a1d8d4e15342a88693143a0fca45bc54d0aa20fcc03f8c55023e22da507ccfb141e11446334a0f8a3a011c2fb85530aa21a4c63b8cdb0e96283c4c48839034634c469194971a6d283e2a985511a6e283c41c85231af5283e2a6854f00fe01f402b8a0f12f65c3c38985da9af7348463b8cdb12d653045a88397072a068c5308b031af6348a6e8c0c10a3a1a9c2a8854d0d260fcc21684a700fe374408f88b71a41374628e86a70c0e058428c86090d5217dc34992730e9637445ae8163174937462918b51024e0e545814da98a9e48f2692d85b1c19341e22b8de299d71adc30e97ae99930534a264c7780aa04246ed4a0f9a52015402c8dd519b64bec69342db8852523a0f6c1ed1992375ca0184af141e374c67584cd1ba2105ca0e817902fe060c6838da91a4a31dc0a382db2b521e64972854109d1507650786a70d26128a675ca0f0d4e1a4c675941d0945375634d86a71943015402c84d8941f500c6eb84bf19d650746ea81ed19923284692817d141d3286a018dd7097e3282a42cdc70169500e0f68cc92c5233aca0e9485255205c4a0154858a66375aa39cbfd0a4630b2650cca119d550760f68cc902fe500e6508d249bbb014ca0e4ca183da33240c881971a0e35846504dc78a9a153cac14d91820257d26bdc3bf28e5358602997b89a8f4b84ad342db84a2097412c8d47167635ea0f6c2db03da364408a8219042a35ecc278d4685b707b46c8814105b633ac07b8ddd0232358407282951af5358607b804d03da36440a0803b0a9e15443d087a70f5a4a9420884151ba2102c257812a85b707b46c8814100760154a4294030f4e539c6e38ca100961e2c3e18d611a8e0c1cafe81191a0e03d400881cb1bb60b6c63b4ddb8aa6)) (q (ReplayFast.packedGroup 6 0x58aa001c1ed1bc615342a78553103a000c104806b1be620cc10d821103c235fc6b294692b3e0ca4a49820680d7000c40e81ed018215342a9855110b2086c10b806b07e6109c0738329065a2c0ca348ce11afa150425894de81cf15342a98d5728d234ea035c00310b20844073881d018228742a0806a943b03040018859042e2074104821b188e06ac1968a1d079255c2623c6090a9a17dc2a98cd91a7928762a78553040e0ca40608a1d160735140cc8cdc943b15342a981e106be597ca42406b80d6355c66f819119fe065c0cc8c97045a357a035c06f00d608242a68553065a32f46368d3b2b0e078417c825116052166073800300de01ac104881d018215342a9959719a62164ac381e105f2094450e8c87160752b4b15422d81d608b250ec0c1103a000c0f6959710b215342a9855128d20fcc6ab842729be0cb445b4859818234ec194832d107f373c0cc8cf681cf000c40e80e70182566469d8179065a5a5cacc8d3b065a085c66e819119f920ce6f982171a95000e0f680e7093a000c5818ddf106603040718df32b66333401d94c7188d20ce00181ed01ce60fc060854f1bde20cc63d8859242a133424e8cef107e564242cc81d069620cc42c800318f660fc5a28ddf018207b407380e30a9a15441f9849d012256ccac88075107e2eac411879119de573c009944d095e116cb244833818207b407380e3103a60fc2a68551093a56ccac883f3084e2d145d5817b2b9d000e0608541103a07b4073983f16062d140608147069615342a883f3093a024462a800310b21344257960b1966513465a81950656331a001c0e703da60fc5818c550a9a15441f9807f093a207450e80c1028e011c2a7817b0a5a18bcb058cb5198a315c00189dd129a27044e4839506ea166c4198329198d315e5a2986098ab038c0604c478f7a06c40604859807600f401c885918c92d165ca832d19d92c0e6d481ec943b07b42a7923d0182051c0f680e72b2e287464380e3307e379c02880390f161e8c40e849d09a2334c25788b72cca053c07a8132943b379c02880c103da039c0719597028e60fc24e8cd30076311a40ec1ed01ce60fc060854d0aa22c0c50e881d168a37cc643959701c6127466983f30076109c6f38051188f13443c588b70f4631dcb078d10968b07b40738a1d103a0304581983f0a9a154424e8b451b2a31c4660854101c600ec1f984271b260144268878b09621e8c671960f18ee34025a2c0e703da127450e881d0d361a4c39080c1160660fc6238b45199a31ec071817b0f2203e46854c4783da15342a8869307e6109c34d8721018201446ef8b458a822d125d5c0f90f21287634d86090d5215342fb854f0aa608245d5821b043a085c1088d711a7e35640f181e1309e015cacf8a1d2bad2eae104854d0aa6367410c820f042a361c6b58d5100ae567c0f1984f052a28760bc95da903b287406080db03da039cc1f881d093a582c669481d83da207450e80c101b600e4581983f1b5252f46c9481d943a1a6c349872103da039c40e8b45093a333240eca1d01821a6c3498721160607b4c1f8da9103a2d1637a80b4903b20746ef4a1d81822c0c0f6983f0a9e37bcacb8a1d2b222d146ca821d103a377c90a84cd107e33ba40ec21d0182036c01c854d0aa60144a63878b0f321e8cb32811b1fca003417c8d4b103a02da5a2c54101812cf62578532943b07b424e80e693f3086c10982191aa256646ce49c584620e3a42ccc6b2b3231c235ec6bb10b1039e0f6854d0aa254a4073459f882e4bba08cc147027233ba07dc4b109a1039e06080fb01c607b45a28b3d307e55ec08c80e7195a37cc6a88d870096051c01e821325dd039e2ff85f7023219cc0f68b45167a03ec4fc80c101c660fcabd86a70a9a153c6e389c52452109c35e8a1d185230844e8859f01ce35249fc945481cf115c1fb80e71949287632e8c9908ae35f235ec54d0a9e2ea45d585991759046608c80c12af617fc2fb83c90d7927e6023854d0aa20fcc50e807f023e27e49324b9580a2013c6b14a479bb6378207dc053018206ac0f680470d4e1a4c253811f1ac203ec93246bda67e1af43378dc71c1904660f68b45167a04645234b45812648a259ec6a70a9a154c9fc81e2948f03040718b03307e55ec0f68a47195a326c64a821d007a4bbc0288da91945291e59e80c116062d145238b95188e33f41818d04988f60fc0608b0301c62cf4abd8b45172a291c02581771b1e311cbf14b959b2e34040bb845118e12c0e0a38a89828a3652523c04b167a03040718693307e55ec0f680470c1215342fb8551168a291c0bb874b04ea2e541f9807f084e3134a608c4715122c0c630821725dd2c0e2fb86930e9635ec5858b030a4636d2544cd491512350a623c03d007231aa5a2c1930181291e0258d111a02291c67e821d007a490a59eca1d03d92a2622b8d7a823307b4914811918a922de6f995d91bcd04666b080c10356014c2a8855303da011c08f803501f7027c0c540c183da153c07d811918f2030445b83cb247a2cf450e817d191a17dc349874b0d3617fc2a6854f0aa61c845ca81e5079a2d146c786730ef62a2462b8c4730665ae262bc54d18ae312a544c54d0a9e572c64f8b2f151e16645444c9fab0a14946e34c8d8d4e4fe4ae44b958d4e4fe25a2ca1d02fa2cf435386090a9a) (q (ReplayFast.packedGroup 6 0x272a00fc46d05424ca449585070db61ca43a788ab11060b94900894e8037262c00d8cdf08c626d200dc5070036006400e801f0872147c9d1863b0c8e4a3c66fd54f054127ae2c482a10a0e020c0408043008e021404395e31316265c4d884391386147c9d1863b0c8227c495b89ea99bb011c4fe856d14252bae1508045008e2bac2b685750c62237a507c04d141d33663bc871a918f232c9ac88c6999b57fc4be4cb38c76185caa84aeb996623624c0c3a3218125ce902873b072e246a4b4c4390a464e8a150caeb05412336026937a854325cc4c082a119ba166c2cb88cd298a282a466c59b0b2e141ca00889723b257fca628978871b6014aff42a199ba0e3428389810da625cc2aa82a1119a57fc4b488c71316261c2928ccd2fa21b3c0e4891c8543141c3a68085010e4c942ef899105421dea4c8c041008e3a0422791b092930724be848cd8d6622ac66c8857254e337c466899108e2252266fccd908e6262c4a488e899bb0e344d58973130225bc66f89cb3012141c4c589df0da6337266fc5071316277c369859b19bb5ccc66cc6b30086011c45588a910ae1e1437b93d309be1474252438d92e6187c4c086b30a0e1b4c2a287290032007c2808439071a336426f844112de51b432395ff24e2274c45688ab13be1944315886d10ae1cbc11a86f70c22166c2a789ca99b3141c4b78043008e129428e84390c8e49c49d189df13261b1c392438d871a116c5758986929322b4455930310ae1acc021804728721bdc26f84a90d9e1b1c4a0438d92e6141c9f8816113021b4c359851f23d649c421c92af071a25224c0c0b508b626024b9c973016a27dc4f28cc788c62cba4b9c973138627944e9845d12dd25ce2838cc712e6162436589e5137a33363698043008e1ac4a00889d112e215c94986f7254e137c254846b08e611c49b48990998f165c02380452c82270c4fb897392e627f4575c6c715d525cea00889723b2141caff8972998b191caa849af936a169c4d74c978106010c0238087192d32be7bc8309227d325e252951709552bae0418043008e021c64b847115d5325e0218047192d279602280470d9618a42ba498b88e6010c02386c7195d141e28389e508b6262a65ec54525cd32d612c90b099674c944f84caf8a4e12aa64bc52d09552bae27f852d094926e60218047261517c630b873e8a0f141c2f889b9192e502cc0589bd9426117c4c349b98be2502c4ef45f18e6e141c64b8043008e129404180410036006400f808724161b149f1980b09fe11c429784ab0d261b2c31a8441252e05bc0c645078a52141c90080430082006c00c97168a0f14b4294851d02ea1b141c685f112be23a44de8163047210e42838847257626e41c9895a93730dfc172895b854a25022f8c5290a5a482c3628175071a17c44a788d3072e32ba2f8c51d0a5214b490586c502ea0e344ad9401112e47dc94985f113721414a1592dc9373116c4a445f188b625a2282d2af0be214124adc95b1442238c4dc8163047218941cb920915d64e0a657c0b51356253c4ef81630d6232b63119382993f06747dd4c9ba07e0c2482f4c998d5612aa64bc043008e3256347869d0955323680893e71f6931ee12e88bc93e725542c4895e8f031bc436782e72d851b1616596ae8b131b14b7442b187460b941ca977c854b1b3c17396fa854308f431995ac8157015c029860f0c060ac2030c0eb2e21002e00594db00c218a43c080aa80c30184805858913e5018615280611c5a002c2af82a093e70a9463d80611c5a002c470844f1ffa15a47e2825d1fd50a9663d80611c5a013c7e694db246617647e2900b0b1227cc2ab82a52f5a3ff263dc0611c5a536c152800b0c62536cbd68ffd0f0301842278e2c80c3018402595951d511766112842b0b0e1762152c4270543113c7fe40619fd6013c7e6804b1d520a5c7ea806100963aa4128825928fe38b2030c04b1d52013c7e682971faa09e400280612a66524471640ab9ffa016e21397ac8017012c754804f1f9a536c67a8cf30016023402d82a1054a1844afc94c52681016e0258ea90016022c046804f1f9a536c67a805b00964f44754405bafaa081c91b80ab019d002e0258ea9009e3f34a6d8cf518f63232003c05b00160024003800500ba0c243c094a08b13162432e8fd4991b0324016802b015202ac91b96d5081131ee0258ea9009e3f3467a8cf32c2a032a2c4c04f1f9a012c7548cf319ea536c2c4865b009e3f340258ea9052e088407582e118f63f741e4900c98f709ac716804b1d520944002805d00c2528c0278fcd29b6002467a8cf30b1209441348feb1f8a0c0c0e54589852e57842c48ae0858709f41614c798cba108c9c34c7784420f0419f4c71890e12643564c6d85e6044a41bc219106d31961838f8498af169c31d861d0da64a74456858328fa2866981953a87f70fec0718003143205f40c1844b1a59311e18c834494330fec00183e70d4e1a4c50c83fb01c61a9c35481131606311c62b83fa98c3000c1f386930d4e12aa62bc6a70302000c1f386930955315600183e70d4e1a4c2544c47991e33ea581c0410aa615446ee43fb81be039463780e307f6319a50ec29b01912166104821b042e311a0f6c0e10361000e0f68d09000501ae035844c90671054952481d88324a92073c29b2b29030608d806b8f46) (ReplayFast.packedGroup 6 0x214442985f30c920a9436980850d02021c2c486f30bbe00dc040801b05c2141c45c943b0c1224c435a88d90086230c7b58d7322360c044c597c7138626bc34689969187010c020825d0612388245cc041008a1acc30a85a7216654bc72d911b060631ea283c0810d02006c04282e110a60a942c485f3008a27c449c88df0752072439b403790a621440428681010e162437985df054a17cc0208045008e0accb57803713e224e446f83a903920e9485382591c8900de42982b32d5e21440428681010e162437985df054a17cc01b82b90a0e22f41d483a50b4e1acc3698045008e59d4853830321a521460428681010e214c2c486f30bbe1b4c15285f3006e010c02288c711720acc15c96af0a0e230c45e86b30b4e0e8442896730606234e1828f62918f1b4c42986810be6255c49c885107265f0446f48b990a60a94be086810be600dc00d8081010a0b8445c8507305a230a45cc0850d02021c42985890de6177c2f98037117227cc49883a12e9522e602285a72a1a42cc1d081c9123522c695d88b1301d21b612e911c90a700dc3408a1308c6277a340c86d006e214c15289410d02196c02288b919ba1de492548b990da00dc15289410d0222e40e489e513f922e601b886d0be6214c152894114421b4c428895f008a0ea41d290c090a700dc43688530d0217cc12a825912b600dc02080450726257c1d483a51c8921b6429868100821ddc43688b904ae39aa45cc68110a61ddc459c86d008a432a436c041008a4d5a429d7930be600dc34083a5046e192494888ad0fba50244c3485185ca523239bc3a5215d1a0601b97930082011443d88e88be70a9401b801b122617ccbc989088be7006c47780371226162448185f303921a022f9c9a5006e006c48980430082011402385f30e6e387c2278f5c8e6f006c4c588fd0b12240c35d85450086011c18282ff10a22434af188f90d1a23fa2f9c01b006e17cc4894681af8222e22f9c041008a011c72190c308a614b4862444986063192223c395088b0e844a74037806e118c01b863b0e9a010c02384450d021b04af1899312d226e44d54445803623fc222851d006e1b4c358976f126a225a222c0370cb61cdc3a680830102021404384470ef6325c36585df1322118c22280b4888f010c02380370d82578c2558473088e5f6c2318992888f497423189aa888b169c96a4037806e111449c86b90036242432489d326ca225c8ec844724c6267a223c01b1212010c02395e31241111601b8445165e1ac44e99365112e476466644458d9e006c01b89090c92010c02395e3133e25a44dc89b487d30e6431185450392111c8e884452822227c3ec83e910d911162228453259e17ca223c3990c46214c42d881910d21f6c44e82610892504201bc9e5054a26f44cd801b006e111c45988fd24e223d2459c043008214a40b6818c888f266c22388d9116622a43c2981b11a522ce4638043008e578c46d88e2888f266c15289bd006e010c02384471256481444b91d926fa1b4c36d89f72bc6265a223c2370c92188c3948545088e0e64478886d113e2ebc45948f1886e2472223c2370c921ca4997924d113e10dc98188f1088e474448e48f1a65e227c3ec82370c921ca492684390c4609840e488b3ae52249201bc623006e23c446188b312a923c696e93209167151432486230e5208dc4b99331113e246c98187d910da0e640e491d107d3111c13040378c46006c01b88b311de22e448188f1134a0e6490281c904720b9444f889d26061f643f4885723a250e412f982b06160c341f4821d02825fac92249cb8da61bea4dec6b70d7224aa4d2c01b0086011c36986db121a578c47c499b8082011443d49798c9a522a4a7c23b17bd1d461cb8750926b47649be492b93ca24c22b8c6290ae1248659788db8da64df2465c3a115d115c602280470ae1221e92b976e8d8b3d442a08f968a0f23a42c488d885431f6499c401f8c76197a00dc2a10a0e010c023801b2bc61b0400f89a50db61b1444389df119623a499289bc919722b498182a126522504a1c8597298a282c2cc939d1425221e00f8507008e0a8402195e3134a1b6c36288ad10ce2184360804513fa3374b2085750b7218ec2cb85f50bfa184c505865f1396221a362c2a10a0e4aac3a78a0b0c764adc509401f85421b0402380432bc64ca400f88db15d6185c46586c508e612ac28e87390d7222f4498823d0c6256b2362c2a1003e1b045758617008e0a8402195e3003e232c99486c50e761cfc35c892b0a42249246dc01f0542011c02195e326521874465932f0d8b480436292dd1185232e283889f112e219c8ec92ab11b6248431d97db301e232c1ce823d2565248615092b72e46237a46dc50711b6266c99297db1409007e15080470086578c283801f12424aac4cd935912f1248602382a10086578c00f86250d824ca42838045115a22a443088670f0a481449089350db619044a789312c8215b42ba8597127217d42fe857d0cbe272e0f482b3075e0aa24a7c62505424ca435b920112e5007e31282a12652141c95b8747298a165c00f88ad11521e149028939126218ec35b9681265d007e00f91f912725f6c490401f93e25f6c4cb401b93d60a8402380432bc6006c4c98cdf08c6267a00dc2a1131615149948507003624ac4d586bb003e18ec32089d3256e)))) (q (q (ReplayFast.packedGroup 6 0x11f2090c6cf024124e636794be926b1b3ca8943218d9e0c82471c47111c5002e026800a926314bcb90492b8d9e52c2492c3b32e4d248601596e4923b1c9ca03491b8db64ed248bc7272db5244e39496a4921b0e9494347e78d761f9a484c6b92cb9240e36996728c171b4cb3a46078c0e182a47fc6ef239123f611e925291f30064218822f25bd23d6af5955c91e31b3cafb48ef81425a9a419c0e3106523a6851919f03363cba46dc78523fa0b94a8385e506f1236635b8558919340247958197213d22f60b192c9255d1dd623884f307d101ae035898f03bb116c4f4406b80d6116c0ee42c3841a4e3c16144eb80ae015446c41dd83ba01ac3ba897509d626240118021004a009c2319769251d13aec0e88c883bb01ac45e81dd09d6247c35c88c911af5fc445448c980b22854955897b097a23da0eec8bd0c4601ac29288d70eea116c4a583a311b6058488a860f03ba23241cb981f0e7d07760ee9519024e041c1e3818891b748b49c288c891af01ac45e854d0eea014c02a85250f0214e4793900703460ea48cb48bd89d624fc4c444eb88b601ae3ba897100d614e423c88bd138e238c05a88e909d624fc4f144eb89be1b4cb9988ab10ae22b423c864700b2015c35888db0df6165cb1b89cf0a8e23bc497941509d6254cbb188d691df0d2c35886d300ae0154158952707520cfa474c47900b2015437884d891c7016402a84f30dc61362461c147028a1bea45ec02700fe15541f988bd09be13cc05a86b328da275c46188db8da654dcb9948c380b2015c2cb859b0b22273a45ec47900b201549df868f09b122e61e2833e80d7016402988b900d6231c46d976480d70164029805511de3aa4071819102723acc2288e1702ee01ac7c947758a6e22f44618775135a25c4983843b11b6231c471928d115249b447488ef80b201540cb88ed88ae4002474c9ad0046008402980551d520644759850b02de11ac23689952f1e5192471c05300aa237e0cd81991d51236e02c805700a60f341e2918b054e0e9448047758eea015c02a88db00a601544b589890a423c9c8038197034642741e291968eeb1ddc3ba88df11c624fc4c186d312fe01f403f89750bbe5e942d391be91c70e941d188f72402252a46fc05700aa236e45c853f118e23661e283cb067d231e02c80531d8a115c84848c38a6e27a44df898f0a3e22e245ec53700b2014c45e97652382147c4b548bd8a6e0164029976512e122e602c80532eed22ce19986ac863f1b3c18f48a3829e57aca53485385ce214a436c25927250dbe00c836e90a71bc4a1e428188320a02428ce631d021bd473c436d842609ec1b6473787b2104c1f5463d84521ab418a94b10aca177cb08864d0c791abe20d803f01c605143c546818072034c3c1436786ce520a319d7470a6917ce37287208b131bc429b84d28ae3023404585dc8a130cfca14834287d31b04253431b8836108c8d1425f8c3608dc15c825e854b0e4c11c82e503921aec310889f113a225c98187d90fd247dc8e8825f30560c2c186837f083e08640a08baa85431b3c18d42878272051474e4281807a5162043c4632ecd021640092bb108a228c28485e30e7d020e00c805525f900661528018810317d4302827480ef3aec142904a808f3cc4022d1a1050a4412021c0c5073e3c4a00cc043003225f4231896e8087006422e845b13a5010630b9718806f066c0d18fae803b1b7caa3401b8dd60edc9824019806e00642c480430ef201dc2fe8041008a21ec02180372e1650ec51488ed12c61ae40414019806e0064b858a26803300dc2c4970b003a0104022887b008600dc0238a2911da0e64042943b075217f42ba8a0103924304020804510f600dc47681c90036245c11b804314520e64393808100320324766828707d10216020804510f600dc47686b501090076020804510f600dc35785f32e1623b400e808592c6020e17280370036245c11b804314520e6431287270082011402389e5140207248618e4307d2114c3a09779113e0a04150401d8be65c2c01b80830102021404383a9003a15c44f28a028ae30104022887b006e23b40218a290732072486090cb008a00dc00d8917010200641e490ad04fe0324766401d8082011443d85f32e1600dc476943b0bfa49441d4801b122e08dc0218a290732189435786970d1e00740428341040e15c4500873b113e4c0c3ec94392672165c15986728be700dc2c4d70b128d010e0218b868ab71baca0740438eda010a283c6bb2859010e2c4803714022e1c3ba8a270d661ddc50d85a70c2a006c48b863f010a021c2ef8043054a251c28388ed2d5e0acc1e4865f10f220642ad8449889232ba283c01b0102011404282510572072417090b2806f214cbe08853006e141c44088e28a0f17cc34082a50c661cdc42980370a0e0ae40e48b2f0eea22ca39bc939057222f2319c68110a60a9401b8081003602141708041008a18cc49e88bd0eea1a3685a886d1cb918ce040868100360214170803710a6010c022863311c61dd485a8f7106124472319c5f30d02214c15280370a0e020400d808505c2010c02281c9216a3d5c856830521560efc39b45078102006c04282e10b1201144f888d913ee24c415c8775216a230c88e403790a6214401b8633261d00de01b8851010a1a042f9801b0102011417083a90e6e) (q (ReplayFast.packedGroup 6 0x2a9c3a3837685ff2c5c591891b12d2223c35b8641165e2ce44148b3e85f712cc55f84b50a5214b43ab84710d5611ac28e86b905f6284448d862326ca508444e8897073a47643a785e70c92220c56582e527022db217dc4b3157e14a4296875709061224238846b0d2a0bec17f86d90db64d6c5e98bd10b72492217fc6b90a3a19e417f830126ca227444b91d925561d3c2f3864911060b9438a858f180e1d1c564458f8ada16f4a628ac48603221cbed42ff8d7219e45e893650ada225cc008bd485f72afc23182fa85fb225c949936885f712cc28e8abf27a6225c949942b0a5214b43ab848308e2122c34e846b05f61b6c437936917a90bee28e93d3112e47642aa86b90cf2247417282fb25561d3c31b86490e2a163c18c853505fe0bf41808f8285ff3d8417f90c68e2b272456342fb8a3a24749e9889f2606227430e86b90b2e5f44572830105f63e1c38a8f72957f50ac25984b50a521224238846b157e02d2572d39b19792afe28e8abf15ca2c6cc2689690d6e18ec594856d16592b9635c984d26c65dac44b4abf979e49c45c94a118cf61b6c5eb891ba6b64f22465d6d7141121be3bc92e28bd70b9465e44b38a5214b434a846b08e212d42f584b310de4da442288af11965f6c9ac8bc69197118c5f8486f88c63052259c5290a5a1a5423584710eae12d42f58489091621bc422936917b2306436d856d1812151430f84b3115622a44659539182219044358a1118121d5c5928cbd05ca2dbc9008acd046e444c53c48cb896a14a4296869508d611c42f5886f108a4da4bd4486f890611c434e86950a5a22bc43784b38db64f04259486f915e4aac5fa886f17d912ce95584830d3a1a54296852909663064608886f8b7a3362259c6db0ea60e743a792ab0d5611ac34a852d0a3a21bc420882f11961de42598ae527025bdc5ab48cba6b22f2a2f5c51d016a2f8460186db087217ac4208845105e22bc9d192ab0c7630b461988738ef212ca414c5b72e7912d6294852d105211ac23888cb0a3a12d445588a9115e20bc93687870bd6116c2f584e10a862e9448d88728bd74cb460144b5a6b22ec49ac851d174a1b4c3a785eb0ea613849e18503109621042a1882f033212d2465c6d317b22f849b48845115e5ccc5ce48298a5214b43ab84710d5611ac67d88292856232a414c51d10521ac4454878526c520a635886d308d6147455f88290e9e225ca384abfa6b214a45cf482990521ac436984e1096a4f1c9bf875291971ac43698b0f179e500444e889710ae47648fb8cfd16c2232c172839525722afc146839d2cfe2f4a67ed37d24022afa67dc51d08d64f5267bc0bb031933cebcb84a699c308fc8884be781f22f9a66fc0f72b7d337601c80dd25493336026963f082e4de263cc13d082e12c427448db872a236a446c4390c76223493149fdacee22b2446d827115920062f585e72eb11d260b689fc8e370ed43a99291108a512a370c21d30511a1631896308c57086c63c43b5915e1d4c45783b52521178637085b90d7e1c721dac51f0e92191c2f68685115e603c31585e10e9a1c6c40085010a6e22348cb83b516b11d26457980f0c56178432394188c5722bc4508521288d1786457928d0bc218ac457927f17864adc66645e18c5622bca2985e12522191c5e545e1915e514c45085210bc118ae3bb871b0c561d2238dc52d115e514c38d851d114217869468753252219ec2f0873917951c6e28e88af301e228466f928d0ea64a4433d85e10e7233745e344b38dc225e42de83f50e36137c2594cdf915e4a4428e88af1142178466f94450ea5337e457927f0c8e2f0a66ed2b72f052bf65c08afd2872296a666d783252132be0a495f0992f0d141508c7b843e5b42632c0a5017d314615c96a08e571cacbe24c4daa7e2f7e4ec943a975f24a41ca894c95d706d40d985d09453185ca3197da944f171c3374a138c3a284a510d0e521b215e485448938dbe1c7a42fc89310be4d6250ec0ef05c1286e38c83d6939348045ab497792ee116c4e44a138d6e15721b6c03d009e55941b64a0b81ba083497893928f8f56dc18487c70f4e254a502c20d0c5f0c14a794019803218ba501c0191899174600c85d085db00641764a01803231424fec0192d11190e00c864293ef0064bb8489b8032226a4f9c0192d7d27c600c967a8a37006428d447f803211fa4f5c019269527a600c969a93cb0064b4e45178032145a4efc0192aa5276e00c93b89073006441c49d980324f324e9c01928a111ee00c847a938700649b749bf80324d124dec019268d26e600c9300936b006496f49af80324b2a17bc01905ed136e00c84da9357006493249a58032487a4cfc0192445266e00c9216806b006401a40958032025207dc13d01f5265e4cb8451089e44a24cbce57089639524c9c25904aa38424c8ce6b04ae432a220c0af0881262e39896fe930f195c32982068f2b1edc3ca497da63a068c0cd8fbe9067014441940fd80a203f24b9c72724991d0e36d874292df1acc9d049638e565b6248ec6b712391af631086bc85030144140430b8d720c2a4afc6251bad256e30189da92af154c91d495584165252415c6b110551f9e1c987e68c171acc3054953826e53da4a7c0f92b7d251e0758a1c80c30a5c030400784ba001a4a0c6eb306924f61d989d891fb0ecc47e447d85e6) (ReplayFast.packedGroup 6 0x1a6499586a50d220f141e583cd036a0d0466c809524f65e7a2f9c7310e5e382c2f983cd079633fc3bd86f31a0d34260da80949a0f36146cd8d0f19a20c1410c894f0282526a67fc6a50be6382c34c8c69079a33641e583c50c0217e4339870d01da264c1a0470d990a36146cd8d0f19a2373412c83050282201a2f9ce0b18fa06ac38683cd18d233641e586a50d320d0439886010bf21a443978cff0ce61dec27985f29a03087c04a4cff836a264a66cc7310d3218042fc86910e5e3364339877b079613dc3904cfd86c2025266cc6a30d3210c421584d298fb382c34c86a5078a0f2c1a14c698d461a640a6815b09ad1c36634870d18fa34c419d833318e132e6080814b190312bc0994c7d98d234ca386cc6918fa060c3868c690786428a386c70d18d231f40bc832b066e426471e904f20b2404c8318421009e0524505825920e531f659f909c98d331a41e2817f237a14ec8e04c6982fa05fc1e28e7f092e2f6a386c03b007e00e4634870d18fa32040be8d91078a39fa640c03b078a3e8425f95e898fb31f41e28f9898fb0534001810124720ccc640817d18fa1232640c17d1ce11c36386810118d200fc65c8c81211257d48424cb99a6657d46954c818e1a04040a5803f000648e4199848c8e1b31a401f8003007632e47a58f4d02a210b47a88f55097e57d438684fe98d300ec29d8cd9190231a47a7921330d63d4267dc57912ed31a601f80030072052c67d8e3b18d238f424f833307fd33ee0a5800324720ccc0c18d2f091a421a640ccfb02fa05341999239007e000c01c817f190212347394cfb807200ec67d4cd9807200ec0808cd919f733ec1e28e2499f70f140c08f9c99b3040401f800300763d3c9098cb91e963d4466c849b29f933662678538997b099cb534cb5996a32f410d820d21e132f665a90e70422442a65ac20f043a08648764c9fa1e608348864c5d860a0c2485c4c5b9c56113c7f84c4f8c2214449d34c37a99e1cda60ac15105d9304e10e96e0900f5b2c1ba87a9100e0e6a4f5c2ef13d53046884865d22ad302e37684d8981357941e7964b045e15ba603cfa72022065c7584c01980206840ca819f1d293006646819303223a82459c4b911652b965fc8ae503223aa25fcd01315ca3b12417c82f1dce384c12e8eca97db05043c84bdf97b639f42258e7697b7113c22891ac97b3085410c90b48d1b1a344c8d35713212f5e7488f41033a3cea17fc23b05fd2f4eaff925728350de634f86970e3a17342e7809484b70e5c11c862504b60de245ec51f087222f25e8c6b925612f3e11e8b938a9a18c4308475184721d425b0c169049a4a141e2818a967f14ec84c4b398c4a3002591c1bb03bd2c7e34b86ab09452c7601480c89633050418393aa962f00ecace440781d25a3c2034b1583720a64217856724660f74bc24b13a9fa552a587c7272e492b960c98c9e9597023cbb64a6788b6299a564c1c10b292b1e2318882958b10842774abf81d6025254fd0670a82453a53dc5672a55299631d9786945f1d3429b918a9423015402b833e9393212c2a1499380ae089404a49698c76192451a491d837a079248dce67111f223c12a825d1cb1223e65a8e48910f2b4c22e8ab691071174531487384ba21be2ab867890d3023404982e0909f021ca1b482f93263b3412b8e14905b00fc01e80391c8d20a6aad81e7059e0aa23fdcfa9032e3aca2dac557083e16d23abc3a5145d1d061d28a9e8e2b0e7c55546fd873a0f5233cca7b08b629922b6d0c122720c1c7be44b58746058c42744b3887a10fc01a42eb85d607821f1c3e31dad122e10c92ee88d71ab425183e700050dde2cc943885ff18fc43442fd8a5a50ec2fe91d285f7113c717428d8cf20bf41bb82fb0a5214b43ab848908d61a5428e828d091630145b8862328562c9c35c839505ca1d0444e8cbd2d76302c609882905fd122e14682fd05f6120c24584b326da2114450940128562d2c971877908c62d22259c6b926b9122e146867905fa0bec5be942b16661ae41ca9342851b0bf41bb82fb0912122c34e86ab0d2a14b42948c1d18764db4420882f10ae0a345a687fb18be48bca3d846309c20d2c1fa8c5d096a1bf2146c2fd0a5a0bec61d8529183a4db4420867917220ddc3ab848908d61a541728cbd189e12cc62f84630d6a0a3462e882918b512ce2b684b28cf31a743558bdf07524ba225ac5972f865cf462742fd85f614a4296847108d62f6c5f18bf905fa2c6435c8c3726d10bf623882fb0a522f6c2968bf917c6122c23582fd0969179e20e83ea896b11c435594010ff62fda1bbc2fb08e214b4294837717b62f8c9ad8bf886ef0bec29685290dae0ddc05a8c1b26b6317a1bbc2fb090614b41bb92e318761de4259c46318b90dde33d82fb0a520ddc9ae8c0486ef0bec241852925c61de49ad82ff88c6305a17dc4710a5212cca158abf05f60bfc36d935b161d0bfe17d84b3157e50ac25a848908e211ac34a85290a3a0bfc1bb8b0f0bce2c7435b93d30602227444b8b21105e47649558873163d179e2b685bd88c62c822c7ca43072e2bda1bbc51d0a521a542358471091212d4259942b157e0bec17f86790d6e223c1bb8b150ada2c4a1bbc46b0a3a12cc55f86790d6e14a434a8471091212d4a1582fb05fe25a444796530c8219244168377166e21cc59a43778ada))) (q (ReplayFast.packedGroup 6 0x15ba6f2d26928ea196c7a8907320b2379418282bb2e02119c70b4e3d88ee11ccb8d440988120efc71e4eb1910e0ae45634e3da9223ac22d2c65b0baa38f42d290649d471bac284440988123a8a089c113135510261e1840905965654758cc0717f13abe32d85d51bf6021c7c28f3f06ea3e32204d42b0cb61dc40c3940b08123a8e1d883ce88130f0cb5394d9005a00acb258ea309e21ba420496029d4703bca6b96410c6a3a8c755c869159613fa751c7310cae4f8c34d8c649d4333d47844cd18dd6334274ecfaf0cba3ef22b7c1b10f761e8c226856f02353a66aad97ab06313a4e2268e929cab013472a4e958bba175411596ea9cbf038c21192ee9caf00fc0718e5e991b013472b4c01991a300475781a31f49339e03e89f28adf0c14673960a89bb06440cc902e830f0f9c0018495085a121424784970ee21cc426e80bb03120ec40c384ff0dd25d34a5b946502dd061e216849509ba196c3b883b1017a023c0ae83cf030e0b2c133826b29de15bc02d93b1040e0cfa749ce2d0235366e09f8d9a9d0f19747554da99b523f5226ec3e700061254242848f092e1dc43988e8700f202e415786e9031252dc26e974d288205ba26ec6e907ce000c4c5875f09ba0f6c4f94e87891e125c4df4e83860e1cba564c7310bea17ec3b58513075a0624a5b971a830f0f9c0018495085a121424784970e62497c11786e72932194c9088189137e177c1c794b704ca09ac1f784f51726061c1c28ac89d03086c1098219196a42f2063c04b013200e43c780c70f320ae405b4e67996a399a739cce90069247648e81e51ce3154c3564cb58412558c65a4e67842a08748594e5f88364bba72dc3052159373e7a2865d1ea51c36386865d1b9d358e10a83071ac51e7e10c8681860a358a063c6810f3e031a72bc051009e3f2a72ac04f00963a6263ecc7d1c8738f48328217207d31f623290930e1a377c63e8a0f1c85392672f84512291391e85d821722a5390e2278fb69c7b085410e90469c77522411397072ca938e602b8221012938b67168fc106123f6264dcc9b060a0c1c8204e35842a08747e381971da938b618283071f8538ae77c81991d39387670e901e9c4f331c05a4bb997725652710cef5203e06747eb4e1da0ba06447eb4d939b263a6c6d481990ebe3ba24bec97d1e2a42040cb8ffa9c2f283c708804b1d29384e0a08143229d384601d959a98d308746344e0f88621c4c6af877a9c0b407488d8375224935966b289c29bf7118c60fcc1f016937ce0158df1805e05ba6f7c39f109d37b610795f09bcb050409f81371f61316e0cb819b18b516c6b0e816e8b57106c1f545a58b6216ac2d28c3e9bc7113c05b80991e312afe0298abe9bbf38742278f4a980f3004603819b03323a4a6eec423082a46da6edd61d017d376607180df1c69375e07180df01b2383a6e9d0151d9206747df4dcfa0b63ebc2118a0e9b8f14fc7934da9832e3bc26cdc14502723cca6cac731026634bc375923e99a34f8caca4c85990a3d5260fc5a1183d2fbe6688bef1d050a0674b8eab05023a8a6c9c037032e3f4a6c7c6b72685061ea4c8653030e00d26c2cef520ba065c7eb4d7d93d20f920c3c0a519d2061a6b5d32f0d6e51e26b4c13b1e75359632a96d69a130f5c0ad8d089ac70504a7883589ac309249a982aa910f196c23188869abf1774a4c80949ab318d46324d4980b2109c04a4d4586ea213a697c73102661d6ca7e4d2b80963a8a693c25710dd346607b812a9a0f106450740fb809a03ea67fd00f032e3cc267ac197201533660cb8f3899a3065c0cd8f369957065c0cd8ff8990b3cec0cb8e90903b014440e40c1827e030263ece271c72107c5074c69884a56aa5f7c1991d0d00169708005016d2ee61e783d707661dea397c14117dd1c367a98a0f1f7917ce31886bf239903262f980c919a2150429f8df1092637ea2f9c0c90be6382c38685411be21c5c38383bf19ea06646e6470d9b3603242f98e0b0a8237c46dd83050e1a33d438394ab0e2603d4b988e048e1b36ec182813f19be06640cb81910f5237346558d0f0fea08b490e8d848193032469947078852130c34cc15109fd17ce38385f30192382c398872f1a66379429f8051082a37ec34c83c91b3605145dc8e05043a1c325dcc66d0e261dea34ccde5082a014435186991b0a2ee46cd871702ba124c27f8cd109ba04fc386820d065a35a25dccde5082a014410c81450e1b038c249848f19a237645d5844f1a1e05ec64247078be618040648e0b0e6217e43978411085a10c438386730ef61bcc27b8717243201446998dd91c0a366c071803f043a479a383c5f309e2032470585f3079210c421692191a663764702853f007e37ec6cd8145043a20cc3d383c91b36124c6dd8bb919a117ce0648d330a8237c2064c0c91c160f341e283cb1be236ec29d8dfb02ea06040bf870c8193382c2f983cd0e0e53343898e0502b6183430085f91b0a19cc32e83c51b9a31f463480c919b207e41544cd98e621cd457683a3156103260458dcd0d4a1a6413c827f1956032401496e298fb183430087352a4e4cec1cf890a98d336ec6e68d850c1a18042fc9601012a321413980e904b232ac156827f14691c1e39886010bf21cbc27d84310e0e1dea2f9cdbb0be631f40ba8e0b0bf21ccc39a810902de00b40b88c690d46) (q (ReplayFast.packedGroup 6 0x2e40e086eb07620a1c3ae818706b90a1e11483b10792061c2eb94d90bea1814a64827326ee079a0e0c0b901461dc4398942b0cb60aec3af87590eba061c0e08499090e055c2d18287079e52241138e3b0d5a383c16b93ba850f5f04aad891d0b2a0a1a0e0c65b28561cc43b880a301720aec3af8759030e0704294849109060f3ca4482271c761ab421885dd277652644dc84f50a650aee1d8942b057602e432d877129b20b4418bce99067d0b4621892a0850f4dd42188e948447595418b8e708383028c0c740f3873e221a05cc77103820f24168875d0eb21d7c05187310cb60c6c111852d0a52124c248848f050e530c13681850c6a02e49c69201274e229c32e883e81731dc4111848f05a207040ae865b0e621d643ae82870146124c0c28483092214b41e4875f01e602e427f9623096d088e0518771038205741e482d10eba1d643af8223031e062c08f940b064a13c429784b7271a4804bf244b787921d643af80f3134a0d841a482ef2c3a1bfa192c65b0e620a1c243849902ba0abc27f93710173024c39880b9064a1ab43048dc6817301fc32d826d0c6a0d2435482ef19d227cc05c843d08c90c6e3b881c107920b443ae875901461cc432d831b09261244241848f050e530c4cf85af064a1ab218dc77103820f24168875d0eb21d7c05187310cb6088c0c7818b04da1264243811f28160a1c4cf863519d20c6ca2086fe86371cc4356815d0b46196ca6196ed055e0c94b4a8c00850f0574b2084b7064a16a2111c497031d0706168875f01461dc411184970926055c0c58c3f0c7e07041e785a30cb6023c18d875f26e620b41438c071c6a112c72442878cbe316c143465f8e1a197c9778c5b0a7e3a9a386c04d25de316c0cc853f1e1d18fe05182d10446125c3b881570b46196c0e0808f2dda1c320e0c0a30446124c0c581610ee20b440ab85a3092e047c24384990eba1d643af87312856196cb2093df0aea12dc2cb84310bf6184c1e783e50566497ca4c8d650b2a0a040e08b6100690a062ef80870c7e0e4c563422385a21d743ac875f01461dc4a15865b031e0614248848f079e3144111843124be023c9ef85750bfa0a0425d8587055e5ad47554281831e123c24893df1b3614a4a15865b0b2a018429984af17de3a4c3d087ad1a3238b42ef4223a85606140c7848f187e31442969641044612ecb1a818e8447366c1e787310cb65bb411180eb1fc64cf416582970c6a3234149956d2b4634ec18e8e1119a5088e1118c5b1c6a38aa111cd9b18b62fbc1118e9305021e9a628cddf1936177a61fc0d126e2375a32fc0511a55088e5f7804d0332065c07b82231e2518fe2ef8087110e0b9431f823b0cbe5f2c1bf45df8cb6118cb80408f8862177c714808f0b451c366fd908b089e38fa37fc52f02dd0b46051877128560b440c3870d28160f24b46865b29b25324b20834b09be0ee430c826d1bf6021c44384630cb61bfa2d7d2210b5d2a3e67a8f2c9117169c54746ff816a5c0435a86ff1122222c433878518a216145414c019bf6221c83f905b04f64142386c3bf05a116be2d790930e1a373a5dcce811ccd267e32d854f0baa4c9a2d7c0e51bb10b462d780a30ee2196c1d894d90baa267c1688493091e31f45dc83cf0cb653642ea8c5b26e63c5c2278e188b4b00ec01e80391c3d0b461d882d1079d119601696aa85a31dc42d783b1133e028c232818f092e50ac62d865b29b217542d28c1f05a23f8c79642d185a24dc4b808ea124d20c0c76a45a58a7e465c0cc900688cb063c24b865b29b217542d28465177353646fd4465a12620b483a90471f7a41942328303009a5ff24cfc0a3133e124c0c2499f8146062a49ed6b706624842453c00304da31bc6ba8d8710e634f22d7c0a30cb61dc41d8818729b21b2cb20857529ae17d49f442bb8146061e24b848f031d028e3b8942b0cb6061c15d875f0eb21d745dc80a306bb0d74b09831906910d760ae82292b0e1b2c1ae96570b5211c4192898a86bb1b2cab08e9906b9168e21493548447307c2d18bef035a1e42051c77105762ee40ae83c9030e028c05e8223133e26949d994912c821d7c6f28d931bf632ac74381991e25088e05182bb0ebe1d640c3893d2b2a300445340b980fe10a41a486ab07ca27ca051c65b0ee20aec3af8bb902ba0f243ae940b030e1cc4a3f8c3f04460c9425b94c30c6a028c04680b9055e12bcaa084bb276216bcb95817702de03d46f28bef1b2604fc08b87a10f5a04ac7438dfb1955379674e8dfb1d8e068c83f45af8b5e0aea051d47f017e31940518dc7855a49e225bc54d0d96590425b9656987f0aec3ac875f030e16bc600c17702f615bc1a445afa8fe30022d4c15d2992595c25d85948637105418d45a38b5216bc2d18c3e93cb27941e74c079c8e085410e90de97730aec3af8c070eb2061c0bb817b17713366aca88a6980f524415d8c018ebe229e6038c0088135a9c65e93de8577061c204817702f6028464a93e30ade0aec1df94d90ed6181430191f31c7a144c0b78361114d0aee0c3840902ee05ec15d8c99992a2ee61a1856f8d2e32621d6cdf1049d0aee204817b030e05dc1d68e3d09561b2c32d940b0ee20f0c5dc8c9527c650aca3a865b110e49a46f28d9b1b52197415d8dc70862177c1128e5508c615bc72b8cd91d11371e67a8e8f1b8e) (ReplayFast.packedGroup 6 0x1b2ca5b8c8e981332343b481731811323e31f81d7030d265e67f90a485730ae44cb4c8d876232346038043055e1da4b06937112f9323660380430ed253340ba8c7d885a2f7a637cdfb2149316e7208451213d314672b80029883035406d8e1a987f149428f8acc983f2b5c2918ac2980f0ec4603871900861da4b0692bd3092296a604d60d008625f2135c26b2449301e02186df0d824b6a600c13702823f7a416c82d1ed20c0c7ab4bef991e32425dcc139028a3f7a5d5c65d23412d861b283b114b51da6b1a804307621bac3b44ac98a3e29e2548c29b2469281650290151f7e067c8404a5b8f6e3a8a502ca05206206647d64a05832a4eb24f2c07f00f613fa4c5c1931e291da63b387690c0659124c3cdd3130e3ad40cb8fac930f064c0c88eac8b8b171404a493da06a0644803491d8332066c74f48d381ee281245cc03b25dd22ce05080be907f3c2422b917085d748bc175810682271aa43538112905b16bc1848305215507560ea80348eb706e44c346ff97723a04855821722151b3604994d48b63420c68e8bed196d15d61178abe897709ec13f8eb8862f17dc3048274857711ccb3c979e8567118c22e8ba8850f17dc3048272846717ec9fe41bb8bea5d020c3c4db0b61028e0dd81e48087028c1e580a302b650ac32d81870aea13cc27880430a5a124c248848f030205d41e683c5036a08cc36689931abe08acaab826d0bea17f494282a9097508ce119928b056613cca1584492c820aec2ef4233a8560c5a021c0a3078a028c2ba84f1030e056c02181b50dfd010e2ba80a3008605f424b818702b650ac1598287079a06d422482b309e213ccb2082328e1b0a9c15680570c1e091412484b68467177c6fd823314223ac4abf8094850f249414340438aea13c40c380a302b60f140da80430dff264c19f46cd811e5ab232fc6cb23e91126aad833e8087028c0c3804328561124aad88b88b631b2c8fa8034889315d4051815b030e13c40218449251615d4051815b030e13c41e2804308920634a4881b5079a318439885b10cae04946324449836a0f141e686e908fe5d3432f844885670accb76465faafe16c6a1584bb8bbe021c75888870b5e0e7c62e8f6c8893587c2d840438146061c2ba83cd078a06d4a0584f109e6056ca158449031a4754a4888fd0976010ca4c8d012d6d010e02181db1d4512ee37484f324aa1dac25d96ed008618fe36594ea889306d4a05942b02e64dc413694932d9a13cc22497ab1d325adc021444988e2125422482868aeb1dc42ba45afa15a441c1838f6a8aeb028c1e294cd2766024c03f81870aea05fc24c848702e23a8c1dc86430a6515d6a6693b3012615d429485a98a660ee47514575a99a10b464c4317862e09b2262c65d22fd11fe1db945a88935bb449e82b389765362143cea3067e088410f826c846742cc88d83032215061e3b880a302b6061c25f82872bea042caf5873100621b34b7687590ebe0d04014802f0eba0abca668093079a081c06582328503196cbdb85a7166908ce25f960d00aa0ab409286090c1e585c248847f0a65061ea15873101461dc438383c5030e06d426293e3019a1dac30286030bfe0a04a6c805502b613c404a865b28160f3411982b324aa177c7588f6f22120c1c72d428188e2015424c849702e205f41f280b1140108ce0c384c50ed61814a6c815b285608cc34b86cb23e6010e30c865b1bf6177c427888700865c642318bb084671dac2ff847129b21cc4a7e955d288208cc140942b0892177c7588f6f22120c1488c44498cb6076c42788871d5e37ec224839f22ca586470242818c0a17d4a15816102e609cc140448395320e5452d4325860a1cba140c6190cb63ac42ef884f110e0a0471385a12e3a0e4c1ca8a90830f5334aa580930dd6175c017810b130e0d02051c0a3064a061c0518731064e1bac19585d70c0a180c2ff8c710aea06242488483294d15d61938109187211c44c584911ca250ecb8d44b7806a136c1f244499bf6221c8a2910b04fe3bfa0c3c0a3030e0c9625f960d2c5214cc2948188850f1c4cb2b41878146054402a942b0cb60a1c3b8832508e213c426281870932125c1d8873129b20d743b582b3271624720c3c3b1030e028ca1582870ee20c9426284f102a2015432d94d906ba1dac15985f526ee07948f781e6830f028ca1582870ee20c9426284f108e2054402a873107ce123c24a818700060d74a5d8ac9123a06f460493ba864b0544b2b84ff012610b4168802f02650b46b2a86cb03c50ace38982d0850f0ec414387710cb6536415985d50d965c342ba42b3850e1dc405182b30932121c19284c50ed6195c2ff964129b237ec443865b28ca5ffc427432581460acc08f96928637326c7a18f4706063d22159c325014612440a882b30d361ba46ca42b3a856177c192849101461dac2ff8483050e1dc4302852d27c65904a6c815100aa50ac6ca84f106ba0acc94282bb863637ec15d42b38c3205841e782b31bf6519414043258146054402a832509e227941aec9b9079d0c96b02818886370c6c60f81c108be0e541cc8a508637112446990bc8577112486442878146061c1f38003092a1214247849702a21cc46ca84c52e9a53f4a32971a83835fe4b518c40830f0f9c001849502a21cc43ad88b31a5d02e609f8baa814750ac32d87710146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x379c8be8e352d921da44588f169bcf058441a8ddf1bce37c471e83e89be31dec8e04de782065f947584ddfad921da478b82e507460e5479048359be6119416c862d1d361a543658e9d24aa06ec0f1817701264fd212dd5110eae096c41a81611af2213cb8097091e8a0b9431186b91bcd20d612d85390eae4daca88843f106a3a5472d817702463d0a41ac77b230a0f764279701072a5c2212dc1610a721d5c2398e572a2235e48bb9073028e096c36593bf094e4edc1f881772c52048c8b789af1bbe3fac41a8c7884b74dac1ee825b01690f7630185fb0ef2396cab383dc84b735e46f88d7904b6383a72bd36b0c0617ecb3c82d90466145c0bb97b51cae1292799c0b5127e1b1c75093bf022a0f9c7a48f332ec222b49818f472a2a2ca433c8f4b87465d2a7a4cb77165a29fc3f38c2090831acc2d3863b2ec251f4456834b10ce547c1e745eb97c62df46028b33184e1b5c23684390bd621042854f4794ae2be48e88b729e8b2b1c53f4f4386ca221417889f32dba538c1f689b904d93cfe1e7866b07a53cde1e783d506ca1dea799cb7d150a2ccc3f38c269e5b1b9482a4df19be22df212dc3a304b53c86601874317c13c5e5988523163535e678b8d7907324bda78bcb3115f20e5c5224d7995060e4c5bd425b8da6096a3c4c6b905ca1e220d2cd7903493c4e1338b929dff09744034ee9827a3ba277cc21d298d3ba60a48fb09dbf051409c8fda9dab09fc13d8ede9d973b2c7904ecda026067c7dd4ecb8a823b0a763c10907525c6a75cced31f8a065c8224eb1ac523022757c05b28664852564c52515913aae1d0927c9d4f0b64316887b04e652d411f81e29d373a6c750ce3d094d3a7631684651cae129474dc177020609cc121816e9d334fecb224e9588e60fa269dcd3b17913a1e1d18a5c9b8f371c1d18da994b20e6457d4ab1956236a2740ce870a763a02749c6cf2a493a3e790819b212d31a60a48c689d1304ec7dc4e879d0214fc83c4cfd86c633f23abc53908ed1d0655a83a30e820e643ab4e81a31e150483d4ab587462ad273ac4152be139ce358943e956b0e9455a4e718da6542437c4e698d661be272bd5290ce511de23b8e568bd71cb42f54e5984721caa23ac4751cb122c617288b09ccf34ec61a4b3f967e60e272dc6c1277d39668ba854120e1395e72b909c88eb14fc23a45b5842e16d272bc5412371395623985158a721452728d1950a7a420259fc53f0a76426a23bc53f167d11d629d906e83ab4fe40938c3d0d5611dc23a818f064202840ea4e4988b62d72723cec503463eea71fc53f232d34361d198132a4532a66868d31032632a2558c3a3156138ee22580029c6b30cc2918bfe972f17fc2fb8b970cdd38b68e897cf061938ae8da91c30af2440a70fcdf308ca04247394e1982c6300a6f8cc3b166637c45424e178c4a379a707cb7b14ae5ce45a9425b8ea622a48fe87851c1e385c46d825b1489385e59895231505383ebb98b7a9c0b10c43394dfb8c9a17042c64df18d6237a631282e51bcf08e43c44de59bca06640cb8f0e9bcb3fd40cd8ea69bbf038406d8e589bb310c433b4dd38006107c2098de692130e7c4844dcf83f20cfa6e6d2bb2461303692e92aa95ab47a4606873c95630e9455842a5913e0a9456a4dcb8a6e43726e3c3a3171136a65c5839f15d9366e6f489ee85274cf4149429d853a48d26cac4f109ea587269dc4631a75226644c873e9a6734cc6ca819f03423ab26caceb503463eb2699cf151ff606748184bf993d2580a572c81b07f91fee57287fb17f1146eb9b851a9a1f343c699490d976230ec4868ad69b275f7c8514d6b93e60d0a6b2c6b124c1357eb30907299370b9c64d4c078d8e301a572c16115c934f630e8d6a896b148425a4c7786c231da32fc4750cbd11fe375847e839b082c0e646858b9e1a123adc21f0eb50b0e02782c2859b1944166462b81ca18aa158c6b90561315e35a8c5693ef1bb44fb4d3b88ba2eca697cdcb1a1a06546984d0f9b9a06546874d2ba0a63f3c0cb8ee4806f415c01b8e9b03323aea458c3a311613466c11909c916322c41bd4cb59a7233e40cb8cb08dff32d437f4d018d821c7267fd4cb226933d606a80e11ddd339e6478e7b1957113c8d54c9b99ce4eea648c4512d79323e228844b1ce918fe2fa85fd0551076e0ed863e991b3dbc32e8f9e98df446432e918298133c9c84e8197200d301e9ec947e9727089c3b1493d9f023ddc1818f5e8e171c2c3bd44b389665912342c1db0d0920b601d93348ed32da42918b7a8ec70bac0f34761927a4272373d0a3206e0644806460782ee261a2d7c0d901ca3bd2047c08f00865892288ca8f214110268b5844f1cd10e0e10a820f21510a2e6d4905884d704fc0a28f7a811f1da40478177191909961459076811f3234a488769191a05ec0474187905a16ba047cc610cb6010c3b48c0704d610c464680a10e62023cb53925f04ca590c95e86530dce2e4c36585110c0e10241c194ba811f196c60380430ed209ac64680a1011e02fcc178570811f301c1358769191a196c0508c610e62279404794d70d9618c437394b72d66061a135c769191a05ec6038c6113ca0abc3b48c8d0142583439888b302e630243b08763191e14cc288816704d6010c63793b309fe05741eb426b814209941354c6f98de37ec67f4c8f98c2) (ReplayFast.packedGroup 6 0xc2a68fc09a4f15046a54c758006153463a8d431a4e36fa633c0e31a3603746334db1889e000a652d5d318cd324e6498541194908a600183e70bee154c114941e9b33038c0728d1a9ae3000c1f397749adb000c01f92ef089e319a69fcd53041635b2694cd21028e36c266dcd711b32084c69f41198232336a544cfbd151234a2651c0510096328a7e3c41b00053f16ad995c49f8708ac96c4fc19a2e348463388731a693ef60a481471a3935c66cc8d7099b734a409e8cda9f77376427f4fb9a38a543c19f86ef2de93ede2bc899c938f02d44e3859b139d3626a1a8d890cf11a662ff85f70d313ed603f807d1aed338e6718d1d0276336a671c139028a338a7d8c6f11d26131c8e24faf8c4639ca7d6c54123293ea633198069f4f04ec0a28fbe8d3312fc34c4fa589b6129a70cc7332435327e70c8c9e8a17142c0cd81951d69381631496868d33381434c4e9d9d3a0d0a7cfc33f27da081a655ccab20653e5e8c0853b22f51e561b086eb0f293e4e0a68f7c898b131488b4f8d8ebe0f3a41ac83523293b7e7818fe1033a409a744c4f502bd2fe65fc8edf1d1241827c2c219042642da7c1c53329a614da3cac79506913e0637883449efb04cc017810b2a693cd661e955a9db73b6c79a4f79842220726b4cc011ad13dde01d803f1f21367ebaf8d9f06393dd66208e0f1c813dce2388ded280a135263ccc791cf13dbe2fe931a9edb105c20e91a49ed7161cad24f698a7a5ec27b1c4e925a211a27b0c47109b121be8c190c722d2246c4374edb84f63b6a7afd0f5221e09f47814f5d8de21422052cc5509521a440524ec79d8e45da7abd03b2096082c81e4ded8d1e1a5426b45719bda161c2b84ee988423d5a5fcc1471dd11bb63768bf89eb7457c89c86f522c93d360a081451e993d5e20d8423234d170e2e1969e8b8b01340258e9e8b87170c2e24c5d98ba3d6c1818f749db709fc76d4e678456077a32cc57f0cb134ee69d8e6695b716842d38ada9ea711c4bc5906a9e9310842684f479e665c02161c0d705853d0e23984a69e6b55647734f338bbe509a790d589165d3c5e0a18f3486db08341b642618392188413049c9a78627225ccc45b08c62e62766c2390e5a5b02763c54120e5289e1d08dcd2f6508de3948649046e49da390c629144d17ce4d783d08b9b1afc2e685f3085a1c82205c0330815317e36084db2a7d2d2e3588b4b0d72317a755c1611d55256e35886f68407080c4ad4eb382c24132758c545161d11061f084409d5f1b2cb9e4ea18d7232b274ed69906913a6e2d39438815710fc21e80ab00691d0e172874288d71a6c2354e998db61874aa84e8fa65e1cec3128678961f1ae45874e5b82ae168a72bd1ff1d5538f613f828521d52eae2fd86030cdd1a7e367922f0d3e1c72293c5271d3121065d5912685172104145907c9ad728446b54e358dd60ec41e8834104421e526e8c0991ba1388e01d93e1129d3866107821921dd383e62080d31d91302601c821904b230225f6c21901ae2fb26f8c6c12a7e1d8e17787629bdb10acafd89928ec727641c843158ec60c540f34de784520cfa6efc03b0072388a235c6930d521a9c23543ad8452077a056c0ad075934661828dec9957150480a4c798a82390261ecbcf047a55a2604c0e508c64b02603d2d321452b161158762945f1a4c34d87208b97037410c8a2e8b93172c2e48094921b40dc89a8e7f1f4246144869158945f09643cb886c921b253ca2b886c916317ec301867290830a2c76648358a76466a0dfc1bf0522093a3c9ce8f231d1c3e13d820d2ad5137626e81950f251376817819b1d650a2e14584dd1f511c1638787050d591d5e2fe86050ce517ae65e82670056592a285d0151d920684840428b832a06447fb41d583aa096e35486930d4e1a8434d846a83ab075417e81d50a72096c0c581892c52301c3fd425b85161d5c0ea97bf0a16040cbf2962902ee04546f98161110202d4baa893f0a72474cb03825b0c2607942f58f492ec222b445491fd1162210441a8c0891632dcc33c975d165120d61e1891b2cee19e2285d71b02224a0a145c1d51d321d5c0ea97bf11025d540b095111e6507560ea928b03aa276c29c8757051646e484e81470a1605dcb148e7b200e036c0d887bd25ca31e48d988351e5a37c241ad629200e39ec84e8eb10332465c1d58fe31d5e32aa3b4c2412e09142e900818f2b2a30247638d1885170a2c09381d5051658a44ed85390eae1da40b096c91e2e20d4285839920e63fac0cc9163075659ac60f450b97c2300c36d846d0872142c42288af26fa480460f483595061d862918a748b733c447fb819720f90a2e29c87570b720a2c8bb90731f06051c0718421018206c4b0587bb0f7a1e8c972844d158a3fac1a68c39227916e60ea835b2fa50a2e3ab81d50ed2063c29c9295279656540b484a502ca276c45996c91e2e5a9c60f8089074a04cc14583a9145e24341cc8a6285170a2c02d92151d5e38d43b0865d0b7214423b4d11303a91d863bd8d9283ab07540c485390ed21d8481590732c5206447f5476983aa30f23b0c1d5031214e43b496290ec11da63ab853903aa58843b48f17072a38646ef41d583aa096e36781271d4107563ab81d504b614e46bc917d2d921da478b82e522fa1da40b083a323e23c820eac1d504b6058429c8757106a)) (q (ReplayFast.packedGroup 6 0x1a662fb85ff0ce655c46928a7e835b18242fb818304e6154c2a6846f023a153c2ea85970a3a17fc3548675035a2a241508cdb0ce2013c1e78773073a0764364835f16ae237492789ec835b17fc08e854f0a9a17542fb86750c12060c139961108562d141df877303b21a6433881191a520cb4154835b0e8235e40d68d228d33154c2a6846f06b61a6468d82131a2d1a6634c82131aea35fc2a08d788d33350c6938d788ce33f1c633871f1ad90dae30485f704de000c1f3854d1f7907ce0f982878a5617dc349876d0e8907ce62a811d00060f9c2ff86090d5215342fb854f0aa61a4c0f98019030209cc1388699290e079433994dd30c909c630485f7030209cc08e86a90a9a153c2ea82290642229c63a8d79139a09c41e595a308c6292a114c6a90a9a154c38b81e483e707cc2fb85ff06d619ca0f9c229023a23040f98c5504520dac304854d0bee09bc1438185114e35c44e6854d0cf214340b0811d0ef6010c54a93f114ed0a1e0bd86090bee09bc62a811d045223040ae8287097e0abca3f80bf0052286a143c17b28fe2fba114c3d706d63154abb8dd3168a19c41148287017605ecad88d991aae233a338c5f70bfe19c41ea8d250762047459786a9064215342a795050b6a5edc706436b98aa55dc08e8003007e15342a784310baa35dcb08869904121b3411583fb19c633b425795a31f8e1e0c708881b196e332c1b5845b29511db63b6853691833e343bd43679f8a0d9a439d599079224da426c66f1b3d212ead1831d1c051c5e114922e86cf000c01f8d371a7e0d9a1b5c003007e0d9e07192ee844704742ff854d0bee153c33a85d51a4a37d4597411d823a38ec111825b00050476111811d02fa3182111c87304460d9c38b95cc86cf17dc349874510e61824354811d02ea49cc1b582232a4e06040bf800307ce212c917984f2b92568c4a288c1072e5dd2111c11d0d361a4c439884d1266280c00183e70bee21cc08e86090d5215342a98b35125e1c4c1e28b41044605f4139941f24660d9a111c00307ce1a6c35386a90d421534349922f04460c641b34b41823a17dc304826f09e63184299817d063f0c7c6dc4b35926621cc38c8717023a3184acc817d04e124ce00c811d10e61a6c349836b109b23e442583cd0e39212e1e3811c86d704740c0817f0a3a137c2ff86090d5215342fb855304e624cc91781e52b4635c41b587130ce6220408e81ab0a9a153c6bc877103b2150c426884b0f0a47649559505166a2d0435b976e86d704740c089330bfe17dc33a817f0aa6060430482730a9a1aa491781e506d524ce30485f704e61c5c38c8229126521ce08e84fd8d4e1a4c00183e728910c7e001854d1c06320c4398d4e83c736046b3827d194d04761b295cd063e049c5ff811d1406078ca4484fd0e26000c2a687711812572429b8c831c06353c4398db89813078c27e83c3063e04740ab83650d5203bc27d8e3929052ffe18f849302390c7e27e836503c6613cad187790d520c7c7a344fd83c615342a983650d5213f415094690c12611cb828b3a89fb047427e8493125f38ec6ff44fd83c652241b284fd2b46247c22d892e89fb047427e81e30d361a4c1b2871d023a10c44d798469287000c1f3854d0a9e50d46cd4937862e24ce001854d1b86383464488731aa516d66e18cd50612354a1afc54d0a9e250c4999281126d078e0f18c61024e078c630854d0aa60d7c0f292ad050e047c05d89aa86bf04741af87130e2e153c2a884f32fea078c3798e3b1b32000c01f8d2d1bfa365cac68de11a9a051402885b48fd7000c01f80e3145e5ef49608cbe83c70474249811d06be1c4c00183e7262a366438b803f0d5215342a785530aa21a4c91786ff2bc65fd43f581e503c64ab410f8251050e2e5405d803501ea16c4bde8a2f197e57546694a1b82662fba3f5c11d06be1c4c38b86a9245e17dc2ff867306d7568c7a3435f97fe18242fb835f0d361a4c50d871d2b3209bc3a286a918124aa4939836b1bfe14fc56487eb1a2d0dae001836b089636d2604d59902ee09c25ffc35f0d361a4c50d871d2b32060c13849cd84aa0964635435f98c2286c34d86930e3a17dc304835f04e608a4138435f823a13cc34d869314361c741af8a1b1a4a1a4c2ff85f70cea1d1430486a90a9a09bc190817b24e614a45ff89cd08b62eda5ffcc2117ba30cc5ff8d791b1d286e50d811c953b000c01f8d311b0655f4517c13f028a3302138c6090bee09c400183e70a9a36224e6c003262e354a467cd3719aa02e4689411d8d420474235425b889e31fa08ecc5502f2096c08e8fc10e3d231600183e701c6349c46282152b011c7e6d88ca48d87328cacf8b94823b1b0c30486a924e60d9451786930d361c7c2a68553023a11bc1508881078635e46908d05032a369208ec36518aa1b0c0c18a2f0d261a6c38f866d139a572408e89bd2b3e1aa41e194828d873f1c30486a924e60d945448a2f0a9a17dc2a98d99153a1b0c7e08273194a11bc1508cdb118a34746678d170fd6346c45f8c08918b3f1c001803f2b9e349c04d825d016e1e64294878f119e058c4624fc18306315254ec3651b323f1c62a8a89145e000c1f386090d5215342fb8553030609cc23782a119b635b446a892d2ade2a74181977499df15046774fbd9a2e4c643f5867886d70dac6bc4d4b862e) (q (ReplayFast.packedGroup 6 0x5b0a349c00319d119ee001966c8ce3000cb0a448d80061232308c00315c11826001961687ff000c1ff45ff800653f22fbc0032ab917c600194408bdf000c9f545e9800652ea2dac00328c916c6001923e8af7000c308455780061ab22a9c23b26cd154600195428a9f17f4302866e8a9b53647a9451b87de0782285c6b11d3113f600193a52c651376c08840e88d70e8c1d28ab287f718ecc0c85f087b31b541ec4293a46a000c075829287b318e42bd43bfa98a2d5a1b5c4371d990d9e578839f171d0d7e20289de86ab261c5488a0486430c8426e901303423b12190c4dd20f90c7e0f486c8863b0e8c5a74317873a142a16dc3950f110b263248a2685431aac28d4295869635a2143c0b31c1d006609d801884e305247a6425b8a46497494e867b08721a0cb7c8502845300e450541f383e617ba111c0a3105107ce2f4880083c704f466640fb882e03ea0eccc3f183d06b63b88b60823b4af452d41138c4a1d4200cc20f06a9001e10a8b18800b08545f340039c7600140038003003205f412d4019800a3182003c005023a000c1f3854d0a9e154c003807d00ae01647da80191a5a5c3c69a89cf13de2b9c0f08be90a4a283200cce3b000e04740898019095e279200cc11d1f6a01646e9805507f6015c0248005000600fc6788d671bc237f409c821107b215e45728782800f38ec0018005000e31840ab81ad1bfa0f9c2a685f70aa61544349811f024e00d46fc95771bc2113c63f8b0301761d2c6da8019194e079422b9227176906b60028d2d01c60474001803f0a9a153c6d685d5052a10c40d68d810cb658444c982090456365c6b38145009e3f1c96093872b1e09e4aca81e2835b047462c41139baa04747da805900ae0154002854f1bfa359c6f08a471f6d001e350846b000b14b4002800702260f2cae641138c12001400386a70d36044c08e807f299a4cac0ba86a924e614a40bf85ff172e09c41e087670a6d044e27e80078a5a17dc2ff811d000a3ed40d680070926044c0ec867307924fbc0f941d9823a1dec02189d70233116c4bf4113823a3ed402c80570a9a50ac9568942800f17dc2ff811d000a3ed4003867302260f24ae64007800a044c0d6811d00a6015430486a90ef6001c3af91f302320f240f9817917dd046602a8119023a3ed402b804900a615346ab899f18a233bc0cb8c92835b04747da805900aa1a6c353854d0a9e4cac4f29413134626644ce859b1c05044e08e8fb500b201542a6854f1baa55c44ca89c7116d001e6ea811d1f6a016402a854d0a9e26844fa8a07306e22da002c11d0a9a17dc2a78693035a0014003818302262fa43a28b3b2b6a0c7a089c00502fe060c08981272b91001e296800502fe001c30485f704e6044e0d680050032124c09395931af236e2003c183000b00140d681d8800b060408981ad000a001c111984f062e0c7a111c1ad000a0f2470441d98006113c6414113835a00140bd811303b203bc62a947f2d4e00a416e8d952d262fba0ecc54d0aa651a400386a906420474425854d0aa651a41e483668227001416c81ad17d2001408e869b0bfe38249f2877a800f04746d68c54800b000c01f86090a9a17dc0ec811304e6319c114836b114e31d44e68679000e107c42c82230aae196c6358cbb059204fc3ef80052af9001e4e68d5119a6321ca338213000e04fc7f48b168227076414381ad00060f9c354854d0d260a8491786ff063a08a418c825117d205ec05d89ab0226315407a82db1ba62e541af865b15390d7e6e98c55023a000c1f3877b008636643f585b0863b076415085ff0bee05ec33995a30c1217dc13786a9245e047400183e7262a0c746c38dbf1aa219c412a88be85430a1c0d6817b077e34ba0ecc1ad0a3a04742a6854f0d2617542da91cb0d52154c2a686090bee09cc2378321023a153c2ea865b000600fc34d82a11ae2568c66d8765079e07641ce8d311b06223c1af8a2f083655f22dac11d0a9a153c2da822b0bb610c462a45b58c1217dc13781ad02f651fc65442a180060f9c2a7869329ba315214ac11d14bd0a1e70481ad835a04742ff86a90bee0a1c0bf83c7309e48bcad183cd07820a54337831d1c190a56354811d0d3615342a785d510e20d02143c52d003206b414381f3030605e414a9489167624d416b82cb019a26f214ac1ad00320a1c0f98179030616d424983171a961aa41508d71151235e44628ca483e716d40f9818518aa583414a41f3b09e21dcad181f30786047400183e72ada1a6c354817b18aa55dc3618671063a0b4c54583408d3300a4b5346719b7e34d46ce8d5119a634440718a2f042a388a2dac11d0bfe1aa42a6854f1b5a56d42ea95712d0a315459d8183054235e46b84287803206b414385b5030621ca2dac3c90bfe17dc337836706b652221b3ce0d023a000c1f386a90a9a153ca1a83210b6a56ea143c11d00060f9cab6869b0bfe15342a78dad2b6a17546ae957108561b0cb4283bb10e22cec1b381831ae25d3c6bc41f3823a17fc2fb884c835b0a1c0f9817f0359088e08e854d0a9e19e4c1b888b151906b60f9849303e6060c0bc80190a3a06b408e85ff0bee19cc33888c1044519c62fb85ff0ce61824139811d0a9a56641b588a71ae227e44e686990ef61d7c38b8671028e342c6a28dc88e2f04742a7804f11c223ac46e882b11c9) (ReplayFast.packedGroup 6 0x9446ed43e3804232f2187c2f900aa3ab40938e9112a61e9c40a879b0f4600ec09c80191e02016478f80571dca009c0318f791e620f8c76b830f100e1e2ca5c8f190f52015c772820d013e009403e81e128d209444a28e1a900f016478f807b00fa32c420984171e323c942b394b30bd10f8e17c80551d5a049c74889530f4e00ec09c80591e3e015c772820b1065078e02a81ab0c0d006602a8ead0032078c1f188071d211ebe20984171e32125c79243e3824e078c00c805500b2248c378847109b2125c2498f191e560f8c2298e1a87c701540be860683c70d2c012807d05f2529476b81df03c6099c78583051d220a1e0be83d683c7078c1f18e9083c7386c01c805700aa3b9410780591e3e3ab43d7849302fe05e4792828703c63ad23d7ce1b00320154756813b10aa3b240b88f0b1d6a03fc09587af25c221b40cf809f07823c5242ac055035625f41d8806a903b064475a43e3860a3c2a00cc01905f2015475680591e3e12c479284af069600944f286f30dca340440e8f19092e538c1f1401980aa3ab402c8f1f09623c94257807b00fe13fc02c8f1f082a015402b834b067e3ab4772820f0276018c37986e500320d143f982e7116a2154952481d80aa015c1a5833f1d5a016478f8ee5041e04ec031803f103a00643f9827710ab20cc2d783c11d91207601f80591e3e105402a8ead0696015c1a28ee5041e04ec010802700c63c2c1818ed7248a326c06f85af04ce386a403d45f269d1ea62aa87368e0b083c466463d8612254a2c3c42102921e3205cc18b093e061204fc09f20ba02e40be8e5d02fe268a05cc09f20ba02e42c38e211fae407c0cf9127077a443407f8f710c7a3974aca911d05460c1464f94f28c7b3dc404f905d0172161c7eb901f033e449c1de910d01fe447418281b329e63dc404f905d0172161c7108fd7203e067c89383bd221a447466f87a70f3603a40298209193e2f6410e8067012a0a8c89b82512bbe16ec5624587813e1c1482e457f860a526c66f447d86661ab2206c57f0819102e2158f6b0b0e102a07dc4d30d96016a05cc0b901f63dc40d58855221a4474382901f129e1ea43fa863c817303ec382814d1ee244748ed83d1065a407c89381b5103a11f402a8cfd082243bc027803b1b1644d40d095f5025a1c5c77a912f028622e485a830904165b2c40387a70d1a02e495248b9917200ac06548b99256557c2b58432903b407c8938133005206840658ef48c7b050431e470582e639740ba89a28c7b0d2c18283d113560d420d7c26d037608cc61e40fb835e03ec19983d081f704040a6923902fa05fc72e91331b1603ea0d7c101029a362c0bf9133064e05f472e923901f71234229912a819f1ef41a68c22817352442d740a7843a207204fc09f2266033c2288e5c813f06ac04f8e1d014e05ec72e40a7813e06ac70e81791ee206ac04f8d851c3a3f5c053899f133a11343d187bb03621504897848f0171033e04f81ab2922361205cc44f2255027e89a89bd225e15044de912f117212bc266912d013e407c05c8f71007603ec20b8051133a033c97740fb81b6035472e94911de9033e45c84c7013e407c0678d8b01f6443464f821d17b244dc478812f0bed03ee45c84cf098e13346c5832b065a0c9c89390ef0336082c1088ef5216a44dc382863d011a4dc205cc051133a05dc0bc8e5d226600e406d853d29be03ea04fc9bd225e22e4266912d082e014426384af133a362c0c981951dea449c19589ab01723dc4400849f094244cc895853d007e134406d899f013e397205cd12f082e01444e381af0171271e89784172bd926ae19b8c9e9173033c09980891172449c0ca819b203e4dc477a48b9937a44bc2108541019e04cc0a79629133a0cdc8778c9f009e038c45c8f70819f042480f81931dea040401480cf08fa26aa4ded1352c1a57d425f901f0052064c77a80cf13571edc29c49a388a244ca4cfc0d1019526766c58147028a04e409f912f221a3f5c7b88999ac520cbc19384990972155a07dc41701f6134465c8fd6928b037c6f14943825e1bc427a84d691db23b475449378926062a499c541229924be19384d691eb195491e436988620da404a48eb8d2605ba472c1231d1123861ca8397145923767859077032640b246dc3032fa1233e2d085991701231699b9397135d163e462858f07320e5452a48c596de29e41c98b2491831b3c4f5943a85130f4c1eb839d051122feb1491da8eb71d6c49c434f81ca0d3c7a448b7927e4f6433c48a7a4a25522451c6b10da65bca447c3a3072a51dc46d8897115247ea282c5210a0917ce37186c109f311c42ab44f78ef213dc27c85f291170d6c7dc488587920f1c4be44bba40a4bfc74d4077897601da429c6b12a890aae7b782aa8dcf214c3734877842e432a439c697068119be31485c90cdd21c630c8627152d2166238906a90a74e646c9400380063862426c0031f61212e0018fa89057000c62f4829800637c218ac00306291c1600187049003000cb1747eb80063a4a3efc0031c3d1e2600196328f07000c6ac47818006313a3b6c0031ac11d9e0018b128ecb000c58a4751800631923a5c00318991c7e00188f48e2f000c45146ff8006214a36ac0032f0918f6001863c8d87000ca5346ad800631c2354c0030f011a9e00188848d43000c500469b8006)))) (q (q (ReplayFast.packedGroup 6 0x14c00c80d900aa3fec129865b09d6462424b849d232a20d4258813d1ec51156013807f255a435422a83f32311115602b90fb041601648c68053003201547fd84551f1e13ae225844f2336060c7374455882a0364507434984a604644c4805700aa472c34786970691094e08c80bf00b2014c02a80190556068c12942ab88ae4632141c0530032016402b845721fd046608c80bf0762263c029801900ae0314141891907821944155428380a601649d4801900aa065c129c457200507764dd925d25561d4c36888ca823302fc8e78119017e014c00c839d09d64a3445688a910c207742e385d304a627fc436876f1419094e3c29303017e01f403f8253050621b42ed42838c8e1ca402c80571bba16444bb89ef0a8a187437080530032016402b804900aa036422b8455200643fc435813b05066082129c6b110c21ca405f8053003201f403f85770bb61dbc22a87c704a63a3a3e3c0bf00a6006416680c51209094e02c8057004a01f431181e10cf25b141298a208edf115c43e45d3817e04640ee839d251a22a43c2807b00f2009c03e807f144a27ec9e9851d0ba618b41f98ddb17bd171e1ce928d11521e144558857115a4c0c32380530032016402b85c70ede28944fd932f0f8e28242c8864d0b2e5a141dd967d11ce095404f47c780fa01fc2bb85db30491dbe36987c70d621dbc73847c780b2015c4ff8e692722165c2c88a0c83bb02fc02980190c52077494d80c51229077631480bf2a5a014c00c81dd2536031448341dd8c52046405f80530032077494d80c51221174e08c80bf0f8e4a6c48841dd83ba174c3e3c0bf00a6031400c476f8b2e60922e9c39d0c52191c05f929b1176044c1d488f283bb0e7494688ab10ae02fc0ee85973061171e22b914a83bb02fc16686b10db2014c00c86f910be256c1a584df018a015c02a81dd11f513ae3a6839d1306514c45487851312260c35888b926c504661ce80bf00b2015c029897902325d948da910309d625ec2bc88ad115238ac98187850b8e25d48e7898927a61adc30e844b0ab104663a6811889d74aac946897a82331f1c4718534817f02fc08c89d708ba25c208cc46302310fde02b80532e890c0601180210ff102fe05f877330d601aa0eecf810de21aac65040bf83ba02fc27583012d1a252a180c05500a60c041d885b886030e7c1dc88f6817f077405f83012932016402985d31e3a117c3b988b507ee281a2e9c05300b2015447681970346231c1e2918a8603526402c8053135a273c498899507ee3c7406283b9120102fe05f81dd08b6278cb6f899526be117405a876f13ad077605f830103ba174c05f830124e2016402a8301119e269c3789602919f28acbee88b98a3a01aa2e9c0bf0ba61f1c4d646ed87464a322e9c45b060325c44c4898f00460084012805506021f1c4b585d312ce1bb4606897a8ba714842e9877913051f1e294806a860326244c7897f0ef650ac471891f12ce1ae42928300817f1ddc05f897f08c625c205fc07900b20084013805300fe14b4be087c72eee02fc64748b5934224c44db486d80b2015c326964e81f753449f980fb0949162e36995370b1521564678b5690672e245a38393152920760ea81711d29204e4788556900f195c1d9920289ab13546f684712f1a4eba23ec33b08f9122e0a280e109151f1ebdd83f28f5f3eb48404655a102262c818463d89725a4a1f1c2a52a0d080637892b3040a12f432a8201049210144fb89f30262513a114c6cb006a0fbc70241e38622123200ccf0b03c63b24114817300323c0402a83bd1a6508a60f18ec91c360f8c0bf8f2b0452114c78c422980aa3ab40f18ec907c605c475a8e1b00323c0402c8f1f00ae3b9403187af092e3c9409e83c7013e096411443e39c36078c76480191e02015c77280551d5a3a443e38ed707c6201c95688130c79201e013807f100e0fca409c0dd1025201e74880551d5a0be44a987a700ae3b943e38ed700323c0409b81e31d92016478f80630ace3cc4108841919ba204a1f1ce1b03c63b2400c8f0107c60be4403825910270f1c04f43e380aa3ab402b8ee50f8e3b5c1f192ac900f01547568e1b12a61e9c3cd89448f8f09743e343e39e320154756813701ee016478f830f8aaa30dc08b41e3861e078c76b92ad07c6386c62088071d2218f42278f188c7b015c77285671e62084431e480780724ab42aa807d004a077c12880551d5a04e402c8f1f00ae3b9403188071e32159c24e84971e623cac792821109623da2403c0591e3e1ebc01c80630e6e2044409878b0f32019c75a84530f5305e479543e3861e078c76b92ad00fa00940ef80571dca01547568267013e083407087a907c63a423d4c0551d5a016478f863d1e32104c507463d80b23c7c02a8ead0ace341c79841e380aa3ab409c80591e3e015c772803d0416078c3d48e910c7a20cc3d347a980aa3ab41f1c1771039078e0f18f1900ae3b94105803d00aa3ab409c80591e3e018c70d8c4104ba1f1c748849d0f5e125c7958f25096214f426841e380ae3b94105803d00aa3ab409c80591e3e018c20981e31c36310412e878b0f8e114c9708e911e5656a40bc8eb483c70f8c0f18e9087c7015c77280551d5a01ec03c807d00fe1ea2187c0571dca0154756807b00f201f403f81271d220c3c62080e1013e0f8c76b87a98f8e) (q (ReplayFast.packedGroup 6 0x46c3d087a70f9a20540f8807307d501be0a88c6300de1bfc337406f80ca330c02f8c630a96151409c8dbd060235cc25c880b00de369c24a8485026a1b0c6a08f851b1a0c1c0e79811243912e609c8dbd00ca330c63185450f561f2c42f8d03199212e44118da7092a04d43618d41000e3632411c109295636ac66484af0a92151c037841316f104e641180651986210c6d3806f101e202c3d5885f1036340c09c8cc890bf017ca4e484398c6152c2a38495090a1b0c6c6821d107307c46ad8335067a155a411c0651986017c63185450f9e1f543d187c31022208c0378da7092a12143618d8d000e350409a8dbd0272332409fd49d1a0504e62a48547095e130c6d5841907f904d6a718033297101be2a485450b55019609a80651b1a318c107806f1ab504d60808c630a96151c2a284971b4e01bc6ad81f10f9e204439b94ab1b5501be19a833d0d590196631899880bf318c02f8d1f027e051c0a28139198636bc6c6899919c9017e02f8daf028604f40a48cc319ca3634193832f18c605fc0be8db318e6114c2468da680bf019402f806f0a9615242a3813519ca04dc66188431ab607c43e781711071210e09a8ce50276363409b8cc30652368c0b8819f1a0520e668180ff0efe026c415c17d18e520a60b88d02826b019402f806f0a9615242a38829193a04d407a81090202340c661809d02821dfc6c687cf065a20860f88d5a826b01c4037813518c6152c2a485472a9652ac91c84af1b560ff441087d303e220aa414c07100de04d463185490a8e03a4b1c954b295648e42578dab07fa20843e988291057356c19683351b1a1ab40a08cc29053152c2a381f0904f3e2c79e819f1e71007629985190c06007429c481f8dde0bcc2ab45519c5e386c0cb8e40802f005cad744db876e136c2a8481d8a7614fc76047f9867e1f7e9d283408f8f09340b492848f2b50ec37780bf0be11dbebae83a31b991d8e2318b6a8b43166c2d08b7e8e971ae43588749a8562c22391c45b16b51c86556845b155d07de0eb8ce1038a07dcb4547119cae605a382c68f0e210a061408b088dc309b41a381730a311b4634a868f0802134a350ce3f20f91a2e10f8de684eb48ac63d82748cdf0b9c36796290f120cbc91745db9266418a2c5d64f0bb50f6637887ea87430d6cba7833f0de258a2158c6d905610af61d1811283d71b641d0945d115a219c4308617088e1ac42d083d92d9e314c2c5890303d60af420b8cae8c9f06cc0aa45c7adee1a2c1d1940c89fb4804367873528764a2c1d485c70242092c27e888a8c8722fc4a045ff8dd65d3a2fbc3a32ca113de35a86d317890e2e1c58f2d1086053443a83650752444c0da920107a221a471c438b90863cb41b283a905de0e2c66484f707561c8a2eec5ff0bed174e1f780348ba3151430e92b48033006440e4201803208021b4c01906d1172600c88c48453006411445c78032230227bc01909ed170e00c866e8b6b00647d245178032170a275c0191055136e00c8762896f006441444b3803217220eac01903a911ee00c8cfc88d300643ef42a180320a8222ac0190965105600c84b686bb00641ae437980320de21fbc0191a110eae00c8aea871f00643a4436f80321d2a1a4c01913890c0600c88f885ef00642e842ab80321a82141c0190c85094e00c889a841700644f941dd803227c20d6c0190a2d055600c9600823300644ed40c7803220e205fc01913b1025600c838e80ff00644e9407d803211ea03dc019138501e600c89b880d700644da4059803226ba02bc01905ed015600c84da80a700640aa4035803200d2024c0190129011e00c836e808b15048c84027a00a15047df402588e216d2011c3b129a5008609d8704803302fc0248045003200844eb8a1f00d606a41808959004614ac45e89b68047287c0298055142e223c4c3893b02fe476a010c05900460084012802700a65d949474019808a02fc029805500d600646c98a93130d006605f8045008e01ac029801900ae01540ba817f030234cc1de83c1193e2f5c04f8c0100f2014c00c80d900ae25c447b846704fa031c7274079818a117c480404780d6014c02a804702ea0ebc699404780a601546c9897d130e0eac1804045809202fc023897f00a60064a4c897b00ae015403e807f0f6e06b41d888f70bba260c2d08044808f02fc024804700b2014c00c83b10555011e1ce8047004a015450882ef0f29011ea4c805900a601f403f87b700f21bcc2ee80471216241c2d08019236e115c47b404780fa526403f80790de61774029807b008e0064142828280f70e7c4ac40798f6e526402a807d00f206b44884079873e2574a4c805500fa06b2023d499008e16844bd4047873a015c0298046809302fc08c8253009201e44c783a507ee23da024c0bf0232012403cc6eb0c9d0126129898f023202fc22a8049024e3e3a024c45505f2046405f8059231a1054029801901b2015c87d80551ff60d24129865b00f601e4024807d00fe00ec09b8953233e1e9c40f8f79254a067423491a1041a082c818852516ea188c04f919b2fa239cc331850d03ba1c844d84455823202fc1a4825308aa54b42758f8f00b2463402a8ffb082a014c00c80d9233e196c2e38827033a11a4818852516ea466c28689b317a2249a2e3c0551ff61e9422644eb823202fc02c918d082a) (ReplayFast.packedGroup 6 0x251c04f848b106e1064986892b230d043609c960d205a043483b413f81f658a209cc0fb2c5245ec20b907700a203ec07f80cf023730e4816810d832a0cac8b340cf9f0e033c8bd409da282085404e40cfa0ee00ec0a392ef228241dc0a381b1019e030207dd07701fe12bc25f84cd22f645cc0a38051082e03ec7c3803b2692537c268409d813a432a07dc4cf20ee03fc6e2810d01f6046c73587170942127c8b684532301046e267907701fe043407d832b02ee459c0ca902c821b371401f803922da39ac2468177205a0654199916681ff036c06a97e11cd503ee8a084bf22f613348b9841700a241dc0a384af01f64d2426840fb829604046e2820f043a085487b9187219623c438f409da28237141078219043a43dc88e8765230d026e02893b722e5025e0db803d041a013c06b80970f821f843f287c50fa207342ce81ee812f085c06b827d0f820b1204ad181011705d4816406f84d21584237406b809e0f1c1de809f0d1a1c3c8b34065820252aa02fc22700d500ce019851a802f11c407d40079b82001c67280171a3e36dc02f80651b6614340cc94971b45019609c9491002e347c003810d19c9017e00b8d1f000e046c672401780de369c0328daf085a001c672804d00be152c2a4815b027e340c07f801718e600e404d877d0f42025464e80e90092022ca4e8cc2812b001c0ce8ce4811715242a5800719ca04fc68180ff002e31cc01c804d01361dfc3e780df00de369c0328daf085a017c04582090f1602542118dbc802f005c0be8cc2802f04fc681800719ca013402f854b01fe00ec2a48017013a327404b963a827f07b40328daf00de369c24784511b6501960038ce5027e347c03280f701fe20a46614065827e347c0fa8421000e3394026854b0a9201941088d03050a327411581cf10621df404c81ec845714ec1154285827e347c1088fd11a0508ae0ba8db28423001c672819f1b460f146e041f5807600e44158cc283db05cc63941cf80be13a209fc4210a8204fc661800719ca03dc03292f8827f001c67281911a0605e46d9817702731144639406580de369c0038ce5095e12c4032406f8a92151403785aa82370644681406f883601ba086c197193902562a5854702ae264c410406f80de347c405803f000e3394026805f0322065c0cc8d03193a368c1168d7301c201d410c820d1b1a0ca46ad406f90161eac0038ce500de1134661406f901e00fc0038ce5009a152c2a4817d02e231cc681809b01fe1df2032d3b71b55001e0038d5b00de053c1958da3021a369c0328209042208346de8d73012a03c407581391a3d019608d8cc30076001c6ad804f00ca36bc02f854b0a8e07c43e687d3084253943c68c7301b2524464e41398336327208dc10d1b4e01bc197832718c61232086c06f0656368c0a780071ab601946d7854b0a92151c2a2841d021a330c080811b042208346de8d7307d6205c40787d3103607d41428c9d0aea10ac6d58c8107f904360328daf083a01bc1958da3000e356c02f854b0a8e043440b880b0fa61eac0f881f5041a09e41428d73193a03ac9cc813e80df001c6ad80651b5e152c2a38d8d041e07c43e78811027201bc6d341399b1a001c6ad820f0a96151c0f887cf0f8607b466181cf1a8231140328daf0faa219409c81351b79073e2a58545060e073a0f6c0651b5e36342a58547000e356c10781f10faa219409c8dbd0f9a1ee43e792e10296046c6d3842f093a36cc0f68d1f02e205f46818c7300720cf4117822b1ae64f3c6a0433d8a96151c0038d5b041e07c43e9804f00ca36bc02480d10b0d07b602f853d03da06c46b980d1066b08bc04a41e3885e543c0f1822b0ace1b943d9411b8a96151c0038d5b03e21f3c40880651b5e01be2a485450bcd001e0328daf18c615242a2832d066a0cf46c68007029612346d3841d07d6205c42481391b7a01bc478855708e21e22037c0651b5e0cb46c685450a920cd419e8c63000e12346d3841d07d6205c42481391b7a2044405803f02960cdc6d1805f1a82085408d8d1f081e034403a805100de36ac2668db6881f08944cd8dab00a21aba08dc17f02fa36cc2298c72800f0cb46c6833d066a01946d78cc3188a046c3f78863000e369c09c8dbd2f46103c6a041398a8e151437a821d084a16ca003c065065a0cd419e8c45198636346d78c630a9215141f3841d07d6205c40587c90f56001c6a083190d96155c39284730a6636da08dccc31b1a36bc63185490a8a1e8c3e18811000e35040dc83190d96155c02a811b0bce369a08dc471198636bc24494e11a063324050818e821b15242a283ea80df0654a268d0280cb01946618c630a96151c0378d1f021a125424286c31b1a311425c872f060e350408d81f11086356cbd18dbc82371f3c3d1960f1a0658346db410d80de347c0328cc30a96151c2a28da7021a0cb46ad81390e6d04366d3810d023601bc68f80651986152c2a385451b1a12e431e86cb0dfe356c39bc1f10f9e1e8c408960f0e6e340c6d584c32c091bfe18c8e831a8118f66d3810d0972318c2a585471072054402f85490a8a1f3c3e688110fda1cdc1f583571b56107c37984c32cae36f225ccc63041e087410a8d5b1b7a350419a833d10250436086863c827308346b983c91b81046e0328cc300be152c2a485470a8a0be4622832d1ab6))) (q (ReplayFast.packedGroup 6 0x84469d814d02ea05cc9d28cc9010206e46f996b108f2144cb0681cf10690206078817502e605c4103840309e203fc2528081066a1632108c17502e203b41a086ab19e507d67ce830522a907be1cf839515e5069638a8b00825305340b891db02ea05cc7e893a5079a01440aa81ed078e0f04979812901da0d0435582f12c9606943a081ef1f1e03ec87d90d51cde5a0c0db879c834b33cc03d4129879a01440aa81ed01e205340b891db1af24bcc0b98fd102c204a41e383c1035638e4aad841103de0b4c10281a52d06371c1d1845f1af60e645ae41a59af24bcc0d280fb1b8e0e8c22f8a50834b292451e92ab074606920f7c5a500c61d047c7914701f64354b418f150282085451680c32be107b60a680f1078e0f0417a928b240259bc1778cc9274a0d041108e392e265e0410341cf87460e94390419f9f1e451c86a80052061056642881591ef642fc8128e1306123bfa0acc15920721bd4819415986ea2d5c2d08a21000a3e8a0aac3cd170d04fe14b8d3282732aac57983991475046e36f889306021c7208bd147232a1bd48d0410d8d960fc4b2a964082171a5435186ab0d3a11c43b3834281ff31ec18c81b907e216ec16840fb98ba15b2076c68f10e503a634786972e260d0206fc46b06cd033e7f5902b033e458a054c3b10bad02762d3863b0c3a1b4c9e98ceb2fa23594429889d083a084c42b8e6901ca0c0c6574095852e48d2045c431132501ae045806b00a3022c0288fef012a3c2c069819d027e39aa04ad491019e022e02f805d1f2e4d2404a8f0b00a23fbc0ce808a812b017c8bd842100ba017c04a9173269203a402f917b00a23fbc25880df1f0e5184a488e6b021a02a45078209013a056402440a984f201447f780df1f0e03dc09b803b009a10bc8c3862b223a0f1c04e88cc812b017402f934901d25244b1d933d1cd6518405480511fde037c7c380f7026e01346e2810d11ea15ec02d855f0ad203fc3c8405d80ba01447f780df1f0e03dc09b81170f421eb49a7405d80be45ec0288fef01be3e1c07b8137009a12bc2589173022e1e9c02e95dd021501760288fef01be3e1c07b8137022e1eac41d805f22f612c48b984af1b8a01cc27786f300ba41dc04a91412e060864107842b223a43dc1c2840b0ae20a444254095841202548c3821b023502560ac80511fde10ac20381551e1639ac0ce8451012901760d580511fde09940c88199205a459c02e938c80bf04e407d813900be0144076413980a23fbc8168139032241da0e6d595030904e6816805f00a23fbc0ce94611e15017e0288fef01be3e1c07b8137009a04e40e6902d033a067c785916707820ef4151809f2282327c0728791022e1cbc208805f0f4d073607d813980a209940288fef01be3e1c83b80e304f203dc09b804d022e1e9c3d181990fc61eec8b381b105360a8c04f90f7041a5ef423382c681db4e34132405f85f201447f780df1f0e04dc01d804d22824c3402f809f01ca08649528277084645b409a918681bf03b40bf80de81ff21dc8c340dfa30204e407f405d95220a8c02e809e80eb03b403a916d02fe46040be84531cd501d624b807501da05fc7cb407581da05c481681391cd601447f7917b095e067c8b380ed084200e40288fef027a013427483bd1076037c04e8074827f05cc816413982fa03b2085d3b722d903b60288fef20ee03b40bc918102ee03fe2288e6a81db0644816406b81fe41da028c0512309017610690f680a301ac02884bf2bea00bc0858e350a710146028805d019f037c735405d80ba45b406781810896460202ec0cf00d6450409c8051030205f48168f8701f245ec02e911d29c21eac41d814d1f2e03647f68f0b230e10bc2ba405d9f0e01740368bed1e16026e56f963a80a345ec067809b1cd605f409c902d1f0e03e40359141029203b48b98051082e1e4410c8215013a4474865916d061e3c4a076c139205a03e406780ed00d645040a4814d292210840318791041208744cd9186813701ac8a0917b0292033c0a6813f22e61334210812d2c5203d47c3844f22da026c04e8790827f01ac8a0917b0292105c01c8051039a4a943d38139205a033ca4e8f872c5205fc257813e839b01ac04e810c827f45ec20b8051007245040a48f9709a104e606780fb82e639ac0ba8451230101ae06783bd22ce03ec785806b034240b208dc3c7223901ae07d8f0b019e371438b814d2bd63324b06817102ea05cc266832d22f63e1c8c0917321ee050c20b8e6b01a6377c3478dc5078e0d84035809f0586094422983150ad645b207dc0cf01f6552c014963a81f7033c25f84cd22f645cc1e383bd082e046c0bf81811f0e377c0a180fa8237033c25f917b099a45cc20b84af1fa240b46e2871723023e5caf68f8702fa1284735845322d90436227916c81f7027c73580dd019e03a46e287170d9e0334b1d81af00560eb4196806b21ed033e83b80cf021a45ec29e918101f6046c2868633076214d208dc0fb2c5241dc81681932e2a3c2a086d60d021a3644b8a410dac1a2372067d07701f6046c086917301f6033c9db949122da113c73540cf827245ec210907701f603fc0319629019d04e6086917301f60544b1680310265043683b8dc500a204e40a8960d205a04fc7c3803b021a45040c981952bea57ac7859167005e00a4085833b0aae) (q (ReplayFast.packedGroup 6 0x523456983af0446260200fc52d04ea5efc49f86c706ea50ac043801f116e3d2c594401f8c321b4c35985a7079a24b4522892904720f441e98819260621e4448801f2a7a0afc37c43d38c761b4c39497992a2a2244221927487a311cc2388b1b111a2c421e6c26111050f061d78066875710dc8ef95fe83e71a1c34481f284eb09d4a15940b05fa0dd4be097bb0a5a0f041d58c27150a098459943ab88c609d2130c2390b4e0b941c98e9b07561af442d8161022a1f6c0c680b304c10f062318b7c84eb5e4ca15940b05fa0dd45c58b492f825eec29686b505ca2a5c4388c3518924bd411c839304ea305c29383c102c204543f3427596922a5c1c9823905ca10e428f827487831b1c2398527095605841f3837f2ea215721d5c2e51d3608e41c9975287371aa4337437591022e1c3bb8e2686e3118c05a436f88c6299a183cefd1d1a0c1c76941e18372087c63d974903c10d9e300977e862f0e5c035431388da2722188c6610cce15ea187c62723c100ce019803485ef05c418742879c7a3b8c13d8ef0806700cca0f424b8c1e09341258414826b0bdc33b4057862e195201fc03b007a00fc7b28f77026a159ca1580391c4a17ac33b8056826b50ac01d803d007e3d947bb83191ece04d402b805b1f46164467d8f9480af274422e896c807f049c1888929007a00e401f8e4b050e015c98988d100d60e641b889dc86235f044ee806b22262eba01fc127007d0a1e0938311007f24a401e803f030605dc08f806b2c0e0a1c4ee91ad21d22ebc1cc89c129ea23441f780bb00690c4601c803f1cee127473e803d1c960c4c143c06b2c0e27745d7811906cd015e188828707ae00e40b8817f00d639f45c389dd175e015c1b3c52313510d0e0cb8ed686230a1c01c803d1c960c44a12433d913a22ac9e2433584921db433882ac86571aac4974329a9220a9a139c3cb00d506be11e82730bf206ba18ad84521760c2489d430f82f20752180cfa1201a4564469910285ff0a0479042d1a012427c4648199045a466a163d6e720dd0b16b6497ef0991071616181c52e1614e20e2c2df038a0b0cb1482d300a21b9a0e2c2c32c52124cbaa82dd05b201441e483c30ee614e40e281271abe04a46bc41c585ba055c16f82d300b210c416187730cd614e433283c3079258a408b84870932124c16c80b100a203240e28129067e547447587fa838b1a84b14962126d6040c30781dd05ea049c98981c51d7249a42888d5f039e0c0cc1e42c389ea13c402c4045808a41f2151c80507350a463bd806a850b20747654275a55e4afca17426584720e5c0b192090a0a0dfc422867f1142257a115d209112e4a4c28242178e3622a48fe83b5108a171a108c535051507d6b14944d030907be36989fd24b507b61b2806683c71de41b280b107ae0eac33b40d783c6035ca8141e39dce037470a41a581ee18ba0cfc39d00cd05660f18c4482ab1cb417f413f8776221208bc6cb022d0436049810c81ff087c07f411d8d66483a08dc3b10bfd03e6238894280cf019c1e840f384da21ba078c04f1a3103a6360836e81631b943bc83650b91019e1e98051879a019c39881b30dd6589409f811d0f1257ac1ec83cd00ce589409f87310dd6047430481b3078e0f042d883ff0f121edcb85855b0bea03a414e86030c0a0e2402880f102fa05fc0b880b1275e082c1f680791af203e46bc884f1e6603cc1ca883281e30f1c033873107821bac09f85b103660f34b12811d025a1824af5871f07fe046c3db970b0ab617d4074829d0c0618141c492bd00a203c40aa8175030202c410583e5066a0fb41f78079262635e407c81591c4d047603383c707820f3463b811c82ab04fc1e680672c4a1bac0d9873101e20f1c1e0810b094e33cc3048c77009104fe1e683c1078e019c3db970b0ab617d407483890dd606cc95e80510d9e1c14076822118f65c4c13a8f7d02fa05cc0c096ef033e04fc6f781d8827f07d47a340e9af8203a43a24067878e019c1e0870518ee03c40d98049021604fc0b8817519e504fe1e083cd00ce04fc0788154827f0f341e083c700ce04fc19f4155819a34ca094c2f524023e7a08bc3f109665cf2033d42b00cd020629b91c080cf019c08b8081079a01440aa81ed078e0f0497980f90e820b4c2318dc681f3467c07c8d9102fe20d207cd031228e3e3c0cf80f9060a53ccaad820f21f5019ea15814d00f20b6416a82cb022e02041e6805102aa07b41e383c100ce06940e7851d03da0f041e68129233e58a425f8834834b147410881a50a4a2d320d2c1a52062451c1ca83050606058c7c790d5183a040407f845524720bc41a041a583de0692108c5251721019e12880670422069455881ef08be2d7a08bc081079a01440aa81ed078e0f04a158d7904a20b2c16c8117042e08460e78067a28e466c818817f03023e3c737894f060a5c7c3d3879b00cd045e0aa81ed01020b2c16c81172856085a08bc14d00f20b2c28e80f1079a07b41e383c1025205f4b1481cf09e24ccc05a8117066a2f7a094c2cb078e0f041e6818d04ce073c0cf4081829a0f34028815503da0f1c1e08171274a3f440b991db00c604a416582d505b201e420882110102085c0e78f8f228e39bc78a803b02820c1406995f1042a087486a91a1063216ec63d421795b230ec5998c3500822df2040c14d274a) (ReplayFast.packedGroup 6 0x43347c4830905fd12fe92880a92e52051c29e81b10f7a4b941d3c421167a13a213dc2ef114e0e24b9484fd076e0bd49eb83ad06c64944054928b02ca0584a1d86eb04f63c0c7678255089a02fc02185f11e1a1b2c29e867914ea4fc422f427b876e1bac3a6819904f60db4b06832d1daa07621b6c2ef0dd61cc475285a30bd2092a13dc0e105ea0eb4126803505de0dcc26f81470a7a02d40d880bf0f721ef440492e5074e09ec1b68e9d1d3e3a5c32a803d04aa084c53788d509c61e3a1b6c133065a04b42578edd082e13a204bc1ab1bca12fc67a960d02660cb4af5812d0f2659341f2814723da025c7878f291da23c6c770841906d9025e0cd9161219e466404b90f889b7427cbfb919a897f44840cd8eee8723091c9c68390896717f42fd85f9298a212ca7c44998d5217bc29c4487836606d408b84b303b60122228c0bd2e09112629b8088881353340288dd883a7173c0e9963082634efc1f780c680630f140354029806200a40988d6a869f47042288e7e82a7448c81791430b9639b200ec1532c5205f40b8817f0cc2125c00e86ab0e05007600e8ce682a758a40be817102fe198424b815309fe595c24c8487024e0d3c29c8ce6869f137c04793b3069e0a0cb54434f8ee62cbc1a784bf17ba500444b84db05064a4c5b2979d17a90d3e1e58773089215cc5db8bad09722efc5839837069e102429288da8abf116c2af4573965e15cc4b7845b185115ce22d8c20889355842248572889b29dc53f8521089919861d8866084cb1484132466182e205fc0be83c5092e57a4bd38535235e47042298e7e826b04d47dd460d8bf21834137407380e60c1434084e50181091e12393d0866b194431483348cab1014605463d886205740244635834606847d5429180a21b8200fc01f052104e600f81388c67007ca394621803e1c2a30cc01f1065163e00f858e8c27007c5a5460b803e3922304c01f1591181600f8dc68c03007c55a45ff803e3a1a2fac01f0e8117b600f97088bcf007c6bc41d9803e0762162c01f0589070600f81c08907007c24145e5803e1e0a2ebc01f1af5172600f92f28b8f007c51145bd803e1dea2ddc01f184916ce00f89848b63007c56645ab803e2aa22d0c01f16b9164600f8b9c8b0f007c5854575803e312a2b6c01f153115ae00f8bca8ad3007c5fa4561803e2e322afc01f1865157600f8c028a97007c4f04549803e2772296c01f15fd14ae00f8c188a4f007c5b7451b803e2cc2289c01f1859144600f8c3a8a0f007c5bd44f9803e2f8227ac01f15dd13be00f8bb089a3007c56b44cf803e2f0a264c01f157512fe00f8bf08973007c5e3448b803e2f32244c01f1749121600f8b248903007c526446f803e28e2235c01f14e5119e00f8a6a88bf007c541445d803e2972226c01f1529110e00f8634883b007c5dd43dd803e2e0a167c01f07b90a760b58454827b04f47f381371efd04f609e8f16812f095404b429788ea143476340f38a6203ca044c14f1a1e0c8414585d70772334414e80cd01125fb41d0414f86425244687828b052e0b3c1e7814f064e0e8605c83cd03e90b3e1699234852f107c00f841d06425244687828b01d649ac1658293059e0a5c0158029031606140a59629074248e4b25849308e2127431a84d31336590220fc01f1e6d107600f8321246a3cda207d491053a06ea205c055051a33da203c2f12da5100e04c80d30f2e02da18ac31512790fc6332866b0d25095e12b83f11ca6095472243f184ba09648574257a182443c12b8e6487d70df458d43e18cae0cd2023cd010fae011a1b7c3e10069082e1b78f448157183c301843f087a5a4410580ab0902155a1c0c15107010f6629486a705e60bc422a42198432493a12fc1c926061f64a1c825f0b2e5314390430d82d6082a10cc1c90c421aec11c839305ca1ffc3fe93030fb21fa48e893393056141c186841f043220b21e9c5470c821caa1dfc5970b360efa1e8c1c910321fa471643cd8de213e21e0c42f1c510eae8e0844b235d0e063728788869f32447309148858f0b1c82f434d8c165434b34834d069d0dfe1d181630e850dee1ad83c086eb099c50e41dd8d560bc408781dc83ef08fc17881f6860f00d403e8d7c810b1cf439f867d0cfe1794042837e85fb150479142bf8de21a6a13ecedb1ebd09d60cd830684c3055c03c423781c6036476241f382ba1c64b2b400d801a528204bc27d012d007e17e97932856007c15f83d10a5a0dd435a82bf28565f04bc9801f04ea098428086d30e9a24fc28f843903e6118c5bf8a590c3e072411b872125860ebc2fa82231b950afe00f8275117a0986bc9942b003e09d41ba97c106f64b0c29697bb0c2616f43b182bf04c2117c53042618c761ca413082390726001c1d58ba086f75f041ba82752cb20f3435a884f05ca0f4c29381610e220f6451a86790746514c45688a9260647f41c0837b0bda0facbca83031ce10fae2cb94c5150d0f661ba91e304e90f4e29596592f820b941ba82750da61b1c239852702c24a7445688ab11524c0c42b91fd2f324f7433c43cdacb250acbe0801f079a0f462318afa879b007c231827506ea0e8ca2988ad28562cdc52585450472244c58342bf9642478c53b401fa856007c15f979316ed0afe00f82750d8e0dd436997c125865eec8e585f528aa2cb453f82e50726))))) (q (q (q (ReplayFast.packedGroup 6 0x591c942853501e60604a488c95258a13b47c9850881e70634b82851d05d6079c48d80f30b92163c2f3840b0db60c4a06ec42d008e0074072810a80bf017c27d80dd0ee6102202fc04701ca017ca6640dd808e0074072842d01ba042e0ba8cc91931037602380e5021603742488529008e4ecc049873101ca1bac3b385a881bb0394023801d085a4ecc0498c95026e195c06e4137808e00742168137192a14cc3b54137808e007421684ab0d9632540c680e500ce4ecc0498731036a5e9c3ae94910bca23f406ecf931d45017e3b88066808f0ec402386f3078a014404f805f01ba007429c879f1f4103761e280e501b9011e02383c5003a01440728137030214a41d88535121904de1d894cd085a0f1429c83aa81bb14e48ac4047803a03940ba8cc906d2011ca66842d0ade32541a240478de60da4664815b02e60f140da801d00a2039464f809f00be0c0410d80dd04b2011c0dd8517026e3cec7ef8c012ae504de0dd8233013e017c10d8039193e013414a8da11ef643cc09b8dd11e024e6413c965f179e3f0c315915a852b096406e82950afe3d9c6e88e9106ae4e643f982790581086e7278e251c5e234c7314047803a06d410d830101ca332437284071cce011a180c3c500be014404f80e506d200740da821b199205d40ad817307520e74136868d0bce102c18083b1075e1b940f185350b920d144b4850f0db6011c34b837924b2165c2558679115a0f9c981846b08c61862235c62311b1102e2358a53072a29021cdc53903590da60da815b01160ce402383c502ea05cc63e94cc808f0f140da804686030c0402f41358ef204d210dc0e502b60f141b4869e81ff467c79781a3201903961de815b09360f2c0288677097e007404f839b08160d9415794cd0d9a0bb4208835b01fe46844208f8f231a039410d8a0f1ff60cb42c995c7241903fe02f84eb299a10b400e80510cee1504271855b08e614a41488c950ade145407f84ac8ab714d467f4541956213ae944972902e605d429a834e88170d9425f83bd0796533421697470ab614a4301964702e62f7a1cdc3cb0f6e056c02883cb097e007424d83bd00be0d9415794cd0d9a0bb4216837b2402102c1cd84e38cee138c29c8cfe881701440d797ab02e602ec1948319065a07fc1a3840b18da1052271c6050b9112fe27881b508f512de0e785c886db18241b6845e893708c40da863c88ff0bd425b816909d50ede1cb8e16873714e48cf40198a52006428a4393943222b208dd79b115a5cb2082c3b10e620d6c08d884d02090bcea7d967f29f20814179824913ed0e462948e548713188c292889886db18243b042ff8a46149458d4121824e14a4367847319e6544417381210d521a9c27f42a38e6604841cd427ba7e219e2011c533004614da12ac5411e49092e10792a2844304b4241420b8a362a8c57c8b3316722912103c5e700d5061ebf480ca82874cbc9ca811c825b0e641c98560820b1d6c05440e1862e1c8205fc63b057901de2b480e1017e2fdc03b8b67057a02fc5fb86471735038653880bf17ee038403b8b670ad250ac5848105165e185c2c28445112e2b048ec972325562faa082c07716ce02fc5fb8569161203840828be50c3a111456083af2ce1041603b8b67017e2fdc2b480e10c461114560952117d6190415840e180ee2d9c2b483950e9102fe05a970b198d01de27e807717ee025e3758105003501de584856922264804538966b1581012e3758104806f05cc0dd401ba4020edc17793d70e62229c1c4943b2516494405482f50c1e09340b28035009600dc1e48acb10d211fc00d83ff2bd604b41109443040d012e1db82ef072100dea1d824d251605941db82f5006a183c92880a92e521cc401b8175079e0d8c02587172bd604b424d83e480970edc17a82ef0dd63a743ca8491012d00de94583b705de5ca427e93d7006e0384025801b079e556c0b8807703b23d1c0c3827f01f501de18a8f46809700dc0708389287609349458165076e0bd401a860f24a202a4177972909fa4f5c375873106c602fcb0695eb025a0f941d683cb065a3d5c096804b091a26fc068908f00ee425c7a7904320e2050c1848e1080ef0cb41e5807703b22a0442e40bf914e0d8ca1d824d251605941db82f5006a183c92880a905de5ca43758e9d017e1e5404b931f0d96168c9d840978dd60bbc1db82f51d3a093401a9251015202fc04b40e1914e0e249458165076e0bd492880a905de5ca427e943b27ae1bac1b987310416092c1b183cb075a038475d8ebd1d6e1ab4b0682551d0a0db407b8309026e0a8a125d25101520edc23f83cf2c1a05c47828eed1df65864745420b871250ec9458165076e0bbcb9484fd27ae137c070801b079e556c0b9882f0415038612683b705ea00d492880a905de1bac1e58ebf1d8602fc03b8e9d012f19542994077865a01dc0ec4037914e50ec126928b02ca0edc17a80350c1e494405482ef2e5213f49eb81ab079e0d841b183ad012e038401b960d02660cb4af5812d2c9a0f948f6824b1dda3bac76c8ef30a7a15e4319424b876e03540cd84bf223d038617788a709fa0edc17a93d7075a0d8c945816524a202a4a1d80e104f6066c0cb84bf09c609341db82f5006a183c17786eb017e092c1f782fe89c7168c0968ff285ff1cc41f283c10bd212342c6919322be) (ReplayFast.packedGroup 6 0xf0c0598fa70002089c0358011159621a41708abf01a206940cb8551130e321401c803d0362017e29f87a8807b3e9c3de87bf182609dc4cb85671e31004600483af000a01441e180b300d606940088f75007a4a8c0cb8c85038a04da01ec2df075e000411383c307620eec02882f92ab64eec7c085390dcd004616f80cc80130ebc0028051078602cc7d3923500a20f0c7208d39000202cc1dd8009043a083c85290532ab60564227908c801301441e18e411eea013400080b300d606947aa8009214a0044210841b2136125c8464011807257c417c844f14f64232004c051078639047ba803901660eec2cb8423248a4e242498c5a800b0024aca800102a6001405983c300d6004401e817b02ee0144071952d18f60b446428d2b0a7e0c14125403d80a2261a008d7cd005632f2002c05107863efc00495950c0e00040a980b3078601ac1dd80510009002607783c300a20a6c4598986800b3d5478980f70c5e087410790a520a616dc63d400181660f0c028801100be002401e806d00e2000472080ef1166001202fc05100220f0c059803d00da01c40008e411a7205dc073898706660cecb1486ad2146426c24684cd1ed90006824821500d60c0c00095b8807b0eeca8780b300a20f0c0089049042a01ac181803d00120ec41dd83af07521724032825d1c82039c0318ec901a6017caf880c30b562384390405f9a7201a40a08fa700be11f47aa40d381de014469c822f143a19a4331875080cb0ea403583af20920854181839d090228b451e823b01a6414c032946b12aa165c3e186d924fe1fbc455835106a6215c0a4895a81a719240f482890fba6052032d0a520920854035830320a60634a3589550f8615e43f7909506a20d4c7d380652711004600883c300d600241d883a91272172407180b3028a08541e1806b06060d443f787c30fda1f343f983af007a0e7402892a30002034c19b813b00c64a94208818711de40640db95e703e215542bb859d26a208bc98880b12901061e70d8e7f1c9e064c0db95e71c6607c4b06859d28de105c73c413b866603ac11680e7163a02e40c28e7f1916052c1ff40d38786034c11680e70275034e02889870aa205ec29f82d080031f0c970830304ba000405b4011878600441e1806b00a23554059833706660cec1c181871dae08b407380d30309061e6aa8193202e0c947b2817702f2392c870848d08a6435a096c12d1611056e2418b0881a7052c1d040119f92065c0c88ed7045a405a004c3a90022039c05983c300d60b2c0698009002208b40a2825100a2056c49b81cc827738bc0c88e328023002405980d305ae0b541e1806b00a200440cc8063028a00f4181821506a21fd4091804908221e343038c408023002405980d304a20042004c3370166034c0a28251078601ac1c18009030e0c947b2400981660f0c1c180d3028a0b6416b82d504a201ac028814b009210440048d5502760d4417c9629066611f41e6849f167e0b3a09dc7f710763554b14833308fa12bc1e690db093e13a429e90e08013051401e830306a21fbc3e181cb28d60024af880d501b63b940738e4e81a7094405983c300d60eec0288d3920920c0c10a80d306660cdc19d9053031a1ab4a35909b0f860524adc40d381660f0c0288fbf0276412410a806b060600f412883510e5e1fbc7aa87c303a251ac2aa905306aa08b41e180511d92018c0e980d302ee39020e9c2d901660f0c1dd80512be2104403c81572136017c20b85d9212900461e1806b00a205140cc8303042a0d443f787c303960044a798c8483330d0c7e4418786060d443f787a30f86061a0c6d04920a63d5418d84dd28d5056e071815b060608541a892a30fde31e46a38caa830f072ca3580112b7e3d9a002cf55202a0014824415b9f92064480b40b387760f0c0598e6300a2419c0c3915901ce3c040c990252c1a0f0c1dd914f00a2419c0598e6300d608b40508f0102f603548aa853d02ee3dec0608309197a42fa059c3bb07860144059815b030e456454f90672c1a06141998da10296040423e914f0a7a45548ac849f07fd061e7ef9067301a0644116902482b70f0c1dd806b00a2419c06d818703621eec970815b04a20ea4a1585e6830f36840a3826b177211f48a7415bab4e02dc8128099045a3c020a9c22706e904de12a8ec8826b16642dd4089a71a0222085cfeb22c6066483940f3a47a07ec6a440dd8cb616f204dc4850a3e146a045c625198a2d6202bc97d2c1a015a02fd067213631a485240478a4a147c295401d836a056c06e80490412533436086f300be011c00e805101ca04d40458175030214a403385330e26074c04d9289156203cc6e7409b82a6458a045c09b003a0374a66815b036a012409b8051026a082436086f301ca0634045821f020e074c08583810e6a03246dd860d0bcd042e00e80dd299a056c0da8049030e0824379804700a203940f381731236042c136844c83cf079c4138d630d02431a0f3d1431dfa068481141d398de30443408c8c831b0374a6680e5008e1b0419f80e507021a94a41409b803a026a0c3c6c1057606b49b585fb03a504de02f8538821739ec89891511f36586c8be40f38702061c1b340dd80be011c07284fb01ba16f403340dd885210b4218809300be011c0da801d00a203940ad84df035622c43ab811701ba)) (q (ReplayFast.packedGroup 6 0xe43628179051500e61828e111c8608745474027802614a4013853105a6000402882111fc6364a013c027001a0004033809105be004c146852905b2014401c83490cc619a425486910ea207d201cc00100ce0c9c2a791f30a620b640288c07040d00ce298814e804f004c0bc849f0002019c1468529004e4bac3614027800201441458021802614a4298401380a25c2c0ea401183360bf2007c2dd05be0f2431e854f2875003616c82dd05be014400683c90cd619b43328935024e509408386a5037a00cc3a883f103090036000835b00cd0026096815a800b04640b681a904a500065488005066e02cc1e1806b077601440318009001a003c0a883a9066611f4917800102125834b0294ab2eca00442788078802302cc1e1806b0bae0c147d04001800201442f58184801f02cc02883c3001e001419b806b00c6002400690a3000a0cec19980b300a2000419b83c320a6083c0358011202a004c7aa96290296040426383ff01721fac13386cb2625004e182971e8023001419d8333075202cc0288001066e0f0c829820f2136018c1d883bb002214340bd80131eea05e485293891eaa10944164011821201ac84f81d5064a04bc7aa83ff02ee128472084532119003e02883c300d602cc0028001066e018c004800d07620eec06a800f007604541828011064a31a41079019220644141d483330676004c286850f031e20042b28f12802737cc29a892b098e155a008c0b3000a0cdc1e19101041e0c94035400f8012064c0598051078601ac002833700c60034008800f1f3240cc8de814b02020ccc1ff817702f239e48dd84a108a646a2008c051078601ac0598005066e018c004800d041e40647b391030212052c19983ff02ee05e472784a117b5003e004819301aa0f0c031800f1e823e84059814500020ec41e183bb188a00440d8853d15263e72008c7bd0f7e1fc4aee83572c7a3e443798fa314f60b64a57400f8012064c06a80b300a20f0c0358005066e018c006800f206e05dc0bc834e801f00141998101029658a40598145078601441ff84cd093e12847b68b3f001d003639a87331a7235bc0a280d50326083c68a8e0b021205bcb0680a11bee322c192803919ae58a40bc84cd1c0237ac29e859e801301441e180011d9232c400480e30166001419b8ee5041e0514031806b002211f40068e911e3e00ec1828e748023014476480e3041e05141928e910296004470d80391e4a3b24031813708424bba008c0511d92038c031822701de060c02482850822003e01f92ee801b130ca5588bf005e592a004c0b307860144764814500c60014000822700d6094416b82671eea386c19b8ee5041e002478f8c151e4a0034748830500e62c5a006d629099a3cba004c0b30786000400283371dca083c1338e1b00a23dd416c82511d92051403580091d220c14a5687ef00c62c5c1ac841908261bcc79894af1e3100261e1800104ce386c01c80511eea02cc76481451962018c002847d066e3c947728417041e04dc97740058002089c05983c300d601447d3800504a20b2c16b826704d2098c004804d0022065c0098293001a3dd44c38551132e00e410e800f037231ec1988339034a321408180211e3e106492286f50d5a3c92010d237015e0dba007c21d007201347d38d2b034a32140078f1f00423c942128c428043055c176400f80723be4af78799001d004e658822d25ad00360048011032e0f0c028800505ae0b2c373800104c609a413382d904a202cc7d3806b07620a4c7ba89870aa2004c695820f034a3214013804f1e4a3c7c1078039009a105c25880210f1e0032009c1b9067223c414c83a90f0100461e18051000a0b5c16586e700120004134826705b209440598fa700d60ec469c8e41052600e47ba89871d92026405b8799101a1e943d88cdf1eaa00448528027213600f40958013009e425420b80fd07fa083c2bb8c7b20a5013e32c826304d21b540018440807b34e4257939f085610341c286d4804f10c41304011809a304a004c3c300a23efc000800504ce38bc06d803919f209a412880b31f4e01ac14980631d5a026405b879925c21fc43dd81b1001206e47e7820f002100261e18051000200141348cf905ae0b2c3738293130e098c1d88009000614da004c051078602cc7d38fbf000200141338e2f01b609441348cf905263ab404c80b725c21eec0d887990fe2018c01c806b001200463c7841100f20d441ab830509ca3cec0ab900480130874107900f05323f3a002c0b3078600240088fcf041e013c0288fbf000a38bc06d80391f4e00f49778fbf004e0bec29f8fff091e402201ec00900020f0c1dd8cf90846106c8078fff02b229ea008c00124660f0c1dd83af18f61784aad82f9075201448ed833900123efc0028e2f01b600e40598fa7002208741a887f3014e400c04a80631b2631a472d9004802348cc807805f0b6e0182004c3af000202cc1e180510012004410e803d18f648cc19c83a90322017c11680610b6e40e202fd55b0d9e06e44cb8d93130e32d40378299053e1e0201ec0b30022083c1e180511a560f0c0598011041e0ebc10e91051ade000411380eb05c2589c331861080230f0c0598001007a4c4c17c83bb172600241d78227032e017c00882e080bf014406880eb2546017c4c3403d801201341d7800500a2) (q (ReplayFast.packedGroup 6 0x5a42013c35f02650046320850a800b011400280110a4600140b180270022021444b929323ee612c2828bac804f0044022839528562cb400280110a4201141b98039004e0e540b186232f3a4fc44238845166e4aec45086310e72201c33f9423154d009e0088045072e0e540028163004e2d2454b938527e23122022c045003650da022c027186a2f24013c0050022009c94580e902c22cbc3a586d30a46505a013c0050022009c5bb804524de2d62013c0050022058c964852324cd00160028ba30a52016cb9486a90022017401383af00b2014c02f80571691017e008888f284d014e9ff805c804f1aa4b94852900b6004402e80530b7a009c5588525233501760088c35165a223c5bb4053802214a4b9486a908f20d9435386c107b213cc92483e905e22c7c2cb812302e2031c1f3842f07de0d7401c82971a7a3082013c52900b65ca4008802717162d64029838d165d014e294805b2e521aa423c801107b213cc1f4801302e200e423a40278a52016c3548011004e2d2435c82e500a60f640b08013076e2a5a029c011072a007a013c011111e0e8c53281131496004c029802680b30164390405b87625d3202cc01115da223c5534005800a2e8a029c01116922cb41c68b06809b0d6c01e400580220014a158b2d2e522ddc026888f18690136008847328562cb4b948b77072a0b9429486b913aa1bac5d6804d15a6249453f8e17240a0a940b08c21009f1b2c141404d80220e7c11d80c50c962ba43ff87dd104a0a3c0f4804d1852194c2ca83f52e32178c22c404d8022151c48b4005a856509c5cc972927fe00141d88023165e13840088395009a013c484839f22be14fc00e9068809f116c55c404d800a0ec40118b2f124a138400886b114ce00443119507112e47dc1ca82e51c2e548c0ca8388800b004402780052e52013c02680111562014c5c58aed00af1494484405380221ae436d88d70ea5013e026801116922a9cb948391142a2bec0b088a90e221e1433f9364809b00440268b492e520e4457d816100260e8c9168a4a809b0044026800597e6223c002404dae52004435c839102c2004c01c804d171637a454b404d802200e435c888f0db6022c52c40458c460042002c00516c900f61eb800100cd00ee1d88022807336a41ca8397149500ce2de805711d100b6b6384d880270ebc1658013035d009e1ec8b2e80471dc40f6401382e6107a008c55f0971003e0b08390801b41cc783819b22c5002e36986db00ed000e16982dd0002002c0079781001a3d74006800b0586003c001847107921bc426b8f610856008c5d59646801b014400582c300060004009800d05b20b4c00883c9251601ac2f384b70f5d004600080670cda014400780030016004c16182d905a60b7c008818b2b2a0c8426684330646591c29b40118a521122007c00300160b0c238800d05b20b7416f800100a2016400780830296019c79f86650cda0614b5385eb005a02941fc83f2801f016416e82df001e014c001800105a6014466c8184801f002c02888e480070b4c16f93990002002c009800d05b2000c1e4800f00220084103401180a2000416f82dd05b2003400582c30026004400183c9001e00cc26a832f0106109c215832b094a153c0bb91f31bae009a019c17902f614a46eb8537004e0bd40b28169006a10040418f72804f179c02e400f80a2002c1618003079200040098c070042000c1e480010016004c161800d05b20b4c02880330a523e0c60340038022000400580130586003416c82d300a2003c0b6816b0a52000c14b84b71d01000e00080670cda19940288f3f05b20b4c05880b50bce0b1c01384cb0006093c0df81c30681009e013819b1e0d003e00080670cca014479f80110016004c00682d9001e14dc01c82f502ca05a401a840101f2016201cc5e70072357a007c0010016004c29b800100ce19b433280511e7e004400582c3001a0b6416e84770192176c0bc817b07e2375c220857b16460fe42d2805b001e3ba46f6810900a209c40008ec705b20b4c05686c505ea03c44f4924121fa113c7264011801600040098010806701ac2e485f51ca2136a009c77329a50046009801080435ca429b401380a20b64006800b0586004c33684710246016421984a107da162418682be802711c40bc8b3f0b125ca42f380748023004429b850d05b20b7c02889be8023002c16184710de2134a007d3af02f21c92005c001001a002cb8582d905a60144007801100263f8c29c8d5f096e16e2009c05100025c2c1c8803280230544010400f85ba000400781292c0a4a2a005d70b002614a400682d90002002c02c812300760bd4b2580b105be000429a8011016a00f423d8066807b0b4c000805101120f243368237007a46448ce86f5228500f601e8f5103363a3201ec03d25da390c3979062807b09d4060401185a600040288089007a0f2433685db1d8e1b1402283050e5e0044721403d85a60004028808905ba0b7c0338083027d00ee00580590246004c294800d0a6a0b4c000805101120b641b180671e7e057c3328027007212dc76340398bce0c846dd8468804f01142f3916280170b64028809100160086099869903e9002e013866d07920b64006809105be045c989841100260b4c16e800100a200840448d5f001604a42f3400b811208dc0058bf90bb6) (ReplayFast.packedGroup 6 0xd8c1d7823d0166045402289a48147116c245400180020fda04bc597025101fe1b286e5054604ca03ec6f10155014e35f84790e66255c279852902620f62027c53900a5012e23180d080774aac5ab83a30dda514c5e0403388be134428d93230b75009601280b1006650ac2ef40338162006c04380d1072a185c01d82f902ba225c8fb9719110e02d4294847307665d344928ac727b612ec0b0804f0565009623180b080434a2c0b2972900423cb41d48005012e00cc06e8003009605c40d98025079614d48b18f8b224658648a1404b812e00841d4943b2e5214dc1238150806750ec2fe802107521cd401983d5052625f2019c0211e5a0ea4033836305de4f2c0b287c72e52025cbfd80250a6a03fa013c0670006040c1ea4021821203a4010814d1992009627e8171222605cc02883a9000a1f1c0da943b02ea0bd401a983b0146095c33c802509e20fb4252402589fa0ea41779113000a025c23d80490ff203ec0fe81e91612293c524859b0d910086010851d2402058427e83a92226001404b9729287605ec0bc82f5018203949e8800d21a239b47c5825d0612290c2408a4f0eaa28b2010d2010752444c04b9729006614dc1d484fd22260bd4060943b000a1a849e8804b3076434478880c517522c140e48a62800b1cd41ce920100fe444c17782f5251650ec928824d000a0e2c79688750dca0d940848033030e04bc03e80270e1100161ce807f012e049c002802102a10016093943b049a183c945839d05ea0bbc889807f2402042407280330de200941838005030e0f244744025873a0bd4a1d824d2516042401a83db004900161ce920100fe444c945803305ea0424a1d824d079e0cb40728127012e032403e803509fa183c1f287072e520a1c0024033818630e40a74025a876049c072839d05ea09349458109006a4944889807f2402025c1ef80250d1e00cc00180db079e08c42b1842f065a162a019c03309a6030a012d28b222601fc900839d0e6a009436180c3029f000c1e74127a51648049c640c1875a592c1e7407f80fe0394945817503665ca427e911324025554177839d05ea0f2c028812701820db40a740c1873a01fc1e582ef251606cc3fc809701d20374a1d81b500a251340bb804901825caa0bbc22501b5049e0b88173024e246c44a87df0d150396b94817680ff025c0109201073a067c07282f50f8e06d4bfd80ff05de4a2c197847b02ca332403f86d10069061ec2c83ce818730e4a2680c3079d05de04b853682db0d941e741698cba027a0afc21308050576030873a826b04d4289415b81ca019a04ccaf12cc62e3a04ac099012a0122081c3c702050566030873881e31c04078855682a305442dc415788b615aa0a9c58708b6146a0a8c8df1c8d04cea8583af02650526174891d0291053e8cb8f270346401a0a5d1631fd6068c7834149aa9a3eca0a2cfd92042067477b4141abd6177209dc75f00d5049e128817303be246a036c003075e01b207bc003022e0f3a056c6850c62173416583cf0c9e50c2045c205024e12f4a6288ff080a022c34b876d055501b611e8733015a022406a807900da524449080ab125603da09cc6e50a520f6427993af018e0f6c7b041378b6a015408f85d3094504ce1738c96825b18fc194943081032c8caad80ee802f14042908080800b005c002401b8cb6006a019c65b0065004e32d80128007000c002412b866a0012094c3f90009049e259800482334b1c0024117890e001208ac4510009044e32d82ce820f196c1e041039ede0012080c311000903f60f08004803f196c00f40f983c60012022c045000903deb9d800480bb196c02e40f18cb61882077d299000903ae2e1800481cf3abc00240e38cb615c206dc75700090356962800481a73a9c00240d18cb617b2064c65b083d030e32d8aca81835e0400240b9859a001205bd671000902cebc8800481635c2c00240afaa420012056c67b0009029eb428004814b4adc00240a190f6001204dc5b7000902662e08004812b16fc00240918ef20012045c66d0009022632880048107193400240798c5a001203ac629000901ce32d85d480e3196c221406f8cea0012036c673000901a633b800480c31ac435c8b0880974a2c23f8061287601a400183cf00960594b94847f0c1e0e1c00b8003079e057417a87c700aa00d498f84ff0e6a01b437885e880db057417a87c700aa00d498f84ff082a0c1c38384c11d39005e17a8241075a1f1c0b2822902c201bc00b817700d901be17a8241075a1f1c0b2822902c205ec036c537123611bc13d8a30802f075429b801680d35ca423f87c705ea06d40d9806100964a2c0b0816502ea05c40b980350cbe1da40f2806928760e1c03694d1094a0f6c1f681d900920c546fd85ab15562a845528623107901b6307806905ea1cd400e83cd092a1c14261841480d301441e580e51ede4a548f940658a421c6a030c06100360082030c01b05de4f5c03084fd0272007a030c005071e0bbc9eb83712ec222a43c2942b00c228c42d892051541018600d85bd000a381c31d82ef27ae096c27a846f2ec250ec30d88ad046a1caa02fc3a3042d017631881f680570914015405b85fe026a02cc73107c1015e5d7854880531bc4014405383ba0a82022c091022d00e621c8649252222a493685030d0e1a0c187402b8056)))) (q (q (ReplayFast.packedGroup 6 0x1c0108b7318622fea020c00d00620be4007800101f2001c30b802100822dcc2238ad10027004c1ec4041801a000407c8053003100a63728365005100c6000802f28562ca458d8053001a50ac00080f9005e006458d402f801e000407c825b000f00340038025a8562cca003c00d001e0004613802116fa03e42c2889f004a301430b86e506ca001c56c83af0e8e02b46178a850a8e18e472c4007801a00040108b7d000e003a012c00d00422df4a158b33001e000407c802500822b62012c00d0002309c3a3802500fe2cca012c00d000203e4007802116fa009454282390c2e0b6c0b083d8804b003461380010dca0d940128ad900530ebc0564025801a00845be800f184e4e145998001000f010407c4001801a50ac0008b3300422df41728c270d96003c1ca80b50d62001c56c83af00522a149028239076e225c0b091f7285e301439984730a52146403e8390800f0034010800116fa003ca158b33072a02d4393823b000e188cb9f91dc8003003400780b50d6250ac01086d30002094431285e70e76225c8ec91f7004a082c016d75d2df90096a158021000209442f3802d016a1b4c00786b1004a32cc0114025801e000431280b50d6250ac01082510bce1cec44b91d90da65cd400780010c4a02d4358942b004209442f3873b112e47dcbae83ea800300b436580b5001e50ac0108025005e00c402480010a520112024c63100ba075c11f800304dd0006010802500621c84324802d016a50ac007802f0d620004022cb69008749c45a94001801a1b4ca15804309be1d3c4558857006a272c37b80dd0696165c03381db021a0002018c00f005a008405a942b004a00bc31186cb0da61ac4018839500ae032c496972d115622a442b91fd0f0a056428e805b0e6611cc01a81eb00ba2cac377881f0aae11541718eaa806b1ccc3658003022e00d401e804529da5ed411f8100808b010c26f86f70b2e039c1f78497018e0622021c6cb1e8604dc08f829c806b1b2c1a580450df6045426f823f048604da018c00d001e00b401080b52856009401786230da6007c8ee8445113a225c55187e923b247dc95c839d01ee0d2c022830b017a071c050402f801a082c52b85e72eb628ca012c02d001a50ac010802914ae179c00f8023015e29d453e8641004900a600683af0d9650ac31882cb035e479405d81d700aa00a406e80c902fa056c0c084a680530ebc014402d80422dcca158b2905ca003c05a86d30d620e542fb401988e6006200ec00d0589006600e8018801f16eca1580d1001a146c288800f0aba03e401080b50a0e1b4c172802d09a2058c826402d801a0084283800f0aba14441d780af0a2619040128029815603da012c0f9016a1b4c01085e71005003e00687330a36144407c8021016a141c23986cb0da60b9401184d1004a10fc21e82ab001e4132012c00d0a223accb2340238d961ccc03a8003075e04ac011860f047a0914b239843018d008e006808908e61ccc2bd80ef087a07fc15580c70721006e3238b04801b003405840158e4e1742006c0c300d60ec401180c3001a118c01480d9002a066c8af814703621ef49728025074d0056014801b002a030c0a484632856003483481a1004a14cc266906d08ae13bc5828ea1173d00a600d80c31e06005475e81950ee2118ca15804b00c232b40129756801b006c00a80c30019006e014802300364e349b8808d004a5f9c23297e50222043c01786e9005900be00a80c30a66042a014c015018652440c58185093a38dc8eb81951c62113c8144023808600c200ac0c3005e04ec0178073004600bc297837100e200c43ac80c304e6014400d942b008600a42e2808f1ec2108401a827911fa0a9c09280e32ab601640278171027a005201ad42b0036012c44380870082177a014c023005e0dc4038805101861334014803504fa221a01ac031008650ac038802f0eb2030c011827300a206cc00d873102821b2c18c80491eb65bb4049911b006a45e4784883f098a09fc29d8ab681270a0442a8adb00820702024c0510186165c0838035094a05f41368ac70572221a01ad42b00a2060444385df056609b49918ac6805300bc266803100e21d74061827300a206d40d9812500b20ab412282a703f200a4024870d07da00d2038c02f00621d643ae805103661cc4a3094912c76092402c82a90152024c2f78141035e1b2c03840938126014401780310eba5184b1d824905520164a4881b5267a1d6401181b30e6250ac0218f61035e3cd407980e32c8201c2054c471012700bc039c0250a6500c6061806a805f030c01880c329b201ac017817f02e205f406796290086216491e8ce6805f030c13994d9004601440d9873101b61bac1dc80a900e61e24aa58f7d01da00bc049858118dd01ce061806b29b2008c02880430a9a1b2c0398c6e81b7030c0a58fd1019d030e0618643020a030a06bcb53072a2c12061c4630185032ebbd87208187006c089401582e605c40b780d71bbe03d400a8f850f223d64ab5408fa2be3f9c0d18f04809f3b7c0a286f50c6a3c2200ec0c3003a013c38981f30079013e047873301861b0429484732612013c07840c3811e0e440b580dd003a00f4b02808f01ba0abc00e81f30196265c09f81688183185cbed858300ed02160b1852104560212059c4b52cb50116022847a8157) (q (ReplayFast.packedGroup 6 0xe9404e40a18b42161cbae8466813b00141d18720813329a42b5839716b5003600680a28127003404c4017801a005a047c00d0721023600680de810f0034309407f801a172203ec00d157901ee0068b5e80e700345784071801a2e3a02ec00d1835016e006853680b300345554057801a2dc202ac00d12c9014e006896080a30034593404f801a2b3a025c00d161901260068b42808b00345804043801a293a020c00d153500fe0068a3a806700345364031801a2e12017c37b003e00840038001161200a63118525071a39cc1d18af4803f03e400cc4630001001e0008019003e1494003401b8042481444b91d925562d5c44f886726060e6431283af004a18ec10080c0800f00844479205112e47649558b57113e219c98183990c4a001c00d802584a20be4a6280af0b2e50e457e95ff16a9006e9558b5707f618ec060839d0401001e010888f240a225c8ec92ab16ae227c43383990c4a006c51483fb0c760e7400382010e8e2d8a00dc0210035007e006802100320be40009205002a2d7c4c68265174e118c15280231779006e44792ab014a2d5a00cc00f0042004400ac45b000100460068a51111e29b2007c00108c60ebc08c400180420034007800116fa010c00080210a0d003e007800100422da2000c011001a0004268942b0a360b94007855d0a22058c3884001801a0ebca15800f0aba14441b980010aaa0df41d185e705965c8c05b812d0a2604d418f4011801e00042aa801100320054a158b1b075e006c12d80b68037003c58d83730002179c5228239160a10ec32389728033003401240158002003ca158b1b15460bfc21c864904760052008c01100360ebc00c401b872a000430e8445001e2b0c55b81d915a900661ca8001265e225c8fb975d072a0be400780010aaa0df453a9723016e2ff431d82b080230034008839505f2000430e800f0a8a279c5f18c0500322a1400f80f906ca1b0427997f3265e006c2cb8439112e34f40aa83e715b2578c9d782cb030606ba00fc00d001e30141ca82f9000218742aa8545003e4cbc44f801b016e2b644b18bb280370034ba1401980620002008c00d0002187400889e700320f8c5424019801a003c602846d072a000430e854500321b5c36e80b5185e03e4b918ad9087219140aa88968033000430e8eb080230e54000861d001e151436d932f161e225c236976a801f0034007801105ca00a41b9801901f250ac2f3852908e602d400d802f0a2213e422f800b2eb6134401988ab26b213ba019c3af00021acc40c885707a25cbc34b967f0a2500be00680110052003c1b9801901f250ac2f380010c3a057401789e7054a2a12017c0010c3a00a40078373003203e4a1585e702ba225c8fb91d900220b9400d800b074654c2008c00d0052003c1b9801901f250ac2f38001016a14a4001801b1666146c588820b00220ebc59594fb073500660068029001e0064a15802f1666146c05f8a44805f0034014800f005e144422f863b0edd00be0068029000202d425d8c57150900a6a15800d001e00bc28d82e50a22006c27c86db005200042aa839102c2413426883af016d00be014800f005e03e405a888f0066137c006839500021874b8c814315b25c8c617402f805203e40068b33001e000405a83a328a622ac42b803309be047459586ef005d00ce006801b0722059c2948473005200042aa81d505ee552c0b9929529a20a440698c46805300340078001003202d406e801f007e00a41ca8b33125a02741d181ee8053003400085a70d661854288851b28fa0e4cbb040198036003400c401b803614a43ba80010aaa13cc39985f3163e1b8c3609247085e546cb2381710b2e0f9c0919511001e0dcc07c836505e204e4199816d06ba01ec2f38d3d0065006e00684af001e000437886a90052006c4f3851116662a14018c61d07c5006e1b985e7000202d435986d3074600c430e9651277a0b9400d40318a3613bc686845e805302d400780010a8a187c01486d3074600bc2a585490a3613bc21b811b09a20d34036402f801e00a41d180b50da6000430f86b306e6151401780d70dda10dc4569421023659dc03680ca805f003c1d186d300021acc45193bd00da5bc2014c00d0002187c007872d0a8a14445d98b33086e0e5400f806d15b208ec43f864b1149004e0068538801f0084007942b15f1003e00680010042141c30e86b7129a25445be80130e42192400780b50da600a400181cf26fa13dc45688a914ae4c0c3c293d3005e05845a986d326fa22ac42b88ad2606406c22588c30ab216b472f402f8a0e0004b238347038e112c5094029839e599a009c013001a0be400080210a0e1adc5be8555016a0efc01485e71d1e30ac52b4029816a0ebc17c80010aaa315c05b4013801a0be40108507000203e4003801314ad001e1cc9205113e4c0c12f837716ad00060008007001f03e40108086800f003c00080f90c2e00c435c800705f2008401485e70e76225c8fb8447005e5d74519402f800200bc00780f90062001c014863b0e8e01041588a7c80830004018800f01f2185c35c800705f2008401485e70e76225c8fb975c805f003c00080f90c2e00c435c800705f2008401485e70e76225c8fb8b732eba19e2014c031001e000407c80070c2e00840208045005200bc5b48447158501160208031001e) (ReplayFast.packedGroup 6 0x50ac002809100c2000c03b936100162c2401082212aa2009400880190012000c002809128560184311800b1612008411095510c92057451b8721121e0a9456e401180320024a15800501220184001862300162c240108221198a004400d8a68804b006400486410c9250ac002809100ea5f5c04d8ae30046303a00ac01928560014048806100060004004800b002a1494007801f813a508200ac01900120004a15800501220184001807726c2002c5848021044255440ae86370c92225c8ec8753073a00443908b6d0046088a008c019285600140488009111e2c22004c019285600140488b09004201c4172800d010e000c0008011011e05841db80410a4a003c484807280070064010801f000a024401280031612001c04686230012024a001c019003e0014048802500c2000c294802108f21ccc000802d0c46005404483af0056001c0d6808b0a4a4d940148027112e012c024836b00850056012801f0c46008400a802f112e476403e809d28a500be00c801f000a02440309365000100b600c801f004a000c3788021000201b42928623006e116c03e4025804201bc012800d0042007c1d19453115247f40168015014100b600c800d004a0e8ca2988a923fa22ac42b88ad0da6000c29486f1003e01b40a986b5006a0054264841d0aa65e840b084352c8d009e57a804517a628f2004c88f0011009600c80050122055c000401f8d52000a00ec46723c61682004c0190002001404887228007007401280090da6000400f83a30ea622a43c28003285650042424025803a000c000801f111e009a00fc003005e002400e80210a4e007c0128a55001e02747d7401f804250ac57b4003805e0074000805f0006007c0178009003a0004001805f004250ac92e95ff15e9007e010942b0a59000e010802f003a000402f860b003a0004010800324ba02ca001c001003a000cb91801e8007006400486b5005e0074000805f0da60084001802d067a215c92e8a1500ca02cc390839d01060bca012c02f00121ad400e86d3067a206401083992cd6471c3908641004a2d5a016c02f003a000402f802108ba00b404e80390e4100b600c802f003a000402f802108ba00b4430930305f200243698003075e00945ab86412e5e0f7431383d3046a03bc0f4955b012e15f2012c019075e022400486b5003a1b4c01080050122000c179888923b20092016c01900121ad4002802f003a000402f86d300420244001802c805f000428f802e805b1ffc44888ad014a4aacbec802d073a2d5c31b82f2805f00042928026803b0074010802f00ae0034a1580511212001c027402f80620034000852100121ac40108085072a50ac03f800f00b2457444b9364802f006400880050122005a004c019000a0244010942b1612004400480178a56223c5b64009803200840028091000250ac584801100121584023805e80130064010800501220004a158b090022223c00b8009001e007e04e8b74802f00640008521000a02440108ad516b5004600c800501220004006805d00e200bc04240058032000c00883d50002001400b801f073a6014a29401f807e004400f8005007a01ac1ca835b161100fe00c8017007e007c0108b5b0022000c002800107aa0e7494688a90f0a50ac0309364807f005c00880050002006400185250c461bf47394017802e00140358031072a00ce00a804a806300840188000805f0e541cc80712226010200bc04d0023001400b802f00220084000806b072e00c622d807a802f004400f80050002005c019806b0032000c1cb862504a200840da81b30356149422d8031013200de04e8e728067001401080e10021005e00280210022038400c86370c06000c000801f000a008404f8011002e031413f803325220af4454980316b500ce010831700f5005e0da80cd00223cbc02d80171c3605cc0c09644802f0064001809f04b201aa008c019004206d400f80050066022404180cd006e005c029805b002611e401f8011018a386c02a806b093201fa02ac0190006027c0da80cd004206ac01d809d115e3c543da83bd034e01ac2e58f008023004424c8a3e807f0084390803f111e048451640538032000c04f8f2f1cfe100c0af820d21c603f48814017803200cc01b81b50112033400080050c0605cc0c09645002e016c518929f14c100de00c8001000a180c0018525037600dc0c0964500b64702019c019014e006401081b50366007c00180050002006403480eb012a19e4c0d889708b6476401d80328063006404f82b5056e1494038805500a6500444e88a108c2215c3c3806901d6150c2cb80950062139c5ab89492be24e42002c06300020014013c45b091100160028001001a0ed4422979d0042182a002c0192856000c006839d000a0274033802706c202e406a809f010217fca3f899081530864a91406380c60004a15845b0b0d018e00c80f900c60944b9480a9014a22a48fe800d00020be422d80a081535ca400683a300df182c0004063803203e4031801508cd018e00c8003015601a400c8079222600040068601014a22ac42b8003013e165c0378083081e02a403186d90d9216bc22d8461041a15ac2d992c10d6a139c37b40ab803202e2054c45b099d02960069453251a15aa051c6ef0a5206b4101936a801b0034000407d809601ecb8c807c813b))) (q (ReplayFast.packedGroup 3 0x1600c801100060014048800b00120084aff875307461682009c0110002000c22d859080230064000942b000a0244030801126c20024c0280190006004c00280910016002401095ff0ea600ec1d180a316a1004600c8003000a024400580090042004445495ff063a1d4a008c0013006002600c942b000a0244584802100221584172800300ee002400a800f09ea1c440b0808f06fe005a00ac019285600140488b09004200442b082e50b8e000c03b8009044215b416484f507460dfc00b80a9004615d2008c0190c460024000942b000a024403080030016005400880790a4a479400f40118032188c00a80090002) (q (ReplayFast.packedGroup 1 0x16a158033000750ac008815300220084000860b0002116c1d1801300020014454926d26da47f400880090042000c00e8489011e003c0b085530991) (ReplayFast.packedGroup 0 0x3001a000431180052856008422d800700f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37905 : (runProg 6 (evenMask 217) (s37905,get4 s37905 0) p37905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h40 h47 h64 h78 h91 h94 h96 h102 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R Z7275 u47 47),(R u1 Z4 1)⟩,⟨Z956,Z4690,Z956,Z956⟩,⟨Z1793,(R Z5820 u112 112),Z1793,Z1793⟩,⟨(R u117 Z2743 117),(R Z6700 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z164 68),Z3835,(R Z7460 u64 64),(R u68 Z164 68)⟩,⟨Z1138,(R Z5175 u112 112),Z1138,Z1138⟩,⟨(R u121 Z2128 121),Z6016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z6883 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4228 u112 112),(R Z7626 u64 64),(R u65 Z415 65)⟩,⟨Z1296,Z5339,Z1296,Z1296⟩,⟨Z2295,Z6250,Z2295,Z2295⟩,⟨Z3084,(R Z6991 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z693 78),(R Z4542 u103 103),(R (R Z7765 u64 64) u94 94),(R u78 Z693 78)⟩,⟨Z1473,Z5574,Z1473,Z1473⟩,⟨Z2646,Z6478,Z2646,Z2646⟩,⟨Z3321,(R Z7133 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7343 u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z4722,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5839 u112 112),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u53 Z2760 53),Z6736,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R Z7486 u47 47),(R u65 Z206 65)⟩,⟨Z1167,Z5200,Z1167,Z1167⟩,⟨(R u106 Z2182 106),Z6070,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2939 121),Z6908,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4278,Z7656,(R u78 Z478 78)⟩,⟨(R Z1339 u94 94),Z5393,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2351,(R Z6310 u94 94),Z2351,Z2351⟩,⟨Z3102,Z7027,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z719 15),Z4608,(R Z7796 u64 64),(R u15 Z719 15)⟩,⟨Z1568,(R Z5726 u103 103),Z1568,Z1568⟩,⟨Z2671,(R Z6532 u64 64),Z2671,Z2671⟩,⟨Z3412,(R (R Z7171 u47 47) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,(R Z7401 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z5079,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5855,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2817 53),(R Z6792 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z4128,(R Z7522 u94 94),Z281⟩,⟨Z1198,Z5282,Z1198,Z1198⟩,⟨Z2223,Z6126,Z2223,Z2223⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6941,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4306,(R (R Z7696 u64 64) u94 94),(R u4 Z560 4)⟩,⟨(R u91 Z1389 91),Z5410,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u40 Z2472 40),(R Z6361 u94 94),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3183,(R Z7067 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z851 65),(R Z4649 u112 112),(R (R Z7850 u47 47) u64 64),(R u65 Z851 65)⟩,⟨(R u96 Z1640 96),(R Z5744 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2699,(R (R Z6565 u64 64) u94 94),Z2699,Z2699⟩,⟨Z3488,Z7204,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3789,Z7439,(R u4 Z146 4)⟩,⟨Z1101,(R Z5140 u103 103),Z1101,Z1101⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5895,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z2890,Z6835,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z351 4),Z4175,(R Z7563 u64 64),(R u4 Z351 4)⟩,⟨Z1231,Z5303,Z1231,Z1231⟩,⟨Z2248,Z6186,Z2248,Z2248⟩,⟨(R u121 Z3027 121),Z6967,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z599,Z4417,(R Z7737 u94 94),Z599⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5551,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2599,Z6418,Z2599,Z2599⟩,⟨Z3256,(R Z7092 u47 47),Z3256,Z3256⟩⟩,⟨⟨Z913,(R Z4667 u112 112),Z913,Z913⟩,⟨(R u65 Z1698 65),(R Z5800 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),Z6638,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3547,(R Z7248 u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3606,(R Z7289 u64 64),(R u1 Z10 1)⟩,⟨Z970,Z4700,Z970,Z970⟩,⟨(R Z1814 u103 103),Z5826,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3858,(R Z7465 u47 47),(R u68 Z168 68)⟩,⟨Z1151,Z5180,Z1151,Z1151⟩,⟨(R u106 Z2167 106),(R Z6026 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2927 57),Z6893,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4238,(R Z7640 u47 47),(R u65 Z424 65)⟩,⟨Z1305,(R Z5370 u103 103),Z1305,Z1305⟩,⟨Z2320,Z6266,Z2320,Z2320⟩,⟨Z3089,(R Z6999 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4548 u103 103),(R Z7775 u64 64),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1495 u94 94),Z5582,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2658,(R Z6490 u64 64),Z2658,Z2658⟩,⟨Z3341,Z7140,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7354 u94 94),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z4730,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R Z5843 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2780 117),(R Z6754 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R Z7500 u64 64),(R u65 Z213 65)⟩,⟨Z1177,Z5206,Z1177,Z1177⟩,⟨(R u106 Z2186 106),(R Z6090 u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2943 121),(R Z6914 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,(R Z4285 u112 112),Z7663,Z493⟩,⟨(R u91 Z1372 91),(R Z5397 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6330,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7032,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4621 u112 112),(R Z7811 u64 64),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5732 u103 103) u112 112),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2678,(R Z6538 u94 94),Z2678,Z2678⟩,⟨Z3418,(R Z7185 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7410 u64 64),Z88⟩,⟨(R u117 Z1065 117),Z5083,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u38 Z1933 38),Z5859,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u53 Z2821 53),(R Z6803 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4148 u103 103),(R Z7529 u94 94),(R Z328 u79 79)⟩,⟨(R Z1208 u32 32),Z5288,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨(R u121 Z2979 121),(R Z6945 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4378 u103 103),Z7708,(R u4 Z566 4)⟩,⟨(R u91 Z1393 91),Z5414,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6374,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3208 u94 94),(R Z7072 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z882,(R Z4653 u112 112),Z882,Z882⟩,⟨(R u96 Z1650 96),(R Z5749 u103 103),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2704,Z6582,Z2704,Z2704⟩,⟨Z3495,(R Z7214 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R Z7444 u94 94),(R u4 Z152 4)⟩,⟨Z1115,(R Z5145 u103 103),Z1115,Z1115⟩,⟨(R u40 Z2055 40),Z5972,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2898,(R Z6846 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z365 68),Z4182,(R Z7568 u94 94),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z5307,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u42 42),(R Z6196 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3037 121),Z6973,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4522 u103 103),(R (R Z7745 u47 47) u94 94),(R u78 Z633 78)⟩,⟨(R u96 Z1431 96),(R Z5559 u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2605,(R Z6440 u47 47),Z2605,Z2605⟩,⟨Z3260,Z7107,Z3260,Z3260⟩⟩,⟨⟨Z917,(R Z4672 u112 112),Z917,Z917⟩,⟨(R u38 Z1724 38),Z5807,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u53 Z2727 53),(R Z6650 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3566,(R Z7253 u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7298,(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z4713,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z5830,Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z6717,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3862,(R Z7471 u47 47),(R u68 Z172 68)⟩,⟨Z1156,Z5185,Z1156,Z1156⟩,⟨(R u106 Z2174 106),Z6038,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2931 121),(R Z6900 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4244,(R Z7644 u94 94),(R u65 Z431 65)⟩,⟨Z1322,(R Z5383 u112 112),Z1322,Z1322⟩,⟨Z2336,Z6286,Z2336,Z2336⟩,⟨Z3094,(R Z7006 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z706 15),Z4590,(R Z7788 u47 47),(R u15 Z706 15)⟩,⟨Z1499,Z5586,Z1499,Z1499⟩,⟨Z2662,Z6502,Z2662,Z2662⟩,⟨Z3355,(R Z7151 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R Z7369 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z5065,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R Z5847 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),(R Z6769 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z225,Z3886,(R Z7509 u47 47),Z225⟩,⟨Z1181,Z5231,Z1181,Z1181⟩,⟨Z2198,(R Z6100 u64 64),Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4290,(R Z7682 u47 47),(R u91 Z535 91)⟩,⟨(R u91 Z1378 91),(R Z5401 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6338 u47 47),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4628,(R Z7817 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5736 u103 103) u112 112),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2684,(R Z6550 u94 94),Z2684,Z2684⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,Z7421,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5104 u103 103),Z1076,Z1076⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5863,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u117 Z2836 117),(R Z6819 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z334,(R Z4161 u112 112),(R Z7536 u47 47),Z334⟩,⟨(R u96 Z1216 96),(R Z5292 u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2235,(R Z6160 u47 47),Z2235,Z2235⟩,⟨Z2999,Z6955,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),(R Z4395 u112 112),(R Z7727 u47 47),(R u68 Z581 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5534 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6394,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3233 u64 64),(R Z7079 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z890,(R Z4657 u112 112),Z890,Z890⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5790,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2709,Z6602,Z2709,Z2709⟩,⟨Z3501,(R Z7228 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3808,(R Z7449 u94 94),(R u4 Z156 4)⟩,⟨Z1125,Z5162,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5986,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2907,Z6858,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z377 68),Z4198,Z7586,(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5311,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2270 106),Z6218,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6979 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4528 u103 103) u112 112),(R Z7752 u94 94),(R u78 Z679 78)⟩,⟨(R u96 Z1439 96),Z5565,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2609,Z6450,Z2609,Z2609⟩,⟨(R u96 Z3297 96),(R Z7117 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R Z941 u27 27),Z4678,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1752 106),Z5812,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2735 53),(R Z6680 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3583,Z7257,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7331 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z4717,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5835,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z6729,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3874,(R Z7480 u47 47),(R u1 Z176 1)⟩,⟨Z1162,Z5190,Z1162,Z1162⟩,⟨(R u106 Z2178 106),Z6054,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2935 121),Z6904,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4252,(R (R Z7649 u47 47) u94 94),(R Z464 u42 42)⟩,⟨(R Z1335 u94 94),Z5389,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2346,Z6298,Z2346,Z2346⟩,⟨Z3098,(R Z7015 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z711 15),Z4600,Z7792,(R u15 Z711 15)⟩,⟨Z1518,(R Z5721 u103 103),Z1518,Z1518⟩,⟨Z2667,(R Z6522 u47 47),Z2667,Z2667⟩,⟨Z3375,(R Z7166 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3730,(R Z7397 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z5071,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z5851 u112 112),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2807 53),Z6785,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4122,Z7513,(R u78 Z256 78)⟩,⟨Z1186,(R Z5264 u103 103),Z1186,Z1186⟩,⟨Z2219,Z6112,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z6933,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4298,(R Z7688 u94 94),(R u4 Z551 4)⟩,⟨(R u91 Z1385 91),Z5405,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6348 u64 64),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R Z3179 u64 64),(R Z7050 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4638,(R Z7843 u47 47),(R u65 Z840 65)⟩,⟨(R u91 Z1597 91),(R Z5740 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2694,(R (R Z6558 u47 47) u94 94),Z2694,Z2694⟩,⟨Z3469,Z7197,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,(R Z7431 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z5111,Z1090,Z1090⟩,⟨(R Z2003 u47 47),Z5867,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2857 u103 103),(R Z6826 u47 47),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4166,(R Z7551 u64 64),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u96 Z1223 96),(R Z5297 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2239,Z6170,Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6959,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4408,(R (R Z7731 u47 47) u64 64),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R Z5538 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2581,Z6406,Z2581,Z2581⟩,⟨Z3243,(R Z7085 u94 94),Z3243,Z3243⟩⟩,⟨⟨Z901,(R Z4662 u112 112),Z901,Z901⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2715,(R Z6620 u47 47),Z2715,Z2715⟩,⟨Z3531,(R Z7238 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3828,Z7456,(R u68 Z160 68)⟩,⟨Z1129,Z5170,Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z6002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2911 u104 104),(R Z6877 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),Z4218,Z7601,(R u1 Z392 1)⟩,⟨Z1288,(R Z5333 u112 112),Z1288,Z1288⟩,⟨Z2278,(R Z6232 u64 64),Z2278,Z2278⟩,⟨(R Z3074 u64 64),Z6983,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4534 u103 103),(R Z7761 u94 94),(R u78 Z685 78)⟩,⟨Z1469,(R Z5569 u112 112),Z1469,Z1469⟩,⟨Z2623,(R Z6456 u94 94),Z2623,Z2623⟩,⟨(R u96 Z3308 96),Z7126,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u91 Z948 91),Z4683,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1787,Z5816,Z1787,Z1787⟩,⟨(R u117 Z2739 117),(R Z6690 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3589,Z7263,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7277 u64 64),(R u1 Z5 1)⟩,⟨(R u91 Z958 91),Z4692,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1799,(R Z5821 u112 112),Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z6702 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z165 68),Z3837,Z7461,(R u68 Z165 68)⟩,⟨Z1141,(R Z5176 u112 112),Z1141,Z1141⟩,⟨(R u106 Z2163 106),(R Z6018 u47 47),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2921 57),Z6884,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4230,(R (R Z7631 u47 47) u64 64),(R u65 Z418 65)⟩,⟨Z1299,(R Z5365 u103 103),Z1299,Z1299⟩,⟨(R Z2316 u47 47),(R Z6253 u94 94),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3086,(R Z6992 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z696 78),(R Z4544 u103 103),(R (R Z7766 u47 47) u94 94),(R u78 Z696 78)⟩,⟨Z1485,Z5575,Z1485,Z1485⟩,⟨Z2647,(R Z6482 u47 47),Z2647,Z2647⟩,⟨Z3323,(R (R Z7134 u47 47) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7350 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z4723,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z5840 u112 112),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z6738 u94 94),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R (R Z7487 u47 47) u64 64),(R u65 Z207 65)⟩,⟨Z1172,(R Z5201 u112 112),Z1172,Z1172⟩,⟨(R u106 Z2183 106),Z6074,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2940 121),Z6910,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4280,(R Z7657 u47 47),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1340 u94 94),Z5394,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u38 Z2356 38),Z6314,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3103,(R Z7028 u47 47),Z3103,Z3103⟩⟩,⟨⟨(R u15 Z722 15),Z4612,Z7801,(R u15 Z722 15)⟩,⟨(R u15 Z1569 15),(R Z5728 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2672,(R Z6533 u94 94),Z2672,Z2672⟩,⟨Z3413,(R Z7172 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,Z7407,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z5080,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5856,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u53 Z2818 53),(R Z6796 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4134,(R Z7523 u94 94),(R u15 Z289 15)⟩,⟨(R Z1203 u32 32),(R Z5285 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,(R Z6129 u94 94),Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z6942,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4307,(R Z7702 u47 47),(R u4 Z561 4)⟩,⟨(R u91 Z1390 91),Z5411,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6362 u94 94),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3205,Z7068,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z854 65),(R Z4650 u112 112),(R (R Z7852 u47 47) u64 64),(R u65 Z854 65)⟩,⟨(R u96 Z1641 96),(R Z5745 u103 103),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2700,(R (R Z6566 u64 64) u94 94),Z2700,Z2700⟩,⟨Z3489,(R Z7205 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3794,(R Z7441 u47 47),(R u4 Z147 4)⟩,⟨Z1103,(R (R Z5141 u103 103) u112 112),Z1103,Z1103⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5914 u94 94),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2892,(R Z6838 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4178,(R (R Z7565 u47 47) u64 64),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1235,Z5304,Z1235,Z1235⟩,⟨Z2250,Z6190,Z2250,Z2250⟩,⟨(R u121 Z3028 121),(R Z6968 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4418,(R (R Z7738 u47 47) u94 94),(R u15 Z615 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5553,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2600,Z6422,Z2600,Z2600⟩,⟨Z3257,Z7093,Z3257,Z3257⟩⟩,⟨⟨Z914,(R Z4668 u112 112),Z914,Z914⟩,⟨(R u65 Z1700 65),(R Z5801 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R Z6642 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3548,(R Z7249 u94 94),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7290 u47 47),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z4702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z5827,Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3859,Z7466,(R u68 Z169 68)⟩,⟨Z1152,Z5182,Z1152,Z1152⟩,⟨(R u106 Z2169 106),(R Z6028 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2928 57),Z6896,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4240,Z7641,(R u65 Z427 65)⟩,⟨Z1310,(R Z5371 u103 103),Z1310,Z1310⟩,⟨(R Z2321 u47 47),Z6274,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3090,(R (R Z7000 u64 64) u94 94),Z3090,Z3090⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4550 u103 103),(R Z7779 u47 47),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1496 u94 94),Z5583,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2659,(R Z6492 u64 64),Z2659,Z2659⟩,⟨Z3351,(R Z7142 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R (R Z7359 u47 47) u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z4732,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R Z5844 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2781 117),Z6755,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3883,Z7501,(R u65 Z214 65)⟩,⟨Z1178,Z5207,Z1178,Z1178⟩,⟨(R u106 Z2187 106),(R Z6092 u47 47),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2944 121),Z6915,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4286 u112 112),(R Z7666 u64 64),(R Z517 u27 27)⟩,⟨(R u91 Z1373 91),(R Z5398 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u78 Z2384 78),Z6332,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7033 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,(R Z4622 u112 112),(R Z7812 u47 47),Z758⟩,⟨(R u96 Z1581 96),(R (R Z5733 u103 103) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2679,(R Z6541 u94 94),Z2679,Z2679⟩,⟨Z3420,Z7186,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,Z7411,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z5084,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5860,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u53 Z2822 53),(R Z6805 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4154,(R (R Z7530 u64 64) u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1210 96),Z5289,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2232,Z6142,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6947,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4380 u103 103),(R Z7717 u64 64),(R u68 Z574 68)⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6382,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3209 u94 94),Z7074,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z885,(R Z4654 u112 112),Z885,Z885⟩,⟨(R u96 Z1651 96),(R Z5750 u103 103),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2705,(R Z6590 u47 47),Z2705,Z2705⟩,⟨Z3496,Z7220,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R Z7445 u94 94),(R u4 Z153 4)⟩,⟨Z1118,(R Z5146 u103 103),Z1118,Z1118⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨Z2900,(R (R Z6847 u64 64) u94 94),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z366 68),Z4183,(R Z7575 u47 47),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z5308,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u42 42),Z6202,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6975,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4524 u103 103),(R Z7746 u94 94),(R u78 Z634 78)⟩,⟨(R u96 Z1433 96),Z5562,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2606,Z6442,Z2606,Z2606⟩,⟨Z3263,(R Z7108 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z924,Z4674,Z924,Z924⟩,⟨(R Z1736 u42 42),Z5808,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2728 53),(R Z6652 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3568,(R (R Z7254 u47 47) u94 94),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R Z7304 u47 47),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),Z4714,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z5831,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z6719,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),Z3866,Z7472,(R u68 Z173 68)⟩,⟨Z1158,Z5186,Z1158,Z1158⟩,⟨(R u106 Z2175 106),Z6042,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2932 121),Z6901,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z436,Z4246,(R Z7645 u94 94),Z436⟩,⟨Z1328,Z5384,Z1328,Z1328⟩,⟨Z2342,(R Z6290 u64 64),Z2342,Z2342⟩,⟨Z3095,Z7007,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z707 15),(R Z4594 u112 112),Z7789,(R u15 Z707 15)⟩,⟨Z1505,(R (R Z5718 u103 103) u112 112),Z1505,Z1505⟩,⟨Z2663,Z6506,Z2663,Z2663⟩,⟨Z3357,(R Z7155 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R Z7391 u64 64),(R u65 Z33 65)⟩,⟨Z1018,(R Z5066 u112 112),Z1018,Z1018⟩,⟨(R Z1865 u104 104),(R Z5848 u112 112),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2788 117),(R Z6778 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z228,Z3907,Z7510,Z228⟩,⟨Z1182,Z5232,Z1182,Z1182⟩,⟨(R Z2210 u47 47),Z6102,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2948 57),(R Z6929 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4291,(R Z7684 u64 64),(R Z541 u79 79)⟩,⟨(R u91 Z1379 91),(R Z5402 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6340 u47 47),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7042,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4632,(R Z7827 u47 47),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1588 96),(R (R Z5737 u103 103) u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2690,(R Z6553 u94 94),Z2690,Z2690⟩,⟨Z3427,(R Z7192 u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R Z7422 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1081,Z5106,Z1081,Z1081⟩,⟨(R u38 Z1942 38),Z5864,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2843 117),Z6820,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4162 u112 112),Z7537,(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),(R Z5294 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2236,Z6162,Z2236,Z2236⟩,⟨(R u57 Z3000 57),(R Z6956 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4396 u112 112),Z7728,(R u68 Z583 68)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5535 u103 103) u112 112),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7080,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z894,(R Z4658 u112 112),Z894,Z894⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5791,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2710,Z6610,Z2710,Z2710⟩,⟨Z3505,Z7229,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3809,(R (R Z7450 u47 47) u94 94),(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),Z5163,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5989 u94 94),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2908 u104 104),Z6859,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z384 u104 104),Z4200,(R Z7587 u64 64),(R Z384 u104 104)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5312,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2271 106),(R Z6222 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3052,Z6980,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z680 78),(R Z4530 u103 103),(R (R Z7753 u64 64) u94 94),(R u78 Z680 78)⟩,⟨Z1447,(R Z5566 u112 112),Z1447,Z1447⟩,⟨Z2610,(R Z6453 u94 94),Z2610,Z2610⟩,⟨(R u96 Z3299 96),(R Z7118 u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R Z942 u27 27),Z4679,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1761 u102 102),Z5813,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2736 53),Z6682,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3585,Z7260,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7333 u94 94),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z4718,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5836,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u53 Z2757 53),(R Z6730 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R Z7482 u64 64),(R u1 Z180 1)⟩,⟨Z1163,Z5191,Z1163,Z1163⟩,⟨(R u106 Z2179 106),Z6058,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2936 121),Z6905,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4258,(R Z7650 u94 94),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1336 u94 94),(R Z5390 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2347,Z6302,Z2347,Z2347⟩,⟨Z3099,Z7018,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z713 15),Z4602,(R Z7793 u64 64),(R u15 Z713 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5722 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2668,(R Z6524 u47 47),Z2668,Z2668⟩,⟨Z3376,(R Z7167 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,Z7398,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5072,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),(R Z5852 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),Z6789,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4124,Z7518,(R u78 Z262 78)⟩,⟨Z1189,(R Z5266 u103 103),Z1189,Z1189⟩,⟨Z2220,Z6114,Z2220,Z2220⟩,⟨(R u57 Z2955 57),Z6934,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4300,(R Z7693 u94 94),(R u4 Z554 4)⟩,⟨(R u91 Z1386 91),Z5407,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u40 Z2465 40),Z6350,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R Z3180 u64 64),(R Z7052 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4640,(R Z7845 u64 64),(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),(R Z5741 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2695,(R (R Z6560 u47 47) u94 94),Z2695,Z2695⟩,⟨Z3470,(R Z7199 u47 47),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3783,Z7432,(R u4 Z143 4)⟩,⟨Z1091,Z5112,Z1091,Z1091⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5868,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2859,Z6827,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),Z4170,(R Z7560 u64 64),(R u4 Z345 4)⟩,⟨Z1224,Z5298,Z1224,Z1224⟩,⟨Z2240,Z6174,Z2240,Z2240⟩,⟨(R u57 Z3011 57),(R Z6961 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4410,(R Z7732 u64 64),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5539 u103 103),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2582,(R Z6409 u94 94),Z2582,Z2582⟩,⟨Z3244,Z7086,Z3244,Z3244⟩⟩,⟨⟨Z903,(R Z4664 u112 112),Z903,Z903⟩,⟨(R u65 Z1689 65),Z5795,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2716,Z6622,Z2716,Z2716⟩,⟨Z3534,Z7243,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,Z7457,(R u68 Z161 68)⟩,⟨Z1134,(R Z5172 u112 112),Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R Z6878 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4220,(R Z7604 u64 64),(R u1 Z395 1)⟩,⟨Z1290,Z5336,Z1290,Z1290⟩,⟨(R u106 Z2282 106),Z6234,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3075 u64 64),Z6987,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4536 u103 103),(R (R Z7762 u64 64) u94 94),(R u78 Z687 78)⟩,⟨Z1470,(R Z5570 u112 112),Z1470,Z1470⟩,⟨Z2634,Z6462,Z2634,Z2634⟩,⟨(R Z3311 u112 112),(R Z7127 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z950,Z4684,Z950,Z950⟩,⟨Z1788,(R Z5817 u112 112),Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R Z6692 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3591,(R Z7264 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R Z7286 u64 64),(R u1 Z8 1)⟩,⟨(R u91 Z961 91),Z4694,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,(R Z5822 u112 112),Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R Z6704 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z166 68),Z3840,Z7463,(R u68 Z166 68)⟩,⟨Z1146,(R Z5177 u112 112),Z1146,Z1146⟩,⟨(R u106 Z2164 106),(R Z6020 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2922 57),Z6886,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4232,(R Z7632 u64 64),(R u65 Z421 65)⟩,⟨Z1300,(R (R Z5366 u103 103) u112 112),Z1300,Z1300⟩,⟨(R Z2318 u47 47),(R Z6254 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3087,(R Z6996 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4545 u103 103),(R (R (R Z7767 u47 47) u64 64) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1487,Z5576,Z1487,Z1487⟩,⟨Z2648,(R Z6484 u47 47),Z2648,Z2648⟩,⟨Z3331,(R Z7135 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,(R Z7352 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z4724,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),(R Z5841 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R Z6747 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R Z7488 u64 64),(R u65 Z208 65)⟩,⟨Z1174,Z5203,Z1174,Z1174⟩,⟨(R u106 Z2184 106),Z6082,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2941 121),Z6912,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4282,Z7658,(R u106 Z482 106)⟩,⟨(R u91 Z1369 91),Z5395,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u38 Z2362 38),Z6318,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3104,(R Z7030 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4614,(R Z7802 u64 64),(R (R u15 Z728 15) u47 47)⟩,⟨(R u15 Z1573 15),(R Z5730 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2673,(R Z6534 u94 94),Z2673,Z2673⟩,⟨Z3415,Z7173,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R Z7408 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5081 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1929 38),Z5857,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u53 Z2819 53),Z6797,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4135,(R Z7527 u94 94),(R u15 Z301 15)⟩,⟨Z1205,Z5286,Z1205,Z1205⟩,⟨Z2225,(R Z6130 u94 94),Z2225,Z2225⟩,⟨(R u121 Z2977 121),(R Z6943 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4308,Z7703,(R u4 Z563 4)⟩,⟨(R u91 Z1391 91),Z5412,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6366,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3206 u94 94),Z7070,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z859,(R Z4651 u112 112),Z859,Z859⟩,⟨(R u96 Z1642 96),(R Z5747 u103 103),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2701,(R (R Z6568 u64 64) u94 94),Z2701,Z2701⟩,⟨Z3491,(R Z7212 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3799,Z7442,(R u4 Z149 4)⟩,⟨Z1105,(R Z5142 u103 103),Z1105,Z1105⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5958,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2894,(R Z6839 u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4179,(R Z7566 u64 64),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u57 Z1242 57),Z5305,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z6193 u94 94),Z2259,Z2259⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6970 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4419,(R Z7739 u94 94),(R u78 Z631 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5555,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2601,Z6430,Z2601,Z2601⟩,⟨Z3258,(R Z7094 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z915,(R Z4670 u112 112),Z915,Z915⟩,⟨Z1706,Z5804,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z6644 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3550,(R Z7250 u94 94),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7291 u47 47) u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4704,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1816 u103 103),Z5828,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),(R Z6710 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3860,(R Z7467 u64 64),(R u68 Z170 68)⟩,⟨Z1153,Z5183,Z1153,Z1153⟩,⟨(R u106 Z2171 106),Z6030,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2929 57),(R Z6898 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4242,(R Z7642 u64 64),(R u65 Z428 65)⟩,⟨Z1313,(R Z5372 u103 103),Z1313,Z1313⟩,⟨Z2325,(R Z6282 u47 47),Z2325,Z2325⟩,⟨Z3092,Z7004,Z3092,Z3092⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4551 u103 103),(R Z7781 u64 64),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1497 u94 94),Z5584,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2660,(R Z6493 u94 94),Z2660,Z2660⟩,⟨Z3352,Z7143,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R (R Z7361 u64 64) u94 94),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z5057,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z5845 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),(R Z6761 u47 47),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R Z7502 u94 94),(R u65 Z218 65)⟩,⟨Z1179,(R Z5224 u103 103),Z1179,Z1179⟩,⟨(R u106 Z2188 106),Z6094,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2945 121),(R Z6916 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z523,(R Z4287 u112 112),(R Z7672 u64 64),Z523⟩,⟨(R u91 Z1375 91),(R Z5399 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6334,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7034 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4624 u112 112),(R Z7814 u64 64),(R u15 Z765 15)⟩,⟨(R u96 Z1583 96),(R (R Z5734 u103 103) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2681,(R Z6542 u94 94),Z2681,Z2681⟩,⟨Z3422,(R Z7187 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,Z7414,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z5086,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5861,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u117 Z2833 117),(R Z6815 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4158,Z7534,(R (R Z332 u79 79) u103 103)⟩,⟨Z1212,Z5290,Z1212,Z1212⟩,⟨Z2233,Z6150,Z2233,Z2233⟩,⟨(R u121 Z2981 121),(R Z6949 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4393 u112 112),(R Z7724 u47 47),(R u68 Z577 68)⟩,⟨Z1409,Z5417,Z1409,Z1409⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6386,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3211,Z7077,Z3211,Z3211⟩⟩,⟨⟨Z887,(R Z4655 u112 112),Z887,Z887⟩,⟨(R u96 Z1652 96),(R Z5752 u103 103),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2706,(R Z6592 u47 47),Z2706,Z2706⟩,⟨Z3498,(R Z7224 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3805,(R Z7446 u94 94),(R u4 Z154 4)⟩,⟨(R Z1123 u94 94),(R Z5147 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z5978,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2903,(R Z6853 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z371 68),Z4186,Z7576,(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z5309,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2267,Z6206,Z2267,Z2267⟩,⟨(R u121 Z3039 121),Z6977,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4525 u103 103) u112 112),(R (R Z7747 u64 64) u94 94),(R u78 Z635 78)⟩,⟨Z1436,Z5563,Z1436,Z1436⟩,⟨Z2607,(R Z6446 u64 64),Z2607,Z2607⟩,⟨(R u96 Z3294 96),Z7109,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z938 u27 27),Z4675,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1740 106),Z5809,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2729 53),Z6674,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3581,(R Z7255 u94 94),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R Z7306 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),Z4715,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5833,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2754 53),(R Z6721 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R Z7473 u64 64),(R u68 Z174 68)⟩,⟨Z1160,Z5188,Z1160,Z1160⟩,⟨(R u106 Z2176 106),Z6046,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2933 121),Z6902,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,Z4248,(R Z7647 u94 94),Z440⟩,⟨Z1329,Z5386,Z1329,Z1329⟩,⟨Z2344,(R Z6292 u64 64),Z2344,Z2344⟩,⟨Z3096,(R Z7008 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z708 15),(R Z4596 u112 112),(R Z7790 u64 64),(R u15 Z708 15)⟩,⟨Z1507,(R Z5719 u103 103),Z1507,Z1507⟩,⟨Z2665,Z6514,Z2665,Z2665⟩,⟨Z3359,(R Z7157 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R Z7392 u47 47),(R u65 Z34 65)⟩,⟨Z1023,Z5069,Z1023,Z1023⟩,⟨Z1871,(R Z5849 u112 112),Z1871,Z1871⟩,⟨(R Z2805 u102 102),Z6781,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u38 Z244 38),Z3910,(R Z7511 u64 64),(R u38 Z244 38)⟩,⟨Z1183,Z5233,Z1183,Z1183⟩,⟨(R Z2212 u47 47),Z6106,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2950 57),(R Z6931 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,Z4294,(R (R Z7686 u47 47) u64 64),Z546⟩,⟨(R u91 Z1381 91),Z5403,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6342,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7043 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4634,(R (R Z7831 u47 47) u64 64),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u91 Z1590 91),(R Z5738 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2692,(R Z6554 u94 94),Z2692,Z2692⟩,⟨Z3465,Z7193,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,(R Z7424 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5107,Z1087,Z1087⟩,⟨(R u40 Z1981 40),Z5865,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u117 Z2845 117),Z6821,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4163 u112 112),(R Z7538 u64 64),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),(R Z5295 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2237,(R Z6166 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3001 57),Z6957,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4398,(R Z7729 u64 64),(R u68 Z586 68)⟩,⟨(R Z1418 u27 27),(R Z5536 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2560,(R Z6400 u64 64),Z2560,Z2560⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7081 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z895,(R Z4659 u112 112),Z895,Z895⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5792,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2713,Z6614,Z2713,Z2713⟩,⟨Z3506,(R Z7235 u47 47),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R Z7451 u94 94),(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),(R Z5165 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5990 u94 94),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2909 u104 104),(R Z6860 u47 47),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z387,(R Z4210 u103 103),(R Z7588 u94 94),Z387⟩,⟨(R u121 Z1279 121),(R Z5329 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2272 106),(R Z6224 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3072,(R Z6981 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z682 78),(R Z4532 u103 103),(R Z7759 u94 94),(R u78 Z682 78)⟩,⟨Z1450,(R Z5567 u112 112),Z1450,Z1450⟩,⟨Z2611,(R Z6454 u94 94),Z2611,Z2611⟩,⟨(R u96 Z3303 96),Z7119,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R Z943 u27 27),Z4680,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1765,Z5814,Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z6686 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3586,Z7261,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7341,(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z4719,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5837,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),Z6733,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3876,(R Z7483 u47 47),(R u1 Z186 1)⟩,⟨Z1165,Z5192,Z1165,Z1165⟩,⟨(R u106 Z2180 106),(R Z6061 u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2937 121),Z6906,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4270 u103 103),(R (R Z7651 u64 64) u94 94),(R u78 Z472 78)⟩,⟨(R Z1337 u94 94),Z5391,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2348,Z6306,Z2348,Z2348⟩,⟨Z3100,(R Z7019 u47 47),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z716 15),Z4604,(R Z7794 u47 47),(R u15 Z716 15)⟩,⟨Z1553,(R Z5723 u103 103),Z1553,Z1553⟩,⟨Z2669,Z6526,Z2669,Z2669⟩,⟨Z3378,(R Z7169 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,Z7399,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),Z5074,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z5853,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),(R Z6790 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4126,Z7520,(R u78 Z268 78)⟩,⟨Z1192,(R Z5267 u103 103),Z1192,Z1192⟩,⟨Z2221,Z6118,Z2221,Z2221⟩,⟨(R u121 Z2973 121),(R Z6936 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4302,(R (R Z7694 u47 47) u94 94),(R u4 Z555 4)⟩,⟨(R u91 Z1387 91),Z5408,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2467,Z6354,Z2467,Z2467⟩,⟨(R Z3181 u64 64),(R Z7065 u47 47),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4642,(R (R Z7847 u47 47) u64 64),(R u65 Z845 65)⟩,⟨(R u96 Z1638 96),(R Z5742 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2697,(R Z6561 u94 94),Z2697,Z2697⟩,⟨Z3471,Z7200,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,(R Z7433 u64 64),(R u4 Z144 4)⟩,⟨Z1093,Z5113,Z1093,Z1093⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5871,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u40 Z2878 40),(R Z6828 u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u4 Z346 4),Z4171,(R Z7561 u47 47),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),Z5300,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨(R u57 Z3013 57),Z6964,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4412,(R Z7733 u94 94),(R u68 Z592 68)⟩,⟨(R u91 Z1423 91),(R Z5540 u103 103),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2585,(R Z6410 u94 94),Z2585,Z2585⟩,⟨Z3245,Z7087,Z3245,Z3245⟩⟩,⟨⟨Z908,(R Z4665 u112 112),Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z5798 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2717,(R Z6626 u64 64),Z2717,Z2717⟩,⟨Z3540,(R Z7245 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R Z7458 u47 47),(R u68 Z162 68)⟩,⟨Z1135,(R Z5173 u112 112),Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z6012,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),(R Z6880 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4222,(R Z7609 u47 47),(R u1 Z396 1)⟩,⟨Z1293,Z5337,Z1293,Z1293⟩,⟨(R u106 Z2284 106),Z6238,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3077 u64 64),(R Z6989 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4538 u103 103),(R (R Z7763 u47 47) u94 94),(R u78 Z689 78)⟩,⟨Z1471,(R Z5571 u112 112),Z1471,Z1471⟩,⟨Z2635,Z6466,Z2635,Z2635⟩,⟨Z3317,(R Z7128 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z952 91),Z4686,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1789,(R Z5818 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z6694,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3593,(R Z7269 u47 47),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R Z7287 u47 47),(R u1 Z9 1)⟩,⟨Z966,Z4696,Z966,Z966⟩,⟨(R Z1813 u103 103),Z5824,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),(R (R Z6705 u47 47) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3854,Z7464,(R u68 Z167 68)⟩,⟨Z1149,Z5179,Z1149,Z1149⟩,⟨(R u106 Z2166 106),Z6022,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2926 57),Z6892,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4236,(R Z7633 u94 94),(R u65 Z422 65)⟩,⟨Z1302,(R Z5369 u103 103),Z1302,Z1302⟩,⟨(R Z2319 u47 47),Z6262,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3088,(R (R Z6998 u47 47) u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z700 78),(R Z4546 u103 103),(R (R Z7768 u64 64) u94 94),(R u78 Z700 78)⟩,⟨Z1490,Z5577,Z1490,Z1490⟩,⟨Z2649,Z6486,Z2649,Z2649⟩,⟨Z3337,(R (R Z7136 u64 64) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7353 u94 94),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z4726,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z5842 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z6749,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R Z7491 u94 94),(R u65 Z212 65)⟩,⟨Z1176,Z5204,Z1176,Z1176⟩,⟨(R u106 Z2185 106),Z6086,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2942 121),Z6913,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4284,(R Z7659 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1370 91),Z5396,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2380 106),Z6322,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7031 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4616,Z7810,(R (R u15 Z729 15) u47 47)⟩,⟨(R (R Z1575 u27 27) u32 32),(R Z5731 u103 103),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2677,(R Z6537 u94 94),Z2677,Z2677⟩,⟨Z3417,Z7179,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,Z7409,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z5082,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1931 38),Z5858,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u53 Z2820 53),Z6798,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z304,(R Z4146 u103 103),(R (R Z7528 u47 47) u94 94),Z304⟩,⟨(R Z1207 u32 32),Z5287,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2228,Z6134,Z2228,Z2228⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6944,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4310,(R Z7704 u64 64),(R u4 Z564 4)⟩,⟨(R u91 Z1392 91),Z5413,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6370,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3207 u94 94),Z7071,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z864,(R Z4652 u112 112),Z864,Z864⟩,⟨(R u96 Z1649 96),(R Z5748 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2703,Z6570,Z2703,Z2703⟩,⟨Z3493,Z7213,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3800,(R Z7443 u64 64),(R u4 Z150 4)⟩,⟨Z1114,(R Z5144 u103 103),Z1114,Z1114⟩,⟨(R u40 Z2047 40),Z5970,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2896,(R (R Z6845 u47 47) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z361 68),Z4180,Z7567,(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5306,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2261,(R Z6194 u94 94),Z2261,Z2261⟩,⟨(R u121 Z3036 121),(R Z6972 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4520 u103 103),(R (R Z7740 u64 64) u94 94),(R u78 Z632 78)⟩,⟨(R u91 Z1429 91),Z5556,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2602,Z6434,Z2602,Z2602⟩,⟨Z3259,(R Z7106 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z916,(R Z4671 u112 112),Z916,Z916⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u53 Z2726 53),Z6646,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3563,(R Z7252 u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7292 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z4706,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1817 u103 103),Z5829,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),Z6716,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3861,Z7469,(R u68 Z171 68)⟩,⟨Z1155,Z5184,Z1155,Z1155⟩,⟨(R u106 Z2173 106),Z6034,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2930 121),Z6899,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4243,(R Z7643 u94 94),(R u65 Z430 65)⟩,⟨Z1316,Z5382,Z1316,Z1316⟩,⟨Z2334,(R Z6284 u47 47),Z2334,Z2334⟩,⟨Z3093,Z7005,Z3093,Z3093⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4552 u103 103),Z7787,(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1498 u94 94),Z5585,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2661,(R Z6494 u94 94),Z2661,Z2661⟩,⟨Z3353,(R Z7144 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7367 u47 47),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z5059,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R Z5846 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z6763 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3885,Z7503,(R u65 Z219 65)⟩,⟨Z1180,(R Z5228 u112 112),Z1180,Z1180⟩,⟨Z2189,(R Z6098 u64 64),Z2189,Z2189⟩,⟨Z2946,Z6917,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z529 91),(R Z4288 u112 112),(R Z7681 u64 64),(R u91 Z529 91)⟩,⟨(R u91 Z1377 91),(R Z5400 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2439,Z6336,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7035 u47 47) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4626,(R (R Z7816 u47 47) u64 64),(R u15 Z767 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5735 u103 103) u112 112),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2683,(R Z6549 u94 94),Z2683,Z2683⟩,⟨Z3424,Z7190,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3762,(R Z7420 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,Z5087,Z1070,Z1070⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5862,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u117 Z2834 117),(R Z6817 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4159,Z7535,(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1213 96),Z5291,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2234,(R Z6158 u47 47),Z2234,Z2234⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6950,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4394 u112 112),(R Z7726 u64 64),(R u68 Z580 68)⟩,⟨Z1410,(R Z5533 u103 103),Z1410,Z1410⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6390 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7078,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z888,(R Z4656 u112 112),Z888,Z888⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5789 u112 112),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2707,Z6594,Z2707,Z2707⟩,⟨Z3500,(R Z7226 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3806,(R Z7448 u94 94),(R u4 Z155 4)⟩,⟨(R Z1124 u94 94),(R Z5158 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2102 57),Z5982,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2906 u104 104),(R Z6855 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z372 68),Z4190,(R Z7577 u64 64),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5310,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2268 u42 42),Z6214,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6978,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4526 u103 103) u112 112),(R (R Z7751 u47 47) u94 94),(R Z651 u79 79)⟩,⟨(R u96 Z1438 96),Z5564,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2608,(R Z6448 u64 64),Z2608,Z2608⟩,⟨Z3295,(R Z7115 u47 47),Z3295,Z3295⟩⟩,⟨⟨Z940,Z4676,Z940,Z940⟩,⟨(R u106 Z1746 106),Z5810,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2731 53),(R Z6678 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3582,(R (R Z7256 u64 64) u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7319 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z4716,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5834,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R Z6728 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,Z3873,Z7479,Z175⟩,⟨Z1161,Z5189,Z1161,Z1161⟩,⟨(R u106 Z2177 106),Z6050,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2934 121),Z6903,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4250,(R Z7648 u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1334,Z5387,Z1334,Z1334⟩,⟨Z2345,Z6294,Z2345,Z2345⟩,⟨Z3097,Z7014,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z710 15),Z4598,(R Z7791 u47 47),(R u15 Z710 15)⟩,⟨Z1509,(R Z5720 u103 103),Z1509,Z1509⟩,⟨Z2666,Z6518,Z2666,Z2666⟩,⟨Z3373,(R Z7164 u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R (R Z7396 u47 47) u64 64),Z35⟩,⟨(R u53 Z1027 53),Z5070,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5850 u112 112),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2806,(R Z6783 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z249 u14 14),Z3971,(R Z7512 u94 94),(R Z249 u14 14)⟩,⟨Z1185,(R (R Z5261 u103 103) u112 112),Z1185,Z1185⟩,⟨Z2216,Z6110,Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z6932,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4295,(R Z7687 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1384 91),Z5404,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z6346 u64 64),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3158,Z7044,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z814 1),Z4636,(R Z7832 u64 64),(R u1 Z814 1)⟩,⟨(R u91 Z1592 91),(R Z5739 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2693,(R (R Z6557 u47 47) u94 94),Z2693,Z2693⟩,⟨Z3467,Z7194,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,Z7425,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z5108 u112 112),Z1088,Z1088⟩,⟨(R u40 Z1984 40),Z5866,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u117 Z2847 117),Z6825,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4164 u112 112),(R Z7545 u64 64),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),(R Z5296 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2238,(R Z6168 u64 64),Z2238,Z2238⟩,⟨(R u57 Z3002 57),(R Z6958 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4406,(R Z7730 u47 47),(R u68 Z587 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5537 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2576,Z6402,Z2576,Z2576⟩,⟨(R Z3237 u47 47),Z7083,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z897,(R Z4660 u112 112),Z897,Z897⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5793,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2714,(R Z6618 u47 47),Z2714,Z2714⟩,⟨Z3530,(R Z7237 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3827,(R (R Z7452 u64 64) u94 94),(R u68 Z159 68)⟩,⟨(R Z1128 u94 94),Z5168,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5998,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2910 u104 104),(R Z6862 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4212 u103 103),(R (R Z7596 u64 64) u94 94),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5332,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,Z6226,Z2276,Z2276⟩,⟨(R Z3073 u64 64),(R Z6982 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4533 u103 103),(R (R Z7760 u47 47) u94 94),(R u78 Z683 78)⟩,⟨Z1453,(R Z5568 u112 112),Z1453,Z1453⟩,⟨Z2613,(R Z6455 u94 94),Z2613,Z2613⟩,⟨(R u96 Z3305 96),Z7124,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u91 Z945 91),Z4682,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1782,Z5815,Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R Z6688 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3587,(R Z7262 u47 47),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7342 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z4720,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z5838 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z6734,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R Z7485 u64 64),(R u65 Z202 65)⟩,⟨Z1166,Z5194,Z1166,Z1166⟩,⟨(R u106 Z2181 106),(R Z6062 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2938 121),(R Z6907 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4272 u103 103),Z7655,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1338,Z5392,Z1338,Z1338⟩,⟨(R u38 Z2350 38),(R Z6309 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3101,(R Z7021 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z717 15),Z4606,(R (R Z7795 u47 47) u64 64),(R u15 Z717 15)⟩,⟨(R u15 Z1567 15),(R (R Z5725 u103 103) u112 112),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2670,(R Z6530 u64 64),Z2670,Z2670⟩,⟨Z3382,(R Z7170 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,Z7400,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5077 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z5854,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),Z6791,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4127,(R Z7521 u64 64),(R Z277 u102 102)⟩,⟨Z1195,Z5277,Z1195,Z1195⟩,⟨Z2222,Z6122,Z2222,Z2222⟩,⟨(R u121 Z2974 121),Z6937,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4303,(R Z7695 u94 94),(R u4 Z557 4)⟩,⟨(R u91 Z1388 91),Z5409,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u40 Z2469 40),Z6358,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R Z3182 u64 64),Z7066,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4648,(R Z7849 u47 47),(R u65 Z849 65)⟩,⟨(R u96 Z1639 96),(R Z5743 u103 103),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2698,(R Z6562 u94 94),Z2698,Z2698⟩,⟨Z3472,(R Z7201 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3787,(R Z7434 u94 94),(R u4 Z145 4)⟩,⟨Z1098,Z5114,Z1098,Z1098⟩,⟨(R u40 Z2038 40),Z5872,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2881 u64 64),Z6831,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z4174,Z7562,(R u40 (R u4 Z347 4) 40)⟩,⟨(R u96 Z1228 96),Z5302,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,⟨(R u121 Z3026 121),Z6966,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z595,Z4414,(R Z7736 u94 94),Z595⟩,⟨(R u91 Z1424 91),(R Z5541 u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2598,Z6414,Z2598,Z2598⟩,⟨Z3247,Z7091,Z3247,Z3247⟩⟩,⟨⟨Z911,(R Z4666 u112 112),Z911,Z911⟩,⟨(R u65 Z1694 65),(R Z5799 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2718,Z6634,Z2718,Z2718⟩,⟨Z3546,(R Z7247 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3833,Z7459,(R u68 Z163 68)⟩,⟨Z1137,(R Z5174 u112 112),Z1137,Z1137⟩,⟨(R u121 Z2126 121),Z6014,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R (R Z6882 u47 47) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4226 u112 112),(R Z7617 u64 64),(R u1 Z398 1)⟩,⟨Z1294,Z5338,Z1294,Z1294⟩,⟨(R Z2293 u112 112),Z6242,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3078 u64 64),Z6990,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4540 u103 103),(R Z7764 u94 94),(R u78 Z691 78)⟩,⟨Z1472,Z5573,Z1472,Z1472⟩,⟨Z2645,Z6474,Z2645,Z2645⟩,⟨Z3319,(R Z7132 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z954 91),Z4688,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1790,(R Z5819 u112 112),Z1790,Z1790⟩,⟨(R u117 Z2742 117),(R Z6698 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3594,(R Z7271 u64 64),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37905 ok37905)
